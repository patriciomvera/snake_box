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
private def s2478301 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 11806208974138999439392) (lf 17114833147) (lf 138550948364346)) (node (lf 1252047977422446598) (lf 1827023) (lf 3211535) (lf 139653010145376)) (node (lf 87650737709102135901454371) (lf 68725718556701) (lf 3490133) (lf 87650737709102135901454371)) (node (lf 1556630) (lf 68726792429645) (lf 10201194520) (lf 1556630))) (node (node (lf 13423018121) (lf 125358554316997) (lf 16980599005) (lf 14362001475)) (node (lf 10330428900450345582600) (lf 1761491) (lf 3162395) (lf 10330428900450345582600)) (node (lf 58826892337187) (lf 1843297) (lf 3490145) (lf 58826892337187)) (node (lf 68723839311931) (lf 9298226494919463764140) (lf 10469629980) (lf 68723839311931))) (node (node (lf 1695903) (lf 936859236700815496) (lf 1148555359906676926) (lf 14227767375)) (node (lf 85837127663781805736280084) (lf 14430036119) (lf 3359035) (lf 85837127663781805736280084)) (node (lf 103915460010125) (lf 129757741859012) (lf 3391869) (lf 103915460010125)) (node (lf 16980091053) (lf 7584211025) (lf 1695784) (lf 16980091053))) (node (node (lf 1728663) (lf 5436448781) (lf 3252619) (lf 123159530176596)) (node (lf 14966579351) (lf 16846135515) (lf 3260743) (lf 14966579351)) (node (lf 62125695672361) (lf 7583899689) (lf 12885426183) (lf 62125695672361)) (node (lf 12953575583) (lf 2056419) (lf 125355869110316) (lf 12953575583)))) (node (node (node (lf 2483134469) (lf 581699) (lf 17114816747) (lf 12885549120)) (node (lf 1761431) (lf 62128917192781) (lf 3326223) (lf 139653278580836)) (node (lf 15369347237) (lf 9298167940976811344076) (lf 3424599) (lf 15369347237)) (node (lf 34638576050203) (lf 132507057873069) (lf 123155503644696) (lf 34638576050203))) (node (node (lf 42334217805837) (lf 117661570236615) (lf 1139548160517701820) (lf 16912449603)) (node (lf 720660063086346376) (lf 1531274456545771540) (lf 3391773) (lf 720660063086346376)) (node (lf 128655344124075) (lf 1585320401323032608) (lf 3424613) (lf 128655344124075)) (node (lf 35738221912093) (lf 69826572574767) (lf 123155772080156) (lf 35738221912093))) (node (node (lf 1140957193) (lf 12175328519692063703106) (lf 2089153) (lf 15033172047)) (node (lf 8117288054694580748428) (lf 1761481) (lf 3326271) (lf 8117288054694580748428)) (node (lf 7449468971) (lf 1892455) (lf 3506557) (lf 7449468971)) (node (lf 1564735) (lf 13577312605488510795824) (lf 15301640232) (lf 1564735))) (node (node (lf 46731190542357) (lf 7315628109) (lf 3350935) (lf 138552693194836)) (node (lf 53330676293663) (lf 53332555817045) (lf 3162443) (lf 53330676293663)) (node (lf 62126769446953) (lf 109412288176133265261609002) (lf 15033171975) (lf 62126769446953)) (node (lf 9371810785588751483038) (lf 8523800679) (lf 139649520484396) (lf 9371810785588751483038)))) (node (node (node (lf 581639) (lf 55531042054213) (lf 16846119099) (lf 123158187999296)) (node (lf 31337759301653) (lf 101553310987325458780586000) (lf 3277079) (lf 138554572243056)) (node (lf 15436464295) (lf 53332690034775) (lf 3539291) (lf 15436464295)) (node (lf 94905178124557991190806554) (lf 139104396091621) (lf 138548666662936) (lf 94905178124557991190806554))) (node (node (lf 253969) (lf 44535120453701) (lf 14093884496544902529086) (lf 116561655005256)) (node (lf 1270046982769180699) (lf 14295802005) (lf 3424553) (lf 1270046982769180699)) (node (lf 90671650296583557193433100) (lf 15772459235) (lf 3309935) (lf 90671650296583557193433100)) (node (lf 12953559227) (lf 110620845065368920025317422) (lf 138548935098396) (lf 12953559227))) (node (node (lf 5435957257) (lf 1794255) (lf 1974497) (lf 15436734566)) (node (lf 4228112411) (lf 1745049) (lf 3440961) (lf 4228112411)) (node (lf 12819226791) (lf 7584145509) (lf 3408255) (lf 12819226791)) (node (lf 69823350956079) (lf 1007735) (lf 17046683688) (lf 69823350956079))) (node (node (lf 1253525) (lf 15906480325) (lf 3178761) (lf 126458199326806)) (node (lf 53330676293661) (lf 68725718605853) (lf 3342667) (lf 53330676293661)) (node (lf 1080969475564880044) (lf 1941613) (lf 17046683655) (lf 1080969475564880044)) (node (lf 35738356228145) (lf 8523849851) (lf 12482895930) (lf 35738356228145)))) (node (node (node (lf 40134926082057) (lf 125907840344261) (lf 1711436586065559612) (lf 138551351017536)) (node (lf 10330320810210796666888) (lf 6107603027) (lf 3424537) (lf 10330320810210796666888)) (node (lf 25841543503907) (lf 69825498701855) (lf 3342687) (lf 25841543503907)) (node (lf 1126004372998013082) (lf 139104396091565) (lf 102265050841116) (lf 1126004372998013082))) (node (node (lf 647215) (lf 44535120437257) (lf 17114816751) (lf 126457259802696)) (node (lf 12550643867) (lf 12618104422856248672278) (lf 3391789) (lf 12550643867)) (node (lf 90673421238057828838834188) (lf 13134568224772871192612) (lf 3449251) (lf 90673421238057828838834188)) (node (lf 12953559213) (lf 9372026984762365821102) (lf 12885426216) (lf 12953559213))) (node (node (lf 1237141) (lf 1679437) (lf 3162371) (lf 16913129596)) (node (lf 6375858207) (lf 1008923978503880856) (lf 3178821) (lf 6375858207)) (node (lf 35737416622125) (lf 6912811049) (lf 10200743943) (lf 35737416622125)) (node (lf 11732417495893935505438) (lf 1007699) (lf 13892943916) (lf 11732417495893935505438))) (node (node (lf 14295474325) (lf 778319) (lf 3195149) (lf 125359358771296)) (node (lf 53330676293649) (lf 68725987057741) (lf 3260753) (lf 53330676293649)) (node (lf 1540244) (lf 68726792478765) (lf 102264782405656) (lf 1540244)) (node (lf 11806208975238779568176) (lf 8523833451) (lf 123157785346106) (lf 11806208975238779568176))))) (node (node (node (node (lf 872488965) (lf 12953575613) (lf 16980599019) (lf 139650460008506)) (node (lf 1253527) (lf 1958095) (lf 3244303) (lf 126459138850916)) (node (lf 1351717) (lf 121510733455517) (lf 3539285) (lf 1351717)) (node (lf 1360022) (lf 68726792429613) (lf 13892780056) (lf 1360022))) (node (node (lf 1155085) (lf 1630279) (lf 16980598973) (lf 15033172035)) (node (lf 10268893333) (lf 1794259) (lf 3195163) (lf 10268893333)) (node (lf 58827831877675) (lf 1585320401457348688) (lf 3514795) (lf 58827831877675)) (node (lf 33539064438813) (lf 1957999) (lf 13892812828) (lf 33539064438813))) (node (node (lf 1695919) (lf 647245) (lf 2089213) (lf 14228774996)) (node (lf 85837127663781805736280076) (lf 999917328870719638) (lf 3391803) (lf 85837127663781805736280076)) (node (lf 4228259887) (lf 129757741858980) (lf 3416479) (lf 4228259887)) (node (lf 16980091037) (lf 7584210993) (lf 14227767336) (lf 16980091037))) (node (node (lf 1728667) (lf 6241755205) (lf 3260675) (lf 125358553464916)) (node (lf 1318945) (lf 16846119067) (lf 3342663) (lf 1318945)) (node (lf 35737416605713) (lf 7449976939) (lf 13422362631) (lf 35737416605713)) (node (lf 17114325179) (lf 2056403) (lf 126455380754476) (lf 17114325179)))) (node (node (node (lf 4630618117) (lf 680003) (lf 17114816731) (lf 13893107776)) (node (lf 1253401) (lf 62128917192777) (lf 3277077) (lf 131956831289446)) (node (lf 15302230181) (lf 9298167940976811344028) (lf 3490135) (lf 15302230181)) (node (lf 94905178124558541550665770) (lf 139104127639781) (lf 125354526933016) (lf 94905178124558541550665770))) (node (node (lf 9887797112474236461060) (lf 126457663258823) (lf 2089087) (lf 17046683715)) (node (lf 1269787) (lf 1531270608053633044) (lf 3440925) (lf 1269787)) (node (lf 1417261) (lf 1843421) (lf 3457387) (lf 1417261)) (node (lf 68723839311917) (lf 69826438324327) (lf 125354795368476) (lf 68723839311917))) (node (node (lf 5435957261) (lf 1695949) (lf 2072817) (lf 15034081376)) (node (lf 1302559) (lf 1761433) (lf 3350935) (lf 1302559)) (node (lf 7449600047) (lf 127008828350631) (lf 3539325) (lf 7449600047)) (node (lf 35738356244527) (lf 16175194349) (lf 15435874344) (lf 35738356244527))) (node (node (lf 46730922074117) (lf 7315496973) (lf 3449251) (lf 139652204838996)) (node (lf 35736342732825) (lf 68725987057755) (lf 3195211) (lf 35736342732825)) (node (lf 62126769446929) (lf 16040960235) (lf 15301640199) (lf 62126769446929)) (node (lf 1581121) (lf 8523800663) (lf 105565599039546) (lf 1581121)))) (node (node (node (lf 1122313) (lf 46734143692805) (lf 2072701) (lf 125357211287616)) (node (lf 31338296188951) (lf 101553901283135817486237712) (lf 3326231) (lf 139654083887216)) (node (lf 3825541157) (lf 69825498701915) (lf 3211615) (lf 3825541157)) (node (lf 1126004373065261226) (lf 132507057823949) (lf 139648178307096) (lf 1126004373065261226))) (node (node (lf 385041) (lf 5436416071) (lf 14093884496544902398014) (lf 117661166649416)) (node (lf 1270064574955225115) (lf 990909030104334484) (lf 3457321) (lf 1270064574955225115)) (node (lf 90673421238059478307651620) (lf 15772475619) (lf 3457393) (lf 90673421238059478307651620)) (node (lf 12685107373) (lf 132507192090855) (lf 139648446742556) (lf 12685107373))) (node (node (lf 5436088337) (lf 1925327) (lf 1974465) (lf 16107044943)) (node (lf 6375596059) (lf 1843401) (lf 3506497) (lf 6375596059)) (node (lf 16040452263) (lf 6913040425) (lf 3441023) (lf 16040452263)) (node (lf 69823350956063) (lf 974931) (lf 102266124582956) (lf 69823350956063))) (node (node (lf 1286293) (lf 15906611405) (lf 3227913) (lf 131955757547606)) (node (lf 35736342700049) (lf 53332555767885) (lf 3178833) (lf 35736342700049)) (node (lf 3959840803) (lf 68727060930667) (lf 85772107743256) (lf 3959840803)) (node (lf 35738356228129) (lf 8389615723) (lf 13893058618) (lf 35738356228129)))) (node (node (node (lf 79791760605864921497911300) (lf 125908377247941) (lf 14020088513050138345532) (lf 139650862661696)) (node (lf 10330428900450345598996) (lf 6107619411) (lf 3473689) (lf 10330428900450345598996)) (node (lf 32438747504683) (lf 69825364418591) (lf 3375457) (lf 32438747504683)) (node (lf 1548349) (lf 132507057627309) (lf 105563585773596) (lf 1548349))) (node (node (lf 9961593105864873607174) (lf 12101424440460528091144) (lf 17114816703) (lf 131954818023496)) (node (lf 120409073885339) (lf 12618104419007622332438) (lf 3457325) (lf 120409073885339)) (node (lf 90673421238059478307602444) (lf 130307497681061) (lf 3187075) (lf 90673421238059478307602444)) (node (lf 12953559197) (lf 1974385) (lf 548904) (lf 12953559197))) (node (node (lf 1269909) (lf 5436448837) (lf 3187075) (lf 17046683727)) (node (lf 12819112095) (lf 1794139) (lf 3227973) (lf 12819112095)) (node (lf 35737416622121) (lf 7584129097) (lf 10469212167) (lf 35737416622121)) (node (lf 11732696719070832476190) (lf 1007667) (lf 116559775957036) (lf 11732696719070832476190))) (node (node (lf 1237015) (lf 909391) (lf 3244301) (lf 126458870415456)) (node (lf 88521223381137) (lf 53332555702301) (lf 3342673) (lf 88521223381137)) (node (lf 1343636) (lf 68727060930661) (lf 105563317338136) (lf 1343636)) (node (lf 11806208975238779568160) (lf 8523833435) (lf 125356808634426) (lf 11806208975238779568160))))) (node (node (node (node (lf 4630585349) (lf 12953575585) (lf 16980599003) (lf 12885450816)) (node (lf 14429659287) (lf 1712209) (lf 3260687) (lf 131956697071716)) (node (lf 24741763391523) (lf 139103053717709) (lf 3359063) (lf 24741763391523)) (node (lf 35737953443865) (lf 68726792233005) (lf 116558433779736) (lf 35737953443865))) (node (node (lf 24740957921293) (lf 56630687899719) (lf 16980484285) (lf 15301640259)) (node (lf 10805780631) (lf 1744981) (lf 3277083) (lf 10805780631)) (node (lf 10994736874783114616866) (lf 1585320401457348640) (lf 3539297) (lf 10994736874783114616866)) (node (lf 68723570860077) (lf 69826572574827) (lf 116558702215196) (lf 68723570860077))) (node (node (lf 113261375897744) (lf 745551) (lf 2089201) (lf 14362001487)) (node (lf 85837127663781805736230924) (lf 1761493) (lf 3522875) (lf 85837127663781805736230924)) (node (lf 7449485359) (lf 125909249589412) (lf 3441021) (lf 7449485359)) (node (lf 139100905906333) (lf 7584194641) (lf 14362001448) (lf 139100905906333))) (node (node (lf 115459056910484) (lf 7315497029) (lf 3285391) (lf 126458065109076)) (node (lf 35736342749209) (lf 9224371956933029675162) (lf 3375433) (lf 35736342749209)) (node (lf 62126769446957) (lf 7315742763) (lf 14227767303) (lf 62126769446957)) (node (lf 17114325167) (lf 1859795) (lf 131952938975276) (lf 17114325167)))) (node (node (node (lf 73735) (lf 1613893) (lf 17114816699) (lf 116561118134336)) (node (lf 18143619768341) (lf 53331750363153) (lf 3211543) (lf 138553901154406)) (node (lf 1368103) (lf 9298167940976408625308) (lf 3539287) (lf 1368103)) (node (lf 94905178124558541550665754) (lf 130307900350637) (lf 126454038577176) (lf 94905178124558541550665754))) (node (node (lf 9887797121270329483268) (lf 126458200178887) (lf 69826975096895) (lf 13422420040)) (node (lf 32437673631771) (lf 1531274456545656852) (lf 3522845) (lf 32437673631771)) (node (lf 59926672416811) (lf 1843361) (lf 3211631) (lf 59926672416811)) (node (lf 68723839311901) (lf 69826438324271) (lf 126454307012636) (lf 68723839311901))) (node (node (lf 2214731785) (lf 1794253) (lf 2072801) (lf 15301640271)) (node (lf 2214846487) (lf 1843413) (lf 3375425) (lf 2214846487)) (node (lf 11745452199) (lf 130857387704518) (lf 3359103) (lf 11745452199)) (node (lf 35738356244511) (lf 16175177905) (lf 16107044904) (lf 35738356244511))) (node (node (lf 46731190509573) (lf 14027432133) (lf 3514795) (lf 123159664394326)) (node (lf 53328528777241) (lf 53332555816989) (lf 3244363) (lf 53328528777241)) (node (lf 91882494582086001678942224) (lf 16846282987) (lf 16107044871) (lf 91882494582086001678942224)) (node (lf 35738356260921) (lf 7986798679) (lf 12482797626) (lf 35738356260921)))) (node (node (node (lf 22541666164741) (lf 97926090784102505085681668) (lf 1711436586065690716) (lf 126456722931776)) (node (lf 31338296188949) (lf 1728595) (lf 3375385) (lf 139654889193596)) (node (lf 89462576903014139050622984) (lf 69825498701911) (lf 3277151) (lf 89462576903014139050622984)) (node (lf 1126004373065261210) (lf 132507057823917) (lf 10469310492) (lf 1126004373065261210))) (node (node (lf 647185) (lf 44535120453641) (lf 14093884496544365527102) (lf 123158724870216)) (node (lf 1270064576834289691) (lf 1761367) (lf 3522857) (lf 1270064576834289691)) (node (lf 90673421184014633310388236) (lf 128658297356515) (lf 3482023) (lf 90673421184014633310388236)) (node (lf 12685107357) (lf 132507192058031) (lf 11543085096) (lf 12685107357))) (node (node (lf 5436219409) (lf 1925339) (lf 1843393) (lf 16107823216)) (node (lf 4228112407) (lf 1843353) (lf 3522881) (lf 4228112407)) (node (lf 16040583343) (lf 7584145481) (lf 3506559) (lf 16040583343)) (node (lf 69823216705583) (lf 974899) (lf 105564659515436) (lf 69823216705583))) (node (node (lf 1745045) (lf 663631) (lf 3326217) (lf 138552827412566)) (node (lf 53328528744465) (lf 68725987057749) (lf 3211601) (lf 53328528744465)) (node (lf 12684927125) (lf 62129722712109) (lf 10200875032) (lf 12684927125)) (node (lf 35738222010401) (lf 8389615707) (lf 116560715481146) (lf 35738222010401)))) (node (node (node (lf 10201727113) (lf 116561924391109) (lf 1711436585126035516) (lf 13422362691)) (node (lf 10330428896601853558792) (lf 14698586323) (lf 3490073) (lf 10330428896601853558792)) (node (lf 58827026571307) (lf 105785658223678075989245982) (lf 3408225) (lf 58827026571307)) (node (lf 35738222026797) (lf 139104127590605) (lf 10469531676) (lf 35738222026797))) (node (node (lf 1302673) (lf 13490512069) (lf 17114718399) (lf 138551887888456)) (node (lf 14698373275) (lf 12618104422856248573974) (lf 3522861) (lf 14698373275)) (node (lf 130303739125925) (lf 125909316706469) (lf 3219847) (lf 130303739125925)) (node (lf 16980123837) (lf 7584211053) (lf 13422362664) (lf 16980123837))) (node (node (lf 1728661) (lf 6241787981) (lf 3195139) (lf 17047347326)) (node (lf 12819095707) (lf 6107586587) (lf 3211591) (lf 12819095707)) (node (lf 62126769446959) (lf 7584129065) (lf 327687) (lf 62126769446959)) (node (lf 12953575611) (lf 811091) (lf 117659287601196) (lf 12953575611))) (node (node (lf 47830836387863) (lf 1712335) (lf 3326221) (lf 131956428636256)) (node (lf 8265006124671624773784) (lf 68725987057693) (lf 3391829) (lf 8265006124671624773784)) (node (lf 12617810068) (lf 68727060930637) (lf 10201096216) (lf 12617810068)) (node (lf 11806208975238779502624) (lf 8523833403) (lf 126456320278586) (lf 11806208975238779502624))))) (node (node (node (node (lf 1409392645) (lf 565315) (lf 16980598971) (lf 109964048269376)) (node (lf 1302679) (lf 53331750395977) (lf 3293455) (lf 138553766936676)) (node (lf 55528357437477) (lf 121510330736797) (lf 3408215) (lf 55528357437477)) (node (lf 1531963) (lf 132507057873125) (lf 117657945423896) (lf 1531963))) (node (node (lf 24740957888517) (lf 98531217785703672605851654) (lf 16980353213) (lf 16107044931)) (node (lf 10268876937) (lf 1531274456545771588) (lf 3326235) (lf 10268876937)) (node (lf 128654538801323) (lf 1585320401457250336) (lf 3391845) (lf 128654538801323)) (node (lf 68723570860061) (lf 69826572574823) (lf 117658213859356) (lf 68723570860061))) (node (node (lf 1187857) (lf 876623) (lf 2089185) (lf 14362992726)) (node (lf 103914654638229) (lf 1843415) (lf 3277119) (lf 103914654638229)) (node (lf 4228243499) (lf 129757741613220) (lf 3473789) (lf 4228243499)) (node (lf 9298023808194401632412) (lf 7583965233) (lf 15033172008) (lf 9298023808194401632412))) (node (node (lf 1220629) (lf 5167947789) (lf 3326211) (lf 131955623329876)) (node (lf 53328528793625) (lf 1810525) (lf 3424585) (lf 53328528793625)) (node (lf 35737416572945) (lf 7449960491) (lf 14362001415) (lf 35737416572945)) (node (lf 17114325151) (lf 16779067602) (lf 138550008840236) (lf 17114325151)))) (node (node (node (lf 188423) (lf 46734412161093) (lf 16846250171) (lf 117660629778496)) (node (lf 13745439023113) (lf 62128917192721) (lf 3227927) (lf 139653412798566)) (node (lf 15503581351) (lf 1826911) (lf 3359067) (lf 15503581351)) (node (lf 94905178124558541550600218) (lf 139104127639725) (lf 131951596797976) (lf 94905178124558541550600218))) (node (node (lf 112710479126669) (lf 1646665) (lf 14093884496544902529118) (lf 13893173320)) (node (lf 50031738740763) (lf 14295916741) (lf 3424547) (lf 50031738740763)) (node (lf 26941055082509) (lf 15504023779) (lf 3285391) (lf 26941055082509)) (node (lf 68723570745373) (lf 69826438291503) (lf 131951865233436) (lf 68723570745373))) (node (node (lf 3288473609) (lf 1925325) (lf 2072769) (lf 15302516836)) (node (lf 2080595991) (lf 1745097) (lf 3408193) (lf 2080595991)) (node (lf 12819226795) (lf 127008761233574) (lf 3383707) (lf 12819226795)) (node (lf 69823350956091) (lf 1085498367919390896) (lf 16912449576) (lf 69823350956091))) (node (node (lf 1243008891927830532) (lf 14832738501) (lf 3547567) (lf 125358687682646)) (node (lf 53328528777233) (lf 68725718605909) (lf 3260747) (lf 53328528777233)) (node (lf 864788446912544912) (lf 16040943787) (lf 16912449543) (lf 864788446912544912)) (node (lf 35738356260913) (lf 2056315) (lf 109963645616186) (lf 35738356260913)))) (node (node (node (lf 22541666230281) (lf 97926681079912863791333380) (lf 1711436586065690684) (lf 131954281152576)) (node (lf 31337759285257) (lf 5839167571) (lf 3408153) (lf 31337759285257)) (node (lf 1400875) (lf 53332690001951) (lf 3318163) (lf 1400875)) (node (lf 1126003273486385306) (lf 139104396091597) (lf 94568469331996) (lf 1126003273486385306))) (node (node (lf 647199) (lf 5436416069) (lf 14093884494345342271550) (lf 125357748158536)) (node (lf 10671595675) (lf 12618104422856248672326) (lf 3195179) (lf 10671595675)) (node (lf 90673421238059478307651596) (lf 1876069) (lf 3252619) (lf 90673421238059478307651596)) (node (lf 16980091067) (lf 140203773452463) (lf 12482723880) (lf 16980091067))) (node (node (lf 7674638256168252833928) (lf 128657491869900) (lf 1144052859925168320) (lf 16912449615)) (node (lf 6375596055) (lf 1646745) (lf 3547567) (lf 6375596055)) (node (lf 1450033) (lf 7584145449) (lf 3539327) (lf 1450033)) (node (lf 69823216705567) (lf 1007715) (lf 109962706092076) (lf 69823216705567))) (node (node (lf 10537345173) (lf 647239) (lf 3178765) (lf 139652339056726)) (node (lf 53330676293657) (lf 53332555767837) (lf 3244369) (lf 53330676293657)) (node (lf 1540260) (lf 68726792478821) (lf 94568200896536) (lf 1540260)) (node (lf 96716463925156082222497824) (lf 8389615675) (lf 117660227125306) (lf 96716463925156082222497824)))) (node (node (node (lf 13422952585) (lf 125358017413317) (lf 16980599021) (lf 14227767363)) (node (lf 10330428900450345598984) (lf 1745107) (lf 3522841) (lf 10330428900450345598984)) (node (lf 32438613270563) (lf 8265145767599913156766) (lf 3440993) (lf 32438613270563)) (node (lf 35738222026781) (lf 139104127393965) (lf 109961632350236) (lf 35738222026781))) (node (node (lf 1695889) (lf 14027399367) (lf 17114587327) (lf 139651399532616)) (node (lf 1286173) (lf 14430134471) (lf 3178801) (lf 1286173)) (node (lf 103915728511141) (lf 130307497435301) (lf 3375485) (lf 103915728511141)) (node (lf 12684992669) (lf 62129856946257) (lf 647208) (lf 12684992669))) (node (node (lf 1269911) (lf 7315529805) (lf 3227907) (lf 117661971955796)) (node (lf 12819095703) (lf 104576584825608357357961242) (lf 3227975) (lf 12819095703)) (node (lf 35737416605737) (lf 6778593321) (lf 12482723847) (lf 35737416605737)) (node (lf 12953575599) (lf 679987) (lf 123156845821996) (lf 12953575599))) (node (node (lf 1252017190694215686) (lf 1695943) (lf 3162383) (lf 138553498501216)) (node (lf 8265006124671490523280) (lf 68725718556749) (lf 3424597) (lf 8265006124671490523280)) (node (lf 1556646) (lf 68727060930605) (lf 109961363914776) (lf 1556646)) (node (lf 11806208975238511067168) (lf 8255266875) (lf 131953878499386) (lf 11806208975238511067168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb617683110649 0xbee14482fb0651 0x17d434bc211054d 0x12fa34cc5ef0bf6) (w 0x65a25fc47f0a76 0x14dc27640bb8176 0x1a6e000824908be 0x133c34ec54309f9)) (q (w 0x135623784d48d3f 0x117e000846108bd 0x14f4240446188f6 0x11ee000803b08ba) (w 0x60a350c53909a1 0x1502351c11100b2 0x1a9e26786a58a86 0x1aae0fd86a98832))) (q (q (w 0x1aaa356c6a703f5 0x11b428046ab81ee 0x1abe033817888db 0xc92358c69f0551) (w 0x11a424446b385fa 0x14ec23844898076 0x11c601d801b08fe 0x125a35ac3010831)) (q (w 0x153c26646b78a86 0xa7614e83e68d73 0x142235dc39d04ad 0xab22a9c5530a72) (w 0x3ac100469f8d3e 0x1afe14f83e68d7b 0xf9a360c3150649 0x1ec0c046c3880e)))) (q (q (q (w 0xae4363c1c90d8b 0x1b2e0c281fe8d93 0x7f2366c54f0a99 0x3c419246cf81e2) (w 0x20c0c046d185ee 0x153236ac1c90da7 0x16c0ca454d8d72 0x1b5e2a684308d73)) (q (w 0x5e236cc10902ed 0x150c28e46db80ea 0xc942a0c5410dbb 0x148629185208dbf) (w 0x1b8e19286e189a6 0x13aa372c6a70401 0x92424086e78a7a 0x1b3428d46e98076))) (q (q (w 0x5ea376c42f0dd7 0x54408846ef80e2 0x7f2378c1830302 0xe2c35d46f38a9a) (w 0x1984223866a8d77 0x14a629c85288deb 0x12da37bc1b902ed 0x1b7427e44b78a7a)) (q (w 0x5e237cc3290dbb 0x150c25c46fb80e2 0x128e29e84a28973 0x11ac28f46fd891a) (w 0x149e2a1852688d7 0x12ee2a385350975 0x112256c46f0959 0x148c2a446ff81b6))))) (q (q (q (q (w 0x4ec25d84168e03 0x1c0e1ec84188977 0x105a382c3f70831 0x662383c3f10706) (w 0x14bc2704709881a 0x1c2e0e0817689c3 0x12a2386c1e70301 0xcbc1a044a98a86)) (q (w 0x1c460ee81808e1f 0x95a389c2f50651 0x7f238ac403080a 0x78c0c047178392) (w 0x1c6e18a84328e33 0x124c124846909e1 0x1c760e1817888d3 0x65238fc19d0c01))) (q (q (w 0x13ac12447218366 0x13fe29c84fe8e47 0xff40c547258a8a 0x10dc1e884348e4f) (w 0x10de14b82b8886b 0x136027804d03fd 0x3f607e803d01fd 0x117207fc3f1082d)) (q (w 0xc5421a47298a7a 0x13a4124472b874e 0xe5c12b445b88b6 0xecc199834c872f) (w 0x13a603a82b28667 0x1cb6242852f098d 0x1412397c03b03b6 0x1b9420b45058a9e)))) (q (q (q (w 0x1a8424c473181ee 0x1cce291849c8d43 0x13ba094c14d0251 0x7e2232c24908ca) (w 0xbdc34044ef833a 0x86610c83408e6b 0x28239bc1530771 0xa5c33b47398032)) (q (w 0x1cf607687388e77 0xab239fc0850301 0x1cec15447418422 0x1d1617b87408e87) (w 0x1cda3a3c0f70135 0xf841a6834f0896 0x13f239bc4030802 0x14d424d44fd8d6e))) (q (q (w 0x3ac0fd449b8966 0x13b627682488967 0x60a259c19f0965 0x6142e846b78112) (w 0x1d2e14583288e93 0x1a023a6c42302f1 0x1b84194474f889a 0x1d4e0e481808ea3)) (q (w 0x12c239ec0690e79 0xf841a144b18a72 0x1a4c1b085d08eab 0x5e23abc4010896) (w 0xe7410c475980b2 0x197438a821987c2 0x1c5620087570c7e 0x1a8c0c181510301)))))) (q (q (q (q (q (w 0x13540fe46a380b2 0x8023aec5030eb7 0x1a040b482f70d62 0x1744225844d0d26) (w 0x186c2038603033e 0x19c14b8401089e 0x186c07585d1030a 0x10040388593089e)) (q (w 0x5e420086770b66 0x1d7e02c87528d63 0x1d5c3b0c2c90c7d 0x1ac621184010d62) (w 0x70c3abc07302f1 0x5e2358c6b10ec7 0x1d4335476580f2 0x1206240803a8ecf))) (q (q (w 0x127a3b4c4cf03f5 0x14e424c446f88de 0x1276380849c8933 0xea24fc0ed0651) (w 0x1c9415444bf897e 0xaa220dc41b0ed7 0xbd4154476d87b2 0x1dc628f83288edf)) (q (w 0x1dce3b787250831 0x60c0c081510dfd 0x27c35082008dff 0x1dde0d9817c8eeb) (w 0x1062278c4f10491 0x1dee1fb877985fa 0x11ca235c46b0a11 0x14dc26d44738a6e)))) (q (q (q (w 0x14ec22c800089b7 0x14261f8843288b3 0xc2a3bec5450829 0xd32185c30d049a) (w 0xdfc342430d865e 0xa5c15d477f8706 0x1e061e982a88577 0x1e0e20c83d9054d)) (q (w 0x140628087010839 0x79e0f281e70089 0x77e0f081df0089 0x17da0f0c2970551) (w 0x1c062fc8603062a 0x1212184c2730611 0x1cb401d44858a5e 0x1e161f884188e5b))) (q (q (w 0x8c61918231056d 0x14b23c3c76b0831 0x9241d884eb0a7a 0x14b6044818089d7) (w 0x1312260c54f0981 0x117400044c589ae 0x924373851288bb 0x76639681d88493)) (q (w 0x1232289c40d0881 0xea246c0010e52 0x1db420c4485890a 0xc7e140831e8dcf) (w 0x144a1dcc2830771 0x3c040451383c6 0xa4613a82908103 0x6a008c011044d))))) (q (q (q (q (w 0x81c10a401b801a 0x89e13c831c842b 0x85a18ec27b0761 0x9d41494217840e) (w 0x1fe007807e8527 0x13aa1d8c00d08e1 0x119c000447184f6 0x6231800088cf)) (q (w 0xea231c4830075 0x121c01d447f88fe 0x40625781008077 0xb7a241c51105bd) (w 0x14ac1b442df8a1e 0xb7e2a782de86d3 0xda2243c5350a65 0x148c28543698a6a))) (q (q (w 0x130e2a184c2895f 0x402273c53909cd 0x135c25e41018a72 0x12d626b84b4897b) (w 0x11fa250c53b0941 0x14f423c447f8a76 0x117629e845c88f3 0x137a26bc53d0e45)) (q (w 0x14dc24744df8a6e 0x13ae29784f8891f 0xea000c52f0001 0x132c23a403b8a2e) (w 0x11f6265847c88eb 0x129a249c4cb0925 0x132c26444a78996 0x119e26584668993)))) (q (q (q (w 0x4613b82090021 0x8a2115c27f0455 0x9fc116422984fe 0x104405e8194845b) (w 0x9cc13882b28997 0x13e60f1870884e7 0x1ba2285c33107cd 0x11ea1b9c15d06e6)) (q (w 0x302287c5bf0b76 0x174a288c2fd01e2 0x87228bc19f0352 0xcbc1a2834304e2) (w 0x165c0ce85988a47 0x12643b845178a2e 0x11ee08d847a8a57 0x14be227844d0c21))) (q (q (w 0x7fa277c15f09dd 0x177c2f280f702d2 0xa24374453389de 0x7160e287568a6b) (w 0xd9c01d85310639 0xff421881910292 0x64630582568077 0xc7622784430c35)) (q (w 0x14c600b80f50141 0x14de18983190dd1 0x15fa29cc1bb02f1 0x163c164853b86c2) (w 0xfac38d453d8896 0x1cdc15083e68a87 0xd842c7454f865e 0x4238dc57f0e13))))))) (q (q (q (q (q (q (w 0x1fc24884e106c2 0x1fc1a4811080ff 0x60c0a881e90196 0x10dc15b807b0302) (w 0xc542198555095e 0x14f42c3829707d6 0x164c2c783fd039e 0x110c225857b0b12)) (q (w 0x1fe2bc844f089a 0x32e14682870a6d 0x138617482f309e1 0x14f62178553056d) (w 0xd341a781530771 0x154e039859e82a7 0x19c10682ad05ee 0x107c3a6869d0682))) (q (q (w 0xafc0ff83e7099e 0x18fc2a780f7039e 0x110c226862f0c6a 0x5a41648361065e) (w 0xd7431b4723830a 0x3dc0e285a88e53 0x113429981ff0966 0x1ca2396c1850896)) (q (w 0x1c8e39183610592 0x73c218854d0e59 0x18fc1f483a707fa 0xb240b484430c72) (w 0xd02391c72306c2 0xf9c20f8737047a 0x7a4020872980ba 0x1ec0c0818302a2)))) (q (q (q (w 0xcbc0bc80670e8e 0x169a3b8c443089e 0x10c415583eb00d2 0x83411e834d0746) (w 0x70c1f38341052a 0x108e1978423084a 0x5e43b8864b0e51 0x108a394c44d065e)) (q (w 0x1cd4156442387fa 0x83421185b300d2 0x1ca421281c30682 0x1344366869d0932) (w 0x61439684cd099e 0x108e221844d065e 0x604358806107cd 0xb6421181c9039e))) (q (q (w 0x42a211c44d065e 0x19ba358c1790382 0xd7433c473586ba 0x1a223b8c3fd0a86) (w 0x1cd43b8878986ba 0x113439684cd0d9a 0x5e239ac1690886 0x1e2e03387718336)) (q (w 0x108c39a81cf0f11 0x108e0b487230886 0x150a39ac32f0685 0x19c4347878987fa) (w 0x13341ab86cd0cf6 0x5a4221844d0e5a 0x73c1ab868e8e5b 0x1c8c21184430e5a))))) (q (q (q (q (w 0xd84303442380fe 0x1cb622782c90e47 0x1e3603482f70551 0x1a743c687630b35) (w 0x14bc14b844f0aa2 0x166c0e187588f1f 0xae4283869d0f1a 0x150c0e4818100f6)) (q (w 0xa5c1f583150f1e 0xc74227872d0c1e 0x1ec378452f8a5e 0xc741fe852e8e5b) (w 0x17ba211c07f0846 0x1e3e164852f86c2 0x134c03985170401 0x5e439481090e66))) (q (q (w 0x11342fc80f702ee 0xab228bc44f0bd6 0x83403482f70d3a 0x8041a08599099e) (w 0x145c0cd84250386 0x17ac07b832f05b2 0x109622685f9089e 0x17f228bc69d0f19)) (q (w 0xd742fd842506ae 0x17ac0b481850f1e 0x108e227807f0846 0x12cc29981c50b5d) (w 0x1ce439984d3038b 0x3dc0c2817900ce 0x126439e44258cfa 0x70c0fd85af09a2)))) (q (q (q (w 0x3dc0c284250336 0x6140e244258cfa 0x1094164863a838b 0x109630b8693039e) (w 0x150c2ab84d50389 0xff40e784250ce6 0x17fc30b86930cfa 0x1134221844b0846)) (q (w 0x16a203fc07f089e 0x150a0e2c0f701d6 0x1d02211c3fd039e 0x95a212c4970d3a) (w 0xe641cf85338caa 0xbdc212873c8733 0x74c231439f80d2 0xe8c1a6442583a2))) (q (q (w 0x3404e42238446 0xa5c3c6409d801e 0x11da394c67b0ce2 0x4cc015812308b6) (w 0xd8431847338276 0x108c32f82c90e83 0x5a40ff84cd0d9a 0x199c0c280f7039e)) (q (w 0x112c30686610cd6 0x17d4227844d0886 0x73c259478f8b0a 0x1fe03f878e8f23) (w 0x15a3c7c1c903fd 0x10ca3c9c13b0046 0xba415441d783ae 0xb2433a47958532)))))) (q (q (q (q (q (w 0x10dc36383fd0a86 0xc541f585050d9a 0x1e660dd87568f2f 0xc543cb851b0649) (w 0x18f23cbc2c90cea 0xbdc3cb879b86c2 0x19fc3cc85b101da 0x16c23cbc59108aa)) (q (w 0x67c0bc879d80e6 0xb4c3cd479f8336 0x10ac1dd879708ae 0x1e6e1ae86868f2f) (w 0xdc42f381710f25 0x8f41a283410212 0x1a34197834d047e 0x18640b483bb06ae))) (q (q (w 0x5ec3c6879c82e3 0x10f40f381710206 0x1ec009818103ca 0x61432c87470142) (w 0x112430c80f70f3e 0x19d414b84470cfe 0x95a11fc6870592 0xf9c172802f0662)) (q (w 0x79c02f80610192 0x5fc0c1843b087e 0xf9c21c8170805f 0x19640438061008a) (w 0x1a3419781150026 0xb9630c816906ae 0x60421e817103cd 0xd5c346810f05ca)))) (q (q (q (w 0xbc08681150026 0x1a40bd85b10206 0xd74343823f00ce 0x1a7424c84b10c7a) (w 0x133c26883610972 0x5a43cf80f70402 0x111c30c867f030a 0x19643cb86950892)) (q (w 0x4e30086690b22 0x73c211854d03f5 0xb2407b86950cea 0xbe228867f088a) (w 0x4342f3815f0229 0x5e40c18103037e 0x19c2d8807b02f6 0x12c439c873d013e))) (q (q (w 0x3dc0fd84d10932 0x114434a867f039e 0xbc31e8019088a 0x114c30c81850f3e) (w 0x164430080130d22 0x1652009c07f0cd2 0x148419282f70ec6 0xbe21183150aaa)) (q (w 0x1d7203fc2c90b89 0x8342da82ab02ca 0x107c3aa83410212 0x153c19782bf07ce) (w 0x5c622785b90b82 0x5c40f3c3550b95 0x17140e7835b0b92 0x16e422185d1005e))))) (q (q (q (q (w 0x5c622685c7089e 0x5e411fc0730b29 0xb960cd819f057f 0x16540fe82f70d3d) (w 0x8342da807302ca 0x1d543a683410212 0x16e419783e7083e 0x79c22685c7089e)) (q (w 0x5c414a835b0b92 0x110c2e880f7039e 0x16e4172844d0b8e 0x70c2ca4171889e) (w 0x5c4033806902f2 0x3dc017807f0b7a 0x110c2dc85c70ba2 0x15d42db844f089a))) (q (q (w 0x112c2e6402f8b86 0x4c2e7802f02e3 0x7541d484308027 0xc640eb402f87fa) (w 0x124404041d787fa 0x9e421741e7890a 0x1234040441f84f6 0xc4c16f443f852e)) (q (w 0xaaa16fc29905d2 0xaaa246c20b040e 0xc8a131c2a904c6 0xc9a248c28905e6) (w 0x165a2a7c27504f2 0xab234fc1c10386 0x166a12ec25d04b6 0x27a39ec1bd0386)))) (q (q (q (w 0x27a3a6c00f001a 0xba419247558102 0x1e4e0e784ee8ebb 0x1e5e2ef81090cf1) (w 0x1e860cf80f103f5 0x1752077c0ef0651 0x135a3d1c16102d2 0x193c1cb437586ea)) (q (w 0xe7429943978d0a 0x7ea1cbc3970722 0x1cc0be453381ee 0x1e9632c825682fb) (w 0x1934312856b0dd1 0x5f60df817c8ad7 0xa9a312c0730b35 0xc8a326c20b040e))) (q (q (w 0x165a3d3c27504f2 0x5e40bb810900e6 0x1eae03985a88f53 0x1ea40dd81b90b2d) (w 0x16a40df85de8f5b 0x59c07982008f5f 0x15c431586e88f63 0xeb61d684308f67)) (q (w 0x1bda3dac0890b0d 0x12dc24046f78212 0x56c0e881f8896f 0x3940e981fa8f6f) (w 0x8023dcc7b70dd2 0x1ef60af87bb81ee 0x1efe1fb81a70d69 0xc923e0c1050261)))))))) (q (q (q (q (q (q (q (w 0x1ee2066c0cd01ae 0x42439a47b98f62 0x1cc2d647c3872a 0x1f1e0af87308f8b) (w 0x1f262a284ff054d 0x1f2e2a284ff0559 0x1cc23e6c6a50831 0x1f3e1fb81a102d2)) (q (w 0x5a43e8c6e50831 0x1f4e1fb81a101ee 0x1f3a355c2f50d55 0x23419247cf830a) (w 0xfac18a876f0572 0x1f4a046c2f5052e 0x1c4a3e9c18505ea 0x1c4a3eac28b01da))) (q (q (w 0x1f5207ac28f01ea 0x1af23ebc7bf0a82 0x6fc3ab46bd82d2 0xbd43e584148fb3) (w 0x4243ab85968f97 0x1bb637683228fb7 0x61403480eb0e71 0x2cc25384f08fbb)) (q (w 0xd960c5818d06ca 0x1ebc3efc7ab02f1 0x16cc03385388fc3 0xa5c04681e10f1a) (w 0x13fc29f850505ea 0x1f8e2a485210a8a 0x4523f2c10902f9 0x60c0bd810d0206)))) (q (q (q (w 0x28403d87e780ce 0x88c21747e9813e 0xfac28286cd056e 0x1f3e1bd87ce8447) (w 0x1fae1f58315085d 0x66c0d687570b31 0x1fbe24c851e8fdb 0x10723f8c1bb0b31)) (q (w 0x11e424047f38dca 0x30406280d1005a 0x2e605c8194805b 0x17523fac14d024d) (w 0x6942cd87f78fb2 0x105a3fcc5eb034e 0xdfc0fe87fb8d4e 0x1dac3df47fd82ca))) (q (q (w 0x5da3b5c0690602 0x6843f647ff8336 0x126425887e88fdb 0x17cc35d480189a2) (w 0x1ac6358817a8d77 0xd1a401c0830de1 0xa9434c43478562 0x13f404d4699852e)) (q (w 0x5ea27ec0eb0552 0x1a74283480580ce 0xa5c15482b7100f 0x202e16885789013) (w 0x3dc365480d8bea 0x203e08181768d97 0x7fa408c69d0551 0x153436548138dc2))))) (q (q (q (q (w 0x205e1ee8338902b 0x14d240cc1850b6d 0xfec3744535851e 0x7440ae81fe9037) (w 0xfac14b82b6903b 0xb2416785f70bea 0x10941d48434903f 0x138e27184df0912)) (q (w 0x74440dc3f91035 0x441d3872b0fd6 0x207c21b807d09c6 0x17b42f885050d9a) (w 0x15e4144828f0abe 0xfac16785f505ae 0xa2c2f782c90bee 0x1b7636e82a689c7))) (q (q (w 0x2086179820f0922 0x16da411c2c1069d 0x209e2ff882586c2 0xa3c23148298896) (w 0x148426f881d064e 0x155c2aa801109aa 0xfe41d287eb0a7a 0x14d4193453d87d6)) (q (w 0x141426a851b103a 0x4440f850d8a1a 0x17c429e84ed09be 0x15e407b855f0bda) (w 0xb242fb829705ae 0x14f62f782cf0bea 0x138c29a84cd1039 0x14d62af85ed0be2)))) (q (q (q (w 0x146c36687530e55 0x10dc03d8535064e 0x157c2f685f10a1a 0x602286c3eb01ee) (w 0xc9c03d83c70f1e 0x13542578521086e 0xfe43f585570aaa 0xfac29e83a70a1a)) (q (w 0x17dc38085f501ee 0xb5c16482cf0af2 0x17fc2fc88290bde 0x17ac22584430c06) (w 0x1d72286c44d089e 0xb3c2bc85f501ee 0x138c2f7851b05ae 0x150a29ac3130516))) (q (q (w 0x141436682b90d8e 0xa6c1f5831307f6 0x3dc174880c8a7b 0xd02363c3270646) (w 0xcbc35d872b841a 0xa642fd85fd054e 0x17d41ad835505d2 0x17dc16482c50bde)) (q (w 0x146c28e853d0d3a 0xb6c18985350d8e 0x110c30185ff0bf2 0x113422785eb0896) (w 0x14f641285ee8a6b 0x1c742cc46bb8592 0x19c16b85790f1a 0xa5c41082630bde)))))) (q (q (q (q (q (w 0x17fc2fc86bb0bee 0x147434e844d0896 0x1c76167853c8d8f 0x17fc36387538bea) (w 0x3dc40546c78896 0x1b1c24883270bea 0x17fc144844f0bd6 0x124622685f90896)) (q (w 0x17fc24886bb0e01 0x1246226844b0886 0x135421a83c303fd 0xf0e28d85250d9a) (w 0xf1c27184cd03fd 0xc6407483c3064e 0x14d4248850d03a6 0x113c2f5844d0bf2))) (q (q (w 0x110c301844b0bfe 0x124640c85788787 0x11dc01544e385ae 0x8741a0447788fe) (w 0xcbc127838b043b 0x8a416584908a1b 0x112c1ad85fe8a6b 0xd0415783e68d8f)) (q (w 0xd340a9836b0a1a 0x143619784430896 0x1cdc28686c70bf5 0xf0c11785350be6) (w 0x17ba286c44f0bd6 0x113c2f5850d09c6 0xb24115450d8786 0x138c2f5422b845a)))) (q (q (q (w 0x17ba116c3c3089e 0x112c2ff822d06aa 0xc9a116c50d0bfa 0x6ac0fc43c38516) (w 0x143603a817a89c7 0x14d618a83170e5d 0xa5c2a183eb0d91 0xb3c2fb87010bea)) (q (w 0xfc436685050592 0x17e411686010c06 0x5a40c282008d8f 0x11ac15b46c981ee) (w 0x10542a083228e6f 0x148411882a68f1f 0x152428284ff1017 0xfac20c853f0a8a))) (q (q (w 0xbd4301870107e2 0x20362fb82970bf2 0x2034222853d0bfd 0xb2c16b85ef0fda) (w 0x8b430082d10bea 0x1a6419782228a7b 0x14741d3869d0bfa 0xa2c19186ed0a36)) (q (w 0x1c042ff83f107d6 0x17ac22484530c06 0x17d417a82970a7a 0xb2c16885ef0bee) (w 0x8b430085f905ae 0x1aec2fb453d85aa 0x1aee408851c8d33 0x17da376c2950edd))))) (q (q (q (q (w 0x643aa480d8592 0x154212848f0b6e 0x11bc29082010652 0x74c2a5854909aa) (w 0x17d417a86ab0832 0x17dc2af85f1058a 0x11442fc80f70fda 0x114c2f5853d0af2)) (q (w 0x17fc222860307e2 0x17bc11686010d32 0x25c15645f7901a 0x20642fb40978472) (w 0x1a642ff84530bd6 0x7a22fbc53d0af2 0x12420aac43d02aa 0x1bdc2fd44918a7a))) (q (q (w 0x18041bf837b0ba6 0x3b43594699845a 0x5e40dd85990eab 0x1f8c29085f500ea) (w 0x1d942fa480d8a92 0xbf417a819b0b32 0x1a644068415082e 0x114c2ff853d0af2)) (q (w 0xad422a87010bf2 0x112430183f10bee 0x8b430084910bd6 0x1a661b085fe8923) (w 0x1062406c6cd0a11 0x3dc1f886df8dbe 0x17ac30187010fda 0x8b43008453088a)))) (q (q (q (w 0x17dc15a853d0af2 0xd8c3dc48118642 0x1344217881981fe 0x125c24c86cd0d4a) (w 0x17ba40ec3f1092a 0x642fa881f859e 0x207440880a105ea 0x7ac3f680f708ae)) (q (w 0x15e42af85ed0be2 0x10ac19084910a7a 0xc541f5822d0c02 0xbd43b9481d8bee) (w 0x1ba2410c2970ee7 0x14ba1d4c3a9074a 0x20962fa852f859e 0x1a742578521011a))) (q (q (w 0x15e421785510aaa 0x8b430083f10a7a 0x17fc2fb831507d6 0x14bc2ff482988a6) (w 0x14be40e85eb08a6 0x2024008822f05b1 0x137c29785f505ea 0x20a41d383a509da)) (q (w 0x20742f584530bfe 0x17b42f883eb062a 0xad429e822d0c02 0x17d21d2c3210bee) (w 0x10ec16783e70dda 0xd742fd832f0302 0x1ec2f783570bfa 0x1264050809b0032))))))) (q (q (q (q (q (q (w 0x80426784d10d3a 0x17ac0b487ed01ee 0x180c22284490bfe 0x15e41168601074a) (w 0x14d21d2c4910a7a 0x804192815d82ba 0x17c43f680f703f6 0x15e411686010abe)) (q (w 0x17fc24885f70a7a 0x574100443b9022 0xe942db415d83f6 0xbac4088826874b) (w 0x146a297c22d0c02 0x14d619083230d8e 0xefc20a86c70a7d 0x17d21dfc22d0c02))) (q (q (w 0x154434e876f059e 0x180c29a83bf0fd6 0xc441fa83210892 0x20442ff85f70536) (w 0x17bc116860105d6 0x3dc36f429b8a5e 0xc4414d85eb0fda 0x8b430082eb07ea)) (q (w 0xa6e2fb853d0af2 0x180c1dfc4490bd5 0x105420e83f10fda 0xefa297c22d0c02) (w 0xc8c194870101ee 0xa2429785490a42 0xbe440885ff06fa 0x14f42bc822d0c02)))) (q (q (q (w 0xefe19085f7056a 0x1484100816b0875 0x12442a5854909aa 0x3dc11686010fda) (w 0x20442ff853d0af2 0x3dc1e283288877 0x20442ff853d0af2 0x18043f6843b083a)) (q (w 0x1f415c452f845a 0x8040b5837302ba 0x146c292850509aa 0xf441ec83f50a5e) (w 0x17fc21d8419083a 0x157c2f685f11022 0x1fb41df84910bee 0x15e407b822d0c02))) (q (q (w 0xbd4412415d8a7a 0x5742db822d0c02 0x1a9440c87ea86e7 0x149428e86cd09aa) (w 0x17ea21dc3f10a36 0xde41bb85d30fca 0x17ea297c22d0c02 0xa4c1e7839506be)) (q (w 0x74c1d1848909f6 0x1b342e985090fd6 0x55c0ad816702be 0x14bc07f87310a7e) (w 0x17fc3f6855f0be2 0xfac116860107e2 0xa3440f452f850a 0x14240e881d30dd2))))) (q (q (q (q (w 0x14bc3dc84cd0d9a 0x17b42f8843b064e 0x3dc3f684910abe 0xbf42cc853d0af2) (w 0x57417582f50bea 0x1c041df822d0c02 0x180c1f58321056a 0x17dc1b985ff088a)) (q (w 0x1c742ff415d8b6e 0x8b60ae85eb08a6 0xdce03485390b31 0xe94033822d0bea) (w 0x17ac1df853d0af2 0x19c1b9422d82ba 0x17fc116829b0ea6 0x15e40ae85eb08a6))) (q (q (w 0x114434c415d8a7a 0x8b62db815d0bf2 0x17e411682d30bdd 0x14ac050415d82ba) (w 0xa6e02c8180845b 0x1ba21b9c1b90db5 0xc8a1d2c3170622 0xfd420c43bf8e6e)) (q (w 0x1176035845c8877 0x124621986eb0649 0x3dc295c2f50649 0x14d62a685328a5f) (w 0x1a7417a87030edd 0x145411345398d4a 0xde420b451588ca 0xbc421d453d87e6)))) (q (q (q (w 0x101c20887a485e3 0xf9c03181988877 0x54c1a6840f06de 0x1b741914199865e) (w 0x168e2d182568abf 0x1b7a2f6c3f10ef1 0xc040f045ef85fa 0x17d617a84188be3)) (q (w 0x17de07b81850e71 0x1ba405983ff0319 0x10521ffc485094a 0x1c1a2fdc2f50fc6) (w 0xbf424845ff8d4a 0x198433485a5062a 0x114c33e469987d6 0x114c34946c78c22))) (q (q (w 0x1aec19246ed8892 0x189631281788d77 0x53c0934701835e 0x183c2298672824f) (w 0x1c0e4038436829f 0x1c7622884550c2d 0x1bb430d84450c2d 0x185c22586188ddb)) (q (w 0x114c22786908e6f 0x5942ed47378e6e 0x110c2f447538c1a 0xc7430c47b98bce) (w 0x1f8e3dc8165063b 0xf3c12082710441 0x10dc04881e08443 0x146c28e85050d3a)))))) (q (q (q (q (q (w 0x110c3494091864a 0xbd404842418d22 0x9c60d587068123 0x1dba3f2c1f30dbd) (w 0x24404a80930e06 0x6dc0ca4091852e 0x1cc2d54093880e 0x108c0e786f2812b)) (q (w 0x1bce0cd81b702ba 0x1c0e03483010f0d 0x1a418085010551 0x20260da8178900f) (w 0xf22408c7d90bb5 0xc5404848198746 0x198407686988123 0xfac04846998b4a))) (q (q (w 0x20761fb815c8123 0x1aea40fc0f10ae5 0x118235dc0f105ee 0x1c32230c02b023e) (w 0xebc218470d810e 0x3fa1d7c3e903a2 0x17c27c482586fe 0x1c060cd870089f3)) (q (w 0x209e19485410839 0x5ea414c0ed05fa 0x14e428e482b80e6 0x105a389c0f70e26) (w 0x1a943c1481d903a 0x3c441347838d3a 0xa2c414482785fa 0x66c0da881c905b)))) (q (q (q (w 0x10be1f8842e903b 0xc542a183d9056d 0x11ae23582bc905f 0xa3614680f90651) (w 0x20c615080890585 0x87a06ec0dd03d1 0x17fc2a84833849e 0x1d1603487448bff)) (q (w 0x20d607682f70df2 0x54c127836b0439 0x105241bc32f069a 0x49c0cb48398d4a) (w 0x2f605e82550996 0x7fa093c1850d79 0x1a8404d44cb89a2 0x13f618084fc8d7b))) (q (q (w 0x126e04f849b0229 0x95a21dc40f0875 0xe3c1cc483b8be6 0xe6638e86c6871f) (w 0xb7a363c1a10f3d 0x1fb43fc42df87f6 0x2f620880bc8e3b 0x1ec2288c1ad0a21)) (q (w 0x69c3bd479f830a 0x143e2ae850e8ef7 0x10fa3d8c65b0f65 0x6b4413443f801e) (w 0x1c060d587008f67 0xe9229bc2790a6d 0x9ec1d443a584f2 0x1fb61f5882e8753))))) (q (q (q (q (w 0xa4a065c2790195 0x96c23f84f3074e 0x14c23184df0022 0x9ec00783250646) (w 0x150c0a5843701aa 0xa9c2a485210462 0xc5415b854509fe 0x1fac282829707d6)) (q (w 0xfc420c853f0d9a 0x82c21f405385ea 0xade0d587fc8463 0x1e9221fc06909f9) (w 0x1e921c4c39b0712 0x20221c9c393070e 0xc54248439b80ee 0x13f617e80f109bf))) (q (q (w 0x13323fcc2f90839 0xab23fec533101a 0xd542e6480d85ea 0x1a242228684904f) (w 0x186c2238610905f 0x15c42238568907b 0x210622385e8907f 0x210e16582d70451)) (q (w 0x2116342835f0c75 0x211e1ae83610c6d 0xd442e54845908a 0x1a2a1a8c5c90b9a) (w 0x1a12424c35306ba 0xd44424868306ae 0x16f441385ca86a3 0x21141ad85c8904f)))) (q (q (q (w 0xfc42a148498776 0x171c0b4867c9097 0x213e2a88430909b 0x1c1a428c4d50d95) (w 0x214e0d584e30d4e 0x21560d582f50fe5 0x215e16982c70451 0x216616282cf0451)) (q (w 0x5e200ec0a70039 0xa0c18640a780b6 0x144c32e430d84fe 0xa0c1fb83f11076) (w 0x94412982810496 0x61416585828503 0x73c21181fb0c8e 0x6cc2d185f301e2))) (q (q (w 0x944129824b037e 0x1354229860b0336 0x3fc29f854b0d9a 0x114432545f38336) (w 0x111432e45f38be6 0x9441c483710be6 0x18bc03a82208713 0xf340bc835f003a)) (q (w 0x9f4141838f0712 0x195413f8251007e 0xe8200ec3370b82 0xcdc129824b0896) (w 0x9fe088817e8443 0x7632a801d0441 0x7a4186804304fd 0x9fe02180410443))))))))) (q (q (q (q (q (q (q (q (w 0xe6c10080f10b45 0x1cc42a5858309aa 0x944129824b01fe 0x190c02986468713) (w 0x6142c182d10596 0x192c32e827f0712 0x57c0d58451088a 0x176414084530c16)) (q (w 0x193c1cb83950726 0x19541288253003a 0xaca00ec5c106e2 0x6f437d427f853e) (w 0xe5e08487768713 0x5e21d0c1b702f1 0x6cc11043cd80ee 0x1114020810902ee))) (q (q (w 0xf3c021845302de 0x7432a827d0506 0x1cc2d1401d807e 0x92c0cd81ad02f2) (w 0x1b7a01fc25104a6 0x191c01f80f7062a 0xb242c1865d05ea 0xb5c222864b0c86)) (q (w 0xa0432a8451059e 0xfc1af862e807f 0x762e0801d0c9e 0x195400e844b0cb1) (w 0x74229860a803b 0x1c9420a401d8caa 0xc341ae864e807f 0xd5c3284041803a)))) (q (q (q (w 0x138200ec01d0082 0x6b409340418926 0x7600e85c08087 0x802077c28f01dd) (w 0xf320b7c0f902d6 0x112c2d742218386 0x2cc37e80808497 0x94e411818284a3)) (q (w 0x11213ec2050301 0x7437f4045803a 0x77e00e81de8503 0x1de200ec01d04ad) (w 0x5943dd425787a2 0x19ac22186688507 0x110c223867e861b 0x124c3a786948927))) (q (q (w 0xfb61f686768927 0x138622a84490d01 0x20f21f6c3ed0d1d 0x1ec04f458389c2) (w 0x86c00e45a388de 0x1766106870e8b83 0x17ce20585c10689 0x142a305c39d0039)) (q (w 0x33c128462f8812 0x164c1f4858c819f 0xfa41f586708c87 0x1f243c243ed87da) (w 0x186c1f5860e8c8f 0x164c1f585868c97 0x19461e986968c9f 0x1dca32ac6e10401))))) (q (q (q (q (w 0x102c2e0465980ce 0x17d61e885f48cbb 0x1a5e22284470cf9 0x19d237ec00b0059) (w 0x19b237fc69507d6 0x1a32392c68107d6 0x19ca398c69507d2 0x2e23a7c69307d6)) (q (w 0x79422040b9881a 0x6142e241e5876e 0xfac2d343b78c1e 0xfac31947738b66) (w 0xfac32f47778c7e 0x10b436f47798cd6 0x3dc1e882f50d56 0x3ee07d82808f93))) (q (q (w 0x73c3d0854d0845 0x29605280fa8a9b 0x155434e84af1015 0x185a07dc2970aa2) (w 0xd8434847a186c2 0x19ba405c0530b9e 0x1714319882386be 0x18fc1b086929077)) (q (w 0x19e41ad867c907b 0xf400f485b8c6a 0x20c0c080a902aa 0x5ec085832f069a) (w 0x1dc0da81bf014a 0x29642182d7079a 0x17121e6c19b1015 0x5e435883cd1046)))) (q (q (q (w 0xb4441b82cb00e2 0x170a1e6c2d71086 0x20dc1e686b1908a 0xf3616b884305a2) (w 0x66c37987850c79 0x19c28e81790d4a 0xbdc0b486bb064a 0x18ec18a829701e2)) (q (w 0x18cc31885bd0b3e 0xb4416b82cb079a 0x84436e874a879b 0x1a4c14b80f105ee) (w 0x18fc33585b30d12 0x20dc16583cd0cee 0x216c16b884305a2 0x210c1688837014a))) (q (q (w 0xa2c2af43cd85ae 0xc5414b82f70422 0x181c2cd86130c2e 0x186c30786110c1a) (w 0xb5c1658837079a 0xf3605282d11086 0x155c078815f0eb5 0x10d42e785b10bce)) (q (w 0x213a2afc31500a6 0x19d417b83f10f06 0x13f22afc55f0b4e 0x169433484fd87e2) (w 0x66c0e4855f0cbe 0x1c404181790302 0xe8c1e5870f041a 0x112c19787c3069a)))))) (q (q (q (q (q (w 0x84436e83248abf 0x18f434380f105ee 0xc5414b80530b62 0x1c40bc819b1076) (w 0x1b7a36ec2d70596 0xfc43adc2fd035a 0x19a4405c31501e2 0x157c36e865f0b4a)) (q (w 0x210c22582d10596 0x133c38b81808abf 0x1c3c10687830106 0xd342f483cb02be) (w 0x112c34a832f0f86 0x1c5e1af86888dbb 0x3c417b81ad0dba 0x18fc33585b30d2a))) (q (q (w 0x210c16b855f0ba2 0xd322afc44b05a2 0x19e4197870f0796 0x13fc153820d0422) (w 0xc040d684190a8a 0x16a433f829707e2 0x1a0433686350cc2 0x210c16b82cb0abe)) (q (w 0x6022afc44b05a2 0x66c0e481790146 0xfc402980fb0866 0x166c30c831505ee) (w 0x183c308860d0c0e 0xf34225855f0c36 0xb2c16b82d1014a 0x36c00f80a88147)))) (q (q (q (w 0x3a4192401f807a 0x2963668422807b 0x2a633a84230c01 0x118c212815b03fd) (w 0x169c211859881b7 0x8243f6862081f7 0x492104c6cd0a0a 0x14843a54125896e)) (q (w 0x12de0db86fa879b 0x177a2afc0f10eb5 0x66c37d459982be 0x5fc0a681108dbb) (w 0xb4432f414d8326 0x28e05188028eb7 0x10c41d783ab0a6d 0x14de189875c8757))) (q (q (w 0x5da3aec3491005 0xe8c21a47ed836e 0x213e0e086fa9047 0x1ba42dc15f09c5) (w 0x1e12000c0010916 0xe82037c1ad0d5a 0xff435d815d00ce 0x5a440983c28917)) (q (w 0x1aee02883288d5b 0x12442a881f50f99 0x1f920fac3f10a12 0x7d61f881f503da) (w 0xea236bc6d709dd 0xfee21a843307f6 0x1f961d4881b0861 0x3c424883d90915))))) (q (q (q (q (w 0x6842e9448b85ee 0x1e4c30045d38bce 0xbf4037479390b6 0x6a40fd481381e2) (w 0x9e421a481b81e2 0x1b840fe485d84f6 0x217e0b286e18e96 0x3e40ff80550651)) (q (w 0xf618c803c81f3 0x14a427f8817054d 0x1ec240bc5450a53 0xd0a3d8c16702b6) (w 0xc641d443318662 0xbcc14483288687 0x5b625f816c8513 0x282125c2f70495))) (q (q (w 0xc0403742f3802a 0xea62d481c500df 0xd0e21883430865 0x3f4219c4270025) (w 0x21861ae858a897f 0xe823f2c20f0fc9 0x574431c18100b2 0x163a432c1c9039e)) (q (w 0xca42bf828b0896 0x134c2c385210592 0xbdc0af81fd0de6 0x7042b9857701e2) (w 0x16240bc819b0386 0x4a433c57510ca 0x108636183e70842 0x54416181110696)))) (q (q (q (w 0xc540c081830b0e 0x122c02c805d061e 0x104c03980fd0ae6 0x28c43388650b12) (w 0x99c0af802c90cf 0x7ec3db879f0016 0x134406282ad0402 0x125c24c84a90d3a)) (q (w 0xeb23dbc069030a 0x13cc26b847f07f2 0x14a21d6c29309ea 0xeb212fc25b04be) (w 0x11da1fcc2390686 0x81c1fc44f38006 0x284156876d04ba 0x1abc1fcc74d10ba))) (q (q (w 0x282434c3290a6e 0xca443480510d5e 0x1a7424c8521007a 0x133c26884d30d9a) (w 0x21a607b81ff099a 0x1b3434e849907f1 0x14dc26684cf09a2 0x20c4339486b8652)) (q (w 0x1bc4361844b0696 0x5a402c805d0306 0x112c1e385cc90db 0xca4187831510da) (w 0xf1e0bc80f7064a 0x5141d887e502d9 0x10c4187831310da 0x81c00284910a86))))))) (q (q (q (q (q (q (w 0x217405082ad0eda 0x1474366846f0d3a 0x3dc1e3851b0a4a 0x1643481790d5e) (w 0x14740b6c69d0ed9 0xf1e18c803d0922 0x112c2ae81690ad9 0x21b63f780a08fcb)) (q (w 0x1402a804f0459 0x21a435783c70fca 0x1abc435400581ee 0x124418c84d30a42) (w 0x1cc2d7422d87fa 0xec12e83aa8fcb 0x125c26086cd0d3a 0x117c3a38173092a))) (q (q (w 0x9e41fe80810166 0x123c18a83190626 0x97410383ad0426 0x125c366869d055a) (w 0x12940408747092a 0x5a406d8485091e 0xc4c13c82e502b6 0xff424883150632)) (q (w 0x8b43c881ff0a66 0x14357815d01ee 0x79a01dc0f70652 0x11bc218809b028a) (w 0xec28d85250d9a 0xc5418c82790d5e 0x8b40ff83fd0922 0xee002815d01ee)))) (q (q (q (w 0xec06dc7570ab5 0x57407b822d0f22 0x1d440ff4005800a 0x28201dc16b051e) (w 0x134c24c85210d76 0x21b407c416b89a2 0x14357816b009a 0x2ec1c7400581ee)) (q (w 0x101c12585e5027a 0x8fc1ae8094809b 0xbdc0bc81770fb6 0x1794026817c8177) (w 0x112c21480bb0496 0x136173815d080e 0x3f205dc0730b39 0x104c051801300e6))) (q (q (w 0xb9c0268179030e 0x132a002c867000a 0x3dc29881670932 0x5740538092809b) (w 0x14049c1c9039e 0x3dc1e3886a800b 0x72053c4d30a42 0x42c1c5839d017a)) (q (w 0x2f6173842902ee 0x3e603380a7080e 0x4d408b805b032d 0x124173842906e2) (w 0x126405080f90076 0x7fc26784d10972 0x101c09580f702ca 0x29a01dc17900ce))))) (q (q (q (q (w 0x5c40af81ff017a 0x19c203812b01ee 0x19c01d8171009a 0x104040403b82f2) (w 0xf7c09180bb0552 0x26c128818d031e 0x1e2429b817900ce 0x1264290885d03ae)) (q (w 0x134c26086cd0d3a 0x7ec26684cf09a2 0xec0ae83fd033a 0x5ac053403b81ee) (w 0xbdc02dc81b0083 0x24c07b803b00d2 0xafa002c867000a 0xd2c418403b830a))) (q (q (w 0x17436186f1076e 0x24e0bc80590306 0x16f405ec28b1069 0xedc08482c90b92) (w 0x26207cc1710b6a 0x81c1a183b1001e 0xab41448027004a 0x1264290802f018a)) (q (w 0x134c36684a90d3a 0x7f426684cf09a2 0xbdc1e3816510be 0x5c40cf83fd01ee) (w 0xc54049815d01f2 0x122c18782790626 0xec02c81810392 0x6140bc817700ce)))) (q (q (q (w 0x16a002c867000a 0xee17b806901ee 0x16e032815101b9 0x24e0db84130865) (w 0x73c07b80410965 0x24a020c2f700d2 0x28c00281c301fa 0x16a40e187de800b)) (q (w 0x3e635e81fe81bb 0x19f206ec00501b9 0x1c2c3cb844b06ba 0x108209ac5c70bbe) (w 0x60c0a88111065e 0x16402e810b0302 0x24c209817902ee 0x3f409a80938256))) (q (q (w 0x28c00280dd017e 0xfc40d586aa800b 0xe0412f877c81bb 0x84440b84148223) (w 0x444374829306ee 0xbd41f885370652 0x1ba2088c48909f6 0x2c41c0837705be)) (q (w 0x146c28e86a5082a 0xfc424084a30222 0x133c3c940b185ea 0x6d43c285770d4a) (w 0x4d62c8819b037e 0x15ca09ec0730ee1 0x15cc09a88130eae 0x142c882f51026)))))) (q (q (q (q (q (w 0x4f42b941358146 0x6d43ab416b835a 0x5ac02987b482fb 0x15d409a81c90302) (w 0x4d600280a30b22 0x1b3407b804d07f1 0x1264267869d099a 0x1ac179419789a2)) (q (w 0x81e428850283af 0x56c0b480db0221 0x66c02681970d96 0x1244189831904f2) (w 0x1aac3b880bb00ce 0x3dc194881307e2 0x27405840db85ea 0x1b2c237815b02d2))) (q (q (w 0x13406d80a70a4a 0x1f6c04a80bb047e 0xc643b8817700ce 0x12440cd81a104f2) (w 0xfc407b86ab01ba 0xa9409a881305ea 0x11a204ec42b03d6 0x254040826506ee)) (q (w 0x1e540f08747055a 0x1dc40bb80670fb6 0x10540cd81ab035a 0x1a9420f864d0f0a) (w 0x1474366846f0d3a 0xbd41f8851b0a4a 0x2ee3af81788163 0x73c0ae80db8366)))) (q (q (q (w 0x125c0f787cc81bb 0x175c00c809f0936 0x5fc03d810d0592 0xfc406e85dd0302) (w 0xc5407b81c905ea 0x14b42e240dd8a5e 0xc540e480dd0223 0x48409c40dd8a5e)) (q (w 0xa1c06584f306f2 0x1a4035845d0036 0x123c0408747013e 0x57c212848108e6) (w 0x13fc3dd874d0c9a 0x151426a846f097a 0x3740d584190a96 0x153c0e981d107e2))) (q (q (w 0xc5417a80f70652 0xb242eb40818a5e 0x1e7a09cc5dd01bb 0x4e40d584190d4e) (w 0x204146811101b6 0xfc4058852f062a 0x5740e981c905ea 0xa9409a809d039e)) (q (w 0x16f2040c42b03d6 0x165204ec5c50592 0x1a40bc80db836a 0x27404b809900ce) (w 0x13fc2908329026b 0x152c2a2854908de 0x6040ae841900f6 0xfc40e481cf03da))))) (q (q (q (q (w 0x61404880f705ea 0x6b411f87708273 0x79e00781e683df 0x1574287817307fd) (w 0x4d4034806b02ba 0x25c14381e70132 0xca40a28055013a 0x148421881fd0c9a)) (q (w 0x1b3426a846f09fe 0x152c2a285490982 0x4e40f784190a7e 0x7d413c83190626) (w 0xfc40c280f70122 0x1b6209ac08105ea 0x48422f422d8366 0xde409d8133004e))) (q (q (w 0x32c2b9822d0aee 0x10940ae832902fa 0x7c40e781f303a2 0x1484146854b097a) (w 0x162c17a84190a92 0x5ac2ac858106be 0x15ca11fc57d07e2 0x7f4078824b82fa)) (q (w 0x946116857702be 0xa142bb8395079d 0xca40ab815f0b1e 0x60212fc1fd0e96) (w 0x22435b82a100b6 0x15cc147c07300b7 0xe8c128825f01e2 0xd7c2c5823f0862)))) (q (q (q (w 0x14c2c3842b03d6 0x152c26a853f0d9a 0x1524290857f03ea 0xbd41f8816b0832) (w 0x14c2c382c90aea 0x28c040813502d6 0x173a040c42b03d6 0x1a1a09ac591030a)) (q (w 0x57c1af85e7045a 0xb2431e80190936 0x3dc19283150cea 0x5fc086818100f6) (w 0x1fbc0e786010392 0x16c403482f70e8e 0x18040c0807b02fa 0x1a1a11fc1c9039e))) (q (q (w 0xa86116825f86be 0x1b2c0da86af032d 0x179c01d815f0b62 0x19d4164863d0542) (w 0xf41948325062a 0x4d411f80f70a6e 0x1404080a30b22 0x65e21581eb054a)) (q (w 0x1d1c3b6854303cd 0x56c0bc8067078e 0x14cc0ff819b02ce 0x1b3426a846f0d3a) (w 0x65c28d85250a3a 0x4d411f80f70cae 0x1404080a30b22 0x56e21581eb054a)))))))) (q (q (q (q (q (q (q (w 0x56c17b817d0b61 0x7ac15280050102 0x1f642f3415b8856 0xb2400c863c832f) (w 0x126425880a90fd2 0x57c26684d10d9a 0x57411f80f709de 0x57402085b1032e)) (q (w 0x20409a859102b6 0x7ac05182a5000a 0x1404085cf0856 0x10621581eb054a) (w 0x4bc24281d103f9 0x144405a80c5094a 0x6d42bb857301e2 0x5ec0bb80670366))) (q (q (w 0x16042ac8103030e 0xf42a584ad09aa 0x5ac3c285490a42 0xd9c238403d85ea) (w 0x1c9c1a183ab0292 0x1dbc15683df041e 0xa342a284ff0982 0x10c418985490a42)) (q (w 0x14fc36683f1039e 0x2014040c2f50f0a 0x7d4189803d02ba 0xb24290857f051a) (w 0x14c3c285870a92 0x28c2ac857d02d6 0x10408181eb0856 0x25c04c415b85ea)))) (q (q (q (w 0x51402a81e7013a 0x13fc0fe83290862 0x133c24b851d0aa2 0x19c3c285390a8a) (w 0xc6409c817b03de 0x61404881f504f2 0x104081815b01ee 0x142204bc2f507e2)) (q (w 0xf40ae81cf0102 0xa340bd80670f2a 0x1b3427f85210afe 0x14fc2a285490592) (w 0x5ac02987850b0e 0x7ac05185590afa 0xbd402081030856 0x1d1c02a81e6807b))) (q (q (w 0x14e426784970f76 0xca4033819b062a 0x5ec0bb854f0a5e 0xbd40e881d30162) (w 0x1ffc355405581ee 0x40c04b803d00aa 0x80201ec3f10082 0x12a426880c5025e)) (q (w 0x4d43a384970932 0x16c40c082f700f6 0x6d42c885e7038a 0x19c0cd81b70366) (w 0x574081817b02ee 0x7ac05181cf0392 0x1562158041007a 0x179c2d881350075))))) (q (q (q (q (w 0x5dc2c881b3036a 0x7ac21580a30fda 0x15401e80410206 0x5dc0e184be8077) (w 0xa940c285910103 0x40c0f5842b0146 0x25e01d803d0082 0x10408182a50101)) (q (w 0x28c01e85910076 0x3f2040c1eb0856 0x29c1738013018e 0x66c0338533009a) (w 0x28c152817702f6 0x10408181eb0856 0x25c0408055007a 0xa9421940558076))) (q (q (w 0x173c0e180fd02ee 0x7ac21580a302ee 0xec01e80410206 0x1bac1e1403b80aa) (w 0x1063ac8180807b 0xfc40af83010fa1 0x19fc2ef85a9038a 0x66c0db81b3036a)) (q (w 0x6140e785f90176 0x10ac051803b0b12 0x2fc3ef405583d6 0x154002867f0752) (w 0xec0518589030a 0x203c21581eb054a 0x6fc1d4867e800b 0x3cc24040818382)))) (q (q (q (w 0x119c0a481d7012f 0xd940598173031e 0x7ac02d866d0636 0x188c2b486490856) (w 0x1eac253815d030a 0xe1417784d709e2 0x10c440e87850a7a 0x1b3435284990a12)) (q (w 0x133426784d10982 0xea427180bf036a 0x66c311864907e2 0x1404085df02be) (w 0x28c2c4818500aa 0x29e21581eb0076 0x19fc0e180fd0125 0x1404085df014e))) (q (q (w 0x1624152818500aa 0xec0f5842b0146 0x1c9c0968416800b 0x1561f884c30d4a) (w 0x1601d80050b8d 0xee2bc81b30aed 0x16da040c2dd0169 0x1144384409381b6)) (q (w 0x29e00282d30afe 0xe82058c44d0009 0x15d2059c6c300ba 0xbbc20c40a7814e) (w 0x1416a80a6818f 0x4b60d686b4814f 0x12097c1ab1049 0xb4c319413985aa)))))) (q (q (q (q (q (w 0xd5416985bc828b 0x11442e585cd0293 0x21242e6415b830a 0x215c41b418f8b7a) (w 0x746169818f032f 0x10ac152815b08a2 0x29e0538005030a 0x21e04380b700c9)) (q (w 0x2de2c783570b19 0x18ec0adc3570b79 0x209c40180b683a7 0x4b205bc00505a6) (w 0x6b409381f58d4e 0x83e04a8178824f 0x1ea211fc5ab036a 0x8fc1168597036a))) (q (q (w 0xa863518178847f 0xafe16983590c75 0xafa037c0eb00dd 0x5e215fc00506ae) (w 0x1a9c09742dd8f8a 0x5742f181cf09de 0x16b416e81b5037e 0x1a2c1f8812f824e)) (q (w 0x2dc05382bf0d1a 0x17340a48004816f 0xafe24e809a8293 0x2de05b81490b95) (w 0x14ea0a4c7d90b69 0x1416a82dd85a6 0x10c41de80fe85bf 0x133426786cd0d4a)))) (q (q (q (w 0x4e42ba41f983f2 0x6d405d413985be 0xb4c0cb42df8b56 0x10ac15282df032f) (w 0x73c0ae83f1024e 0x4e405b800506ba 0x16ac0df820e85bf 0x7e2172c5e1041f)) (q (w 0x29e1f88169014e 0xb4c1b087570b3d 0x66c1f88127000a 0x29e09c82df014e) (w 0x1421582a503a1 0x1f72053c0b7014e 0x3ac18081398f6e 0x65c169884483a3))) (q (q (w 0xb7e21581f9854a 0x29c2e682f3800a 0xbcc05b40a7816e 0x12053c0a70b9e) (w 0x4b2002c0a708a2 0x29e0758069057e 0x1205bc3710e1d 0x1a843c840058162)) (q (w 0x101400e40b18fba 0x25e0728096857f 0x396075806901f1 0xbce0cd86fb02d5) (w 0x26a189c34906a1 0xe4a04dc0eb00d2 0x6b412b431b8722 0x7e06f801e84af))))) (q (q (q (q (w 0x13f2024c04909e5 0x61402640df87d6 0x1260068048809b 0xc960b2884f0b69) (w 0x193c1a1c2c90afd 0xd4616b86328697 0x10ac1a583610ae9 0x5160a2872486cf)) (q (w 0xd421bbc2cb0ee5 0xb2c1f643818596 0x7ac16a84568717 0xbdc07886e0871f) (w 0xb2c3368351033e 0x57416a822106ee 0xc9625b83250443 0xe3a1a8c3670009))) (q (q (w 0xd9e1a883bb0856 0x73c19281690441 0xd9c1f584b702ba 0x88600283510856) (w 0xf44215812f0e61 0x8840c2800507d2 0x7ac0fc8456825f 0x4be215812f0776)) (q (w 0x4bc00283e90b95 0x63c0cb845683f3 0x4bc0fc85c50592 0xfac21582a503d6) (w 0x3e2097c3bb000a 0x72433d80f70e5a 0x101c1f6814d058e 0x1e340e48206829b)))) (q (q (q (w 0x11343b981810cda 0xe841e9876300b2 0x65e19780b2831f 0x5340c782c9108e) (w 0x5a40db83a100ce 0x1a7c3ab414d830a 0x133c28b8144831f 0x1d8c3b984b30162)) (q (w 0x5740e783d3030a 0x141f483eb029a 0x5162158221025e 0x3e20c7c18f0b3d) (w 0x5e40c68067019e 0x167c0c781c3033a 0x1a74290878d0a6e 0x133426784d30982))) (q (q (w 0xd8431a80f70d96 0x73c0a282c70592 0xfa41f5814d02ba 0x141ea83d107a6) (w 0x6140b4812f0856 0xb1c2e240cf8442 0x1e3417b86f8828b 0x16f42e385950516)) (q (w 0x17143b181c50592 0x141e983eb028a 0x33e067812f0442 0x21633a80850b21) (w 0x1d3a097c4510b1d 0x516097873f08a2 0x5361e8855f0b11 0x53439f855f0cd9))))))) (q (q (q (q (q (w 0x2160c0808507a2 0x92c39f817d0b4d 0x21940978085810a 0x73c0ae81c9019e) (w 0x212097c42d07d6 0x10ac0978145096e 0x10b41f581c9019e 0x21600281cf02ba)) (q (w 0x4be2c782cb0ce5 0x15d20a2c38b0c85 0x19442c5805b04a2 0x151403384d509fe) (w 0xbd42fa87870a96 0x16442c4834b02d6 0xf4c1e881eb0c9e 0xa9c1e585d8829b))) (q (q (w 0x151419784ff069a 0xd7c17a85f50cde 0x1ddc0cd866d0cea 0x210c37d82cb0b8a) (w 0x514228814d05ae 0x214067842b025e 0x21600283eb07a6 0x33c042844b025d)) (q (w 0x15fa042c00507d6 0x2142c282cf06b2 0xb7422b412f8eba 0x104c21581eb0b1e) (w 0x15dc2ff8422828b 0x1d940da81bf0af2 0x5ac1f8855f0ae6 0x9a41b2414d862a)))) (q (q (q (w 0x3a41ef84170832 0x2fc03d81fd0572 0x15e40e38065039e 0x131435284af02f2) (w 0xa7420882e309aa 0x155415782b105b6 0xd042e085570aa2 0xe8c1e583b30fd6)) (q (w 0xcbc2bb834d02be 0xc540a6858b0f86 0xb1442c85870c9e 0x5ac0a284510b12) (w 0x16142be85810b1a 0x104c042842b03d6 0x1d6a032c12f07e2 0xb5405183eb0596))) (q (q (w 0x2140f580650856 0x70c40f86f280cb 0x16242c3807502f2 0x163c0b482c5089a) (w 0x1942c285910896 0xb2c3bc4065810a 0x7ac16a80a305a2 0x19603280850856)) (q (w 0xb442e140e98aea 0x19604280e900ca 0x492042c15f10a5 0x1d3a074c15f02ce) (w 0x4962158779019e 0x170c097c3610ccd 0x170a0a2c0050c62 0x33c0a6c66306ba))))) (w 0x2cf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19948530528352378747404292),(2,69826907906113),(8,179227241021511),(9,8117522257818525302908),(13,9740205152083120300036),(14,15705260236),(15,900824939506114708),(22,212522434585259103273066868442397856799337966311882756),(23,14093884494345543311407),(29,851263896349409304),(30,14130714920552032182304),(31,1535796200598241372),(32,1556668),(33,96718677764131256136867865),(34,11678236816),(36,23576857594766550171230217),(38,29318849481630058291560465),(41,4686035998007800537148),(42,8458079279273944582846546448883757),(45,1144032515738517652),(50,8523358232),(55,314474552046588807581108772889),(63,13489586216),(64,1270060728543592475),(66,314474552636884617939814555689),(67,115459392512148),(70,7140255034235639892578951104208921),(72,38388006895679902000291865),(73,103907741466652),(74,125354325606428),(75,118477608307068424572575750),(77,84627943612281336904228886),(78,5771952168),(81,1144037463540572278),(82,15237582615368918638651),(83,309521885195082572209284390934),(84,945862360236710454566627057729),(88,2576076491535735208927765536677913),(89,16980394171),(91,127008962543725),(92,1148522371202113693),(93,1540159),(94,34155881083312061513179161),(99,14020088513048997437500),(101,2576128492272047016320048250077190),(102,1585320401322631191),(103,69826572361793),(109,103916398510108),(110,118209043300396),(111,38388006895679900658155549),(114,210469454010731877566282670102),(116,17613853133046236291952358486117171206),(119,12987016787981905403921),(122,106390084321065884673318929),(124,160950945523554989120541605908),(125,945850874408271339471099142172),(126,1008911880453062808),(127,1711437685778645052),(128,127243058301481241373081635),(136,12751388712),(146,8855401042257598406721),(147,309521886228190317278174355481),(148,128655344099495),(150,14020088513048594620445),(151,1080980464439205929),(154,1134990677303107641),(156,1416222558142351138764781606092935630772445190),(158,1286205),(162,8855392028461273890881),(164,10536452136),(166,125358553571412),(167,117655261069376),(169,9372026982013385588934),(170,1076465876877131934),(173,109958746923080),(174,1523770),(179,1026937271796768833),(182,1878068670753316884),(183,96718234970215894344990737),(184,16979460136),(190,1532061),(200,1053962173263904832),(203,139103724937403),(204,76775645023141754471694523),(226,1008892082800304153),(232,172884213307468835771723482854140011552774),(233,131954817949768),(235,84627943571740694122012677),(236,193137991266184144307630505990),(239,12953575568),(240,1531274456680013844),(242,1148555359436914863),(243,3173191286739758669840),(247,68723839311912),(250,11843372712350867529757),(260,15237974445029845393470),(263,125355936219164),(266,11953868503918762827780),(267,11953940561512800755716),(268,1139548709803630793),(270,8707894651364618895560),(273,1022608296254307197447427514450),(275,12913288357382577635358),(276,14362935495),(277,1884359),(278,15369461933),(280,3136320309993406652420),(287,102811048443932),(288,131949852065904),(292,12950091770787864870978),(297,127008761372838),(299,14020088511400132485149),(302,1531270607986597908),(303,1135032458745028649),(305,1531270608053706772),(312,14020097521898190544941),(313,1067470223769706644),(318,12953329814),(319,120960574849172),(320,10805756048),(321,792315780876008606474164346905),(324,12987016787981436035104),(326,12986944727637813633041),(327,1144032515738517661),(328,12396644407632368042000),(329,12396716465226405969936),(333,1556629),(334,137454121869525),(336,1884348),(347,37783433377453643022049312),(349,12618104419007823659030),(351,139105067155660),(367,8855477610598089007145),(370,125351036813340),(374,12986944727088997072925),(376,1711436583984922653),(377,68723839311896),(381,12987016787980898795549),(388,9298226489421435977940),(389,1135030266232471708),(390,116556689277012),(393,16107995239),(397,1085497817693896828),(398,105561572999232),(399,1008928926708973726),(408,129758144536740),(409,132506923622598),(417,118207701123096),(419,1062975420436349077),(434,28683330126454147512456834814838543505086860214300),(436,128452869835063674763231274),(441,14295769261),(442,973055027054508584266096984109),(448,10268360776),(452,16980123801),(459,125906632155284),(460,7516979264),(461,12550643865),(463,250093207523047756379608817689),(466,2150175607069896720337866078683142),(471,14093884496543895527471),(475,963875879145381913),(476,1144046262788374702),(479,292183169190877664491053121606),(481,12987016787982039982112),(486,15827815375333176713248),(502,139653413519479),(509,519972560543231193803855317375378369150982),(525,309521886043754412736338427924),(527,1720444884832141391),(529,14093884482798926438459),(535,14093884498194169970782),(537,76472380361395143043121276),(538,1720444884026638398),(539,12618104422856248696854),(541,138002401026172),(543,309510702520570672447161049110),(556,1751936541212590084),(557,14352044320389790793794),(558,118780098020886115820675078),(559,1787965338231554052),(560,12629004745081068440525784533113552900),(561,14610172612439680614406),(562,14794766178158820032578),(565,13023932792477858709526),(566,3514709),(567,3547417),(570,3350793),(571,1582216129874555527191914881269764),(572,3219725),(573,12961311744027297408778765592730583044),(574,3350797),(575,14351918195407746891782),(576,14462598659850004201478),(577,130568489947322884614144026),(578,14794640053176776130566),(579,3481969),(580,15089787958356128956422),(582,186922681524244),(584,314473646569853338256736239648),(585,8456732768),(588,3449113),(591,12986944727638283100185),(592,3186971),(595,3350811),(596,3416349),(598,3547421),(599,3514711),(600,3449129),(602,3547433),(604,3416365),(605,309521886043610277204814233612),(606,3547437),(608,3383611),(610,3547451),(612,3350847),(618,3547457),(619,14499618272979467206722),(621,3252549),(623,314473646569853337156889067552),(624,12953043040),(627,3449161),(628,120960574963908),(629,3285329),(630,14610298737421724516418),(631,96716463925155532466659369),(632,15053020595190753755202),(636,140200283291799),(639,3449173),(640,1535796199658586172),(642,3383639),(644,14093884498194169839678),(645,137454725931218),(646,1745060),(648,85838345315541998721253396),(649,140203706269883),(650,2555846082063747991168796903096350),(656,3514721),(657,1040457422232682660),(659,3416421),(660,127243427466073787505082404),(661,12987070831177568526368),(662,1761470),(665,96717644530288698296041497),(666,115758226189219107797663769),(668,15385147560759206051860),(670,1711436585058664493),(672,3121505),(678,38386973832963681618952221),(679,193520556695584),(681,109961162588188),(687,4612235510914549817373),(693,564532698138107373520033136656),(705,8456503360),(716,8264916016938707460137),(721,15975560442164677910536),(736,1053968221517553861),(745,9297996777242667491372),(758,14020097521897922068509),(759,37783433305411991768399901),(760,12544348967910376710164),(761,77078282319925834136854692),(763,84628386370172851560062996),(765,5152209921966121799421951637889049),(773,1139541013557977306),(786,105565733257244),(791,140203505000658),(803,38388006873160804150575164),(805,1144031965982154816),(806,186923151433795),(810,13023694083003829846048),(812,45037099016155850703781948),(814,9408970009756571443397),(843,17113677920),(844,41875225651909797420633575389319905305),(845,262470492037476332791580901380),(846,3416405),(848,2629913),(849,1884309),(850,3416445),(852,1445724208050700348),(853,2535603287145631800695834573996057),(854,2292152473992710400025981423525920),(855,1540117),(856,1080989269123203156),(857,12987070831177568092189),(860,1126004373065261205),(863,16779067605),(864,12987079838376689066016),(866,1556503),(867,138542827675707),(868,96718234970215894344867865),(869,96717644530288697490612249),(870,3383679),(871,96717644530288698295975965),(872,12986944728738130567197),(873,1556633),(874,1253439),(875,21103969179244282115884791023595266089),(877,1745084),(878,1253437),(879,37783433305411993916112928),(881,1445708813008863264),(882,14056711751131564736544),(883,114860497212360430753120276),(884,2150158270771006118235229424582662),(885,3137889),(886,8456634432),(887,1343641),(890,116556689047636),(891,15369511085),(893,1540249),(894,1740983784122442582180239336839755547642213425324222423046),(895,1144052858179518583),(896,105561505374253),(897,37783433251362199170162713),(898,1711436584052031547),(899,14020097521898190503981),(902,2089119),(903,129757876101316),(904,12953542806),(905,309514329408777539721235734548),(906,139105067114622),(907,1144039658133987369),(908,17114292374),(909,1080973871932579864),(910,105565599539261),(911,9297996750854388424749),(912,1126004372998037658),(913,900825486174191657),(914,1144037465016688736),(915,94905362591999278646181930),(916,841868748213791599531883995161),(917,129757741858885),(919,311984466277949301900057903110),(921,224496517633718386492145986908729745885438107503951876),(922,129757876101284),(923,8322416704),(924,84627500849882925092773908),(925,1144031961552691283),(926,139100905013276),(928,954873079749312553),(929,102768066577072519966793748),(930,102762421346442267177754649),(931,84628386334139105665007636),(932,1143983578947199001),(933,12987016787981905764384),(934,1261038684137005063),(937,7822284272946888998961),(938,12987070831177568067609),(939,1540253),(942,1253479),(943,1220671),(944,139652406165576),(945,2072733),(946,14295728285),(947,139647976980564),(948,15347983837391013478432),(949,4612068869479650795545),(950,1531291499445788692),(951,12544348973407935283220),(952,1212477),(953,1144031963566235676),(954,160950341060645181805954252808),(955,1144031966519025736),(957,1711436584387567645),(959,1080989263283986477),(960,1531289300422533140),(961,15385147558010427047996),(962,1711437685778513980),(963,37783433282889047305846804),(965,499733),(966,12544222866021097381913),(967,37783433354953239219109968),(970,1531277205727518740),(971,1008897032951955500),(972,1581213),(973,1135032458745356329),(974,138548465336348),(976,1080969468584656937),(977,864785694038827049),(978,1135035763589218428),(979,193520556802127),(980,125906698207260),(981,123155302318108),(982,125907033751580),(983,1008910226822627356),(984,5152044032257279179542126351687710),(985,4612172460518827106333),(988,94566456721452),(990,792310943992116007042155880473),(991,1711436583582261277),(992,742782159229612500528939687948),(993,132506655170733),(995,20771662155535323353028477366464487449),(996,2576175540642705673637249776287769),(997,37783433354953238614933524),(999,309519165702428369790238531609),(1001,309519165554800374005033672729),(1002,871547570758171727247049990169),(1003,309519165554800378403080085529),(1004,1417373),(1007,123157919563804),(1008,123151745122332),(1009,7084324412717930520625),(1010,131951395471388),(1011,89466044926932641957191688),(1012,732945130130569678362230595592),(1013,14093884496544365551703),(1016,869298644414054428),(1017,309517654212968340239942025248),(1018,128654404575399),(1019,105563652882476),(1020,14020088505352818630716),(1021,1445724208050831420),(1022,21104030026469165131906984044103401497),(1024,97018363275605570989793288),(1025,1884313),(1027,37782916742528135302717465),(1028,12550643860),(1029,4686035998007800373277),(1030,12544348973407935168532),(1032,116558769324076),(1033,38388006895667805828874269),(1034,115758226189219106992234521),(1036,13577880060690826919984),(1038,1711471772786729068),(1040,37783433305408145155653652),(1041,1720506457818644542),(1043,131956832010280),(1044,37782916796570231319535641),(1045,1343645),(1046,309519165960682791220285775897),(1047,125352782200932),(1049,129207918723269),(1051,76775645023141755411300550),(1052,1878069772278399068),(1053,125358688501846),(1054,1144046260170244137),(1055,8456503303),(1056,123706601881644),(1057,1630361),(1058,131956697792553),(1061,14093884498192760496190),(1062,1080987062314213425),(1066,2535568624824531810044838058237984),(1067,1843399),(1068,1745095),(1069,96718677547956825762406441),(1070,210015244378174),(1072,1026904285507821592),(1073,16980099259),(1074,139096744271935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c2e682df0d15 0x11440a283e902ce 0x604044883a828b 0x204c2af81c9062a) (w 0x19a41f887d90b4a 0x22603285c3030a 0x6140d583830f8d 0x59c04485da82cf)) (q (w 0x170c33083f10113 0x51400286690cc6 0x154c3b8416b80ca 0xd7c31a87c9035a) (w 0x6b4172418f830a 0x19e43e481f98356 0x191a0c7c185031e 0x171c0f7821105ea))) (q (q (w 0xf4c0c785c90b7a 0xd7c31e418f80ca 0x63e0c786870b9e 0x198c2e180890cc1) (w 0xf44032818f0cd2 0x1ff2044c14502d6 0x1ebc3b24145862a 0x5143d7416b8b52)) (q (w 0x6d40ae81cf010a 0xfac03281850eca 0x63e1b085ae810b 0x18d440580850b3d) (w 0x2241628633059a 0x202c2e2408586be 0x29429f42078b8e 0x5243b282710126)))) (q (q (q (w 0x81c2e385c50b2a 0xb140428089059a 0x6d43b240858112 0x81e0cd86da814b) (w 0x83a042c0850112 0x57c28f85e10d66 0x1ec04f87750932 0xc543fe81c90302)) (q (w 0xfac166867901ee 0x19400c81850cde 0x2242e481f90c6e 0x2160428089058a) (w 0x173c042825f0c79 0xd643184085810a 0x49441b80050cca 0xb1c42b84510856))) (q (q (w 0x33c22885cc8113 0x22604280890b86 0x7cc2e382f50dbd 0x16a20f6c18503da) (w 0x171c0e88041036a 0x1f242b486490c6a 0x6b411f41d1800a 0x72419b81d10356)) (q (w 0xfc4002842d03da 0x6ac0af877483a3 0x614116807b0bb6 0x170c00c818101ee) (w 0x7240e886310cc2 0x1e1c04986ae83a3 0x171c0f782f50e06 0x5f42d44093830a))))) (q (q (q (q (w 0x66c0d587a883db 0x24c03781ed0d56 0x141e9818707e2 0x57c400885a8127) (w 0x3dc0c2822d0bb6 0x18c433085c30032 0x171a049c1d10126 0x6141db805b0cb2)) (q (w 0x1eac02d41d183d6 0x74403786ab0cda 0xf4c1f8842b03d6 0x16a037c00507d6) (w 0x17dc32f805b80ce 0x134436684991096 0x3dc0c281fb099a 0x1bc31886610b86))) (q (q (w 0x24c0ae81cf0342 0x214032842b03d6 0x226166806f8112 0x18e2049c35502b5) (w 0x24e04985cb06c2 0x1a9431a85ed0b3d 0x8043ba84cf0032 0x1d520adc185038a)) (q (w 0xc54112807b08d6 0x6042de85c70b96 0xfb40f58185076e 0x57c0ad41d18856) (w 0x8b403d85df03df 0x6020f9c5c70302 0x18cc2a580190b46 0x6b440585ed0b8a)))) (q (q (q (w 0x56e362815a83f3 0x6b40e881f903e5 0x56a0e8c1c50392 0x1654103823f02be) (w 0x724162833703a2 0x37c2e3415b814a 0x7460f58185076e 0x6411685990fd1)) (q (w 0xebc06541f98c6a 0xca4338863306c6 0xbf4104884b083a 0x1b342188509035a) (w 0x32e1f8842b07da 0x1d3406581f90b8d 0x1a9424c84b10a42 0x133426784d109a6))) (q (q (w 0x32e0d681d103f6 0x169c10381850289 0x32c0f681458b2a 0xb1421583ed038a) (w 0x1d52065c0a502b6 0xfc418a87eb0dd6 0x7be03d81ee82b7 0x171411681810bba)) (q (w 0x2fc0d681f302b6 0x6040f7859682b7 0x2942ca8207045a 0x56e16281c902b6) (w 0x1a9421882570e49 0x7ec26684cf0d9a 0x10ac07581ad03a2 0x1dcc0a241d187e2)))))) (q (q (q (q (q (w 0x7440f680a50856 0xcbc1a683a302b6 0x32e16282290196 0x19ea0a2c4110b81) (w 0x18ca0adc63506b2 0x1ff418a867106b2 0x73c21583ed02b6 0x5aa0adc1850342)) (q (w 0x73c21587250dae 0x48c08f80e882d7 0x1c9c2ee87e90236 0xf5418c87d90032) (w 0x10d407d874d0c66 0x12c4211885d0862 0x134426086cd0932 0x5ac07b8533099a))) (q (q (w 0xe8c0e88185039e 0xfc40ad832f069a 0x3a60d081cf0452 0x1ec15c83df00a9) (w 0xcfc1e781550302 0x55c2e68285010e 0x7f41e183270566 0x12bc290817b053e)) (q (w 0x52403c82e709aa 0x12442ab85510aaa 0xfac18a84230b2a 0x171c2e280df01ee) (w 0xfc40f580e90b7a 0x32c0ae81a1039e 0x1bc0428065058a 0x104414e40558112)))) (q (q (q (w 0x1416386fe80df 0xb3433440898856 0x18f2044c0550112 0x72435640cb86b2) (w 0xf9a06fc6910332 0x3a610d82af0876 0x3a4387806f0635 0x1a34197867f01be)) (q (w 0x18f40c280f70196 0x19fc33a83150452 0x10ac37f80050cd2 0x1354363853280df) (w 0x57405481cf0aae 0x22433f808500de 0x1be032818500aa 0x4e2054c2c50cd1))) (q (q (w 0x179c2d881a905ee 0x15bc32b822d02fa 0x19fc31e80a901ee 0x16c2fb40a98b9e) (w 0x1b1c0fd84d10932 0x19fc07b842b03d6 0x5740e7863d030a 0x1942e7806f0152)) (q (w 0x15602a8089010a 0x1be17782990f0d 0x13c2042c075072d 0x152044c38506f2) (w 0x113416c40a990ca 0x6dc36d40cb8116 0x3dc35640cb8196 0x1435840df862a))))) (q (q (q (q (w 0x199a074c451024a 0x18c207dc125000a 0x4e62158777000a 0x197c330818501bd) (w 0x49407d80050b86 0x1c94002866081bf 0x22c07482d882af 0x19cc2a685ae81d3)) (q (w 0x7fa0adc169109a 0x6140e2815b1002 0x70c3b2415b8032 0x3a40adc15b02d7) (w 0x3dc01e4199889a 0x17342e383150846 0x112c22681990b8a 0x18d440a8422807b))) (q (q (w 0x167a0ccc169089a 0x113431a854d02d6 0xf42de8633030a 0x14d4211403d81d2) (w 0x32c01e815c81d3 0xf6054805500ca 0x112c22686db01bd 0x32c36d81388197)) (q (w 0x1b3441140cb836e 0xf0c197834d0a36 0x16f411485cd104e 0x7462e285c7062a) (w 0x56c06fc0df0271 0x5ac2d74139889a 0x56e339867d0a9a 0x56c09c81990c65)))) (q (q (q (w 0x112c226818501be 0x171c07b81d081bf 0x57422580df089a 0x154032803d0196) (w 0x33c31d403d8152 0x112c02a40a98c62 0x33c0b840cb908a 0x4e616285c281bf)) (q (w 0x15401e815b81be 0x65c34540cb8196 0x4bc067800507d2 0x2c43b185ae82d7) (w 0x5740978185019e 0x15406580a902d6 0xb1402a844b00ca 0xf402a815b007a))) (q (q (w 0x1560e780e8807b 0x165a054c2d30079 0x171a058c1b50366 0x27409a85c300a6) (w 0x8bc032808b030a 0x276054819b007a 0x10ac00287c90e49 0x19a437f80048197)) (q (w 0xb3c04e40cf8856 0x202c2d2409d807a 0x198402a815d036a 0x66c03280cb0cbe) (w 0x27401e82c90152 0x274167803c813b 0xf416480ce813b 0x27601e809d059e))))))) (q (q (q (q (q (q (w 0x55a06fc0df0b85 0x1a43c040e98856 0x169c173869d000a 0x15400984cf0cbe) (w 0x21940ae80fd0a66 0x66c0f581b70386 0x614045809d0826 0x37c05480e900ca)) (q (w 0xb2401e82cf013a 0x2442e14055807a 0x2760f58185076e 0xfac0d687570b4d) (w 0x1a62065c0050196 0x32c32f80730ebe 0x5e416980e9013a 0xfc402a803d00ca))) (q (q (w 0xb2401e82cf019e 0xbec1fd409d807a 0x134c03e86cd0a42 0x3e418a85a5099a) (w 0x159430f80730d96 0x3ec00281690cbe 0x19c026844b024a 0x37c0c2886502f2)) (q (w 0x2a402a80e901ee 0xf41648065013a 0x1c7a002c03d059e 0xafa01ec5d30356) (w 0x47c393404d8806 0xfc432b405582e6 0xfd40634065883e 0x165405c85d080fb)))) (q (q (q (w 0xfcc1328464813b 0x106420e87830c9a 0x2a6352807d0d3a 0x1ba2058c0b102f1) (w 0x14aa063c06f04c6 0x2c2065c5390a3a 0x1212067c1c90536 0x125c3a680a1009e)) (q (w 0x1a40ed84c70152 0xf6421f40a98602 0x9ac01640a7814e 0x284062804f0006) (w 0x1db4281846f095a 0xc04034812d083a 0xb206fc0a7001e 0xab4027800304ce))) (q (q (w 0x12b427f80a1018a 0x37c2a5854508de 0x29c007830100d2 0x1a943b6812c8007) (w 0x3e10084cf0d3a 0xe18080690006 0x1c84016c8410bbd 0x30409680ab07de)) (q (w 0x13e18084a90d4a 0x13a001c003019d 0x13e03480050a72 0x133c00181430401) (w 0xe0e480cf009e 0x13e27f81e10221 0x1c8405580c10956 0xc04034812d07de))))) (q (q (q (q (w 0x2ac02785448157 0xc0400181850b6a 0xe0e480cf00d2 0x1072027c40d0ba1) (w 0x72404e40cf870a 0x57c04ec00501b6 0xc40ed40df8006 0x17c0c040318066)) (q (w 0x11442d440e9832a 0xe143f940f98b5e 0x6d402040fb85fe 0x85a07cc1c901f2) (w 0xe0c27684db046e 0x2154194864d0f06 0x2740eb80f905ea 0x148426884990d3a))) (q (q (w 0x1a9429e807d09a6 0x37c07d8201099e 0x111c2d4409d8006 0xaa07cc1b50b66) (w 0x13c423e84c90062 0x4cc00481870b76 0x3e40c98117026e 0x80426784b90392)) (q (w 0x188c223862a8063 0x2401881050d36 0x64c08b81370266 0x724002883f01f2) (w 0xfbc10084cf0972 0x2741bf8855082e 0x1a9403e853d01f6 0xc06f8201099e)))) (q (q (q (w 0x29c06a80a88063 0xc40c380050286 0xc41808069001e 0xf2411b8290801f) (w 0x3a2018c0330296 0x1fd2019c04f01b6 0x1a5c2e8404f86de 0xc427584a4813b)) (q (w 0x1a440382ad0102 0x151c243854509fe 0x1cbc0688301083a 0x31406880250052) (w 0x10742a584ad0182 0x61c41f809d06fe 0xcc0f8830100d2 0x724001800f030a))) (q (q (w 0x9741244031800a 0xa6427f8369044e 0x151c1ec820b07ba 0x1a420e88070a8a) (w 0x129c044409d8602 0x1dbc3ca848d0102 0x151425684ff0a22 0x1f428a40a98a96)) (q (w 0x2741c283790152 0x6a04ec069000a 0x11d40628235004e 0xf4404484ad0576) (w 0x208418888070a06 0x32c04e829703c2 0x125c04c80510a0e 0x1a429c851d0652)))))) (q (q (q (q (q (w 0x52c0a385bb0602 0x26400680510e5e 0x364194818100f6 0x14e406584970a3a) (w 0xcc03483010062 0x14001800f030a 0xaa001c1870392 0x2609b81330012)) (q (w 0x16ca006c1b50171 0xa9a007c40d02fa 0x3a200dc2ff04ce 0x712015c1c9001e) (w 0xac0da85b3088e 0xe00180eb000a 0x1ba2015c2ff019d 0x3a2018c6210ace))) (q (q (w 0x3c0e480030336 0xe0028003035a 0x3e00284470cb5 0xce002800d0cb5) (w 0x16840d680690195 0x3c32480f70066 0xe0e4800304f2 0x48c08f845d018d)) (q (w 0x6c004400f87ee 0x25c23c800f026e 0x13fc2a584bd01e6 0xfdc0d084170a8a) (w 0x3e0c287bc8013 0x2620b80090dc9 0x11142e6401b86fe 0x3d414484768067)))) (q (q (q (w 0x40c25e85210276 0x10640bd854b0a92 0x5941bf806700d6 0x157441080f705ea) (w 0x17142e385bf0292 0x2082028c0bf0066 0x17142e3859500d2 0xfdc0d0852d00a2)) (q (w 0x3a028c15d088e 0x19f42f282f50d52 0x18d2044c3f70342 0x1f4c04bc2c906c2) (w 0x29c2d7409d8112 0x49c3d780408153 0x4ac3ec80a90fa6 0x1ec1fb8445013a))) (q (q (w 0x2204ec1850302 0x177c336837f052e 0x5a432486230ad2 0xfdc0d080890fa6) (w 0x1f4c2d44009830a 0x111400487d90152 0x1440c2809d014e 0x724223818100f6)) (q (w 0xc0ae81cd0396 0x114400d86928013 0x17a42e8818502be 0xa5c3b585b30fb2) (w 0xfdc0d082c70cee 0x18ac32d857102ba 0x16c3ca401b800a 0xa342448519044e))))) (q (q (q (q (w 0x7ac15a82c90c7e 0x1a0417a865b0ae2 0x17a400785d080a3 0xa5c3b585b30fb2) (w 0x13fc29080510cee 0x152c2a2854909aa 0x3dc17a84190dbe 0xfdc0d0801b0d02)) (q (w 0x734004800502ba 0xe001815d0396 0x1daa004c1bf0215 0x6e2ca85c5052e) (w 0x1802018c6450061 0x302028c401081a 0x724296405b85ee 0x3f418580128113))) (q (q (w 0xc0448674813b 0x29e14c82a88113 0x1bf2044c4430111 0xab4141816f05f6) (w 0x1a74268851f018a 0xbdc24b84990952 0x2a62d880690136 0x179c04d86a10505)) (q (w 0x7240be87210b62 0x47c3e040b98006 0x1d1c144845d0092 0x12e424c85210902) (w 0x133c26884d3002e 0x1f8c2e782830eea 0x7ac05f87d90bce 0x3dc31486570ade)))) (q (q (q (w 0x2e430081cd0396 0x17c22286910926 0x724002818100f6 0x18040e580a90006) (w 0x1a4424980f70172 0x1432b856f088a 0x7240c0805f00f6 0x14249405f8006)) (q (w 0x120a05cc0030153 0x47c34d82e90622 0x40c09881230312 0x1d1c033806b02f6) (w 0x1dd425c84990092 0x59426784d109aa 0x2fc3ec85e70506 0x18a432b856f052e))) (q (q (w 0x7240c0807b0006 0x12607b81cd0396 0xab4141816f0df9 0x12a434e84d1018a) (w 0x26c17b84970932 0x3dc02485b100d2 0x96422286910172 0x102402887a50396)) (q (w 0x1ec02f83ef0816 0x15bc04481c90302 0x12622180030cae 0x72436380e90c01) (w 0x17e00180490336 0xc02f86c700a1 0x173a024c4430092 0x1240c280518886)))))))) (q (q (q (q (q (q (q (w 0x218c30140498006 0x1d8c34a405f833e 0x16cc00280490006 0x26a044c049000a) (w 0x604268807b0932 0x2ec0e085e90506 0x724249844b0482 0x1400180490d2a)) (q (w 0x1402487490112 0x72402f80888137 0x1400180490d2a 0x3dc3b440038136) (w 0x111c03385c70a72 0x171a024c00302f2 0x5741fb86ab088e 0x1260018049036a))) (q (q (w 0x165202fc1e302fd 0x78c00640498092 0xdfc3fd84ee801b 0xfdc35587e10cfa) (w 0x111c222800d02ba 0xdfc05840898006 0x14e43f980670137 0xfdc267816902ba)) (q (w 0xbd435581fb0b5e 0x111c2d481c5088a 0x12600180490112 0xd5c34640898b9e) (w 0x83405b87328163 0x1cca05bc2ab0f2a 0x4418884dd06ea 0x1202008c2bb086e)))) (q (q (q (w 0x46c22e869b015e 0x62c0c68123023e 0x23c00883d507a2 0x18a432b856f016e) (w 0x1e6c08182970692 0xb2433a879d02f6 0x111434882890162 0x1fa400c80170c7a)) (q (w 0x1264258852103ae 0x130428284b90d3a 0x133426784d109a6 0x111c33f80f703ee) (w 0x18042f3808902be 0x1242d8800d0fb2 0xada008c4430006 0x173407b815d07ee))) (q (q (w 0x16542e38149001a 0x110c22384450b9e 0x460018011030a 0x173200bc1f503f5) (w 0x2ac2da404986be 0x13fc0ae837f0a8a 0x3ac154876b100e 0x226180818500d2)) (q (w 0x7ec00b816d099d 0x23e2e780178602 0x7ea055c0690be1 0x5a407240af8dc6) (w 0xdec3f940b180f6 0x23c0588718816f 0x22c2218241013a 0x2fc00282a503d6))))) (q (q (q (q (w 0x1a42238445002e 0x5e001801101d6 0x16f4145871300a1 0x171c22285cd0592) (w 0x6140088069088e 0x78c0ae408f802e 0x173414b801b0112 0x2fc04785c5088a)) (q (w 0x14400b81850022 0x18fa008c017030a 0x35c3d840178e2e 0x643f4809f050e) (w 0x2bc19483f307ea 0x18fc24c84b10a42 0x134426982f50d56 0x112c0fd86950592))) (q (q (w 0x114434080f70006 0x442e880050022 0x2024301401b800a 0x1e341fb80670b66) (w 0x133c355869d0a72 0xc22581fb0d2a 0xa5c228868101ee 0x6c00880050cee)) (q (w 0xd84169863e8037 0x1400d86930ba2 0x1a404d40898022 0x14e43f9860300ce) (w 0x7ec26782f50fa6 0xc044868101ee 0x6c34985d102d2 0x16ca047c011000a)))) (q (q (q (w 0x19dc14b87630f1a 0x1a7404786950592 0x3dc00181fb099e 0x1a4c2e883610c7e) (w 0x1404486810036 0x1400887490022 0x10340f180e88023 0x440cd86c702ba)) (q (w 0x3340f3401b8886 0x23e09e80108113 0x16cc0d6844d0d29 0x1400d8011011e) (w 0x1a7416487428137 0x5a431f81ff099e 0x112c34985d106c2 0x1a5403480eb0006))) (q (q (w 0x1a0417b8011035a 0x1404785b30136 0x1400d87490036 0x461f085f28007) (w 0xcc200dc37b1059 0x111c18f408f871a 0x243b2409b8882 0x72004c07902f6)) (q (w 0xc1c18180090c5e 0x6942f5409d853e 0xf601e86190baa 0xacc317865d07cd) (w 0x133c2938338813f 0xe0c0b3800f07ae 0xa7c04f40af820e 0x5ec04e8009067a)))))) (q (q (q (q (q (w 0x1e404e827f00f2 0x1422785d48013 0x19ac0018592813b 0x20dc1f6409f800a) (w 0xa9422182290146 0x104c39b83bb0596 0xaf2058c2d705aa 0x1a9437340b9862a)) (q (w 0x46408040bb8d3a 0x60c0448231021a 0x1f0c1a285d50206 0x185c3098099065e) (w 0x181c14582110472 0x182416182c90456 0xf741ef82950652 0x181a044c60f041a))) (q (q (w 0x1ec04c82390592 0xca424b80690112 0x1474359830f0602 0x13da044c60f01da) (w 0x2ac044409989b6 0x16c06985450f1a 0x1474194804b0d66 0x12b4062800b0176)) (q (w 0x3b43b684190a96 0x2260348301055a 0xfcc27884a70169 0x1f420c80d304c2) (w 0x151402d80c50f7e 0x22428184ff095a 0x2ec28e83290d66 0xc0403486090c0a)))) (q (q (q (w 0x6bc20e408981da 0x1e142c140c186fe 0x181a063c3010112 0x24430782c906be) (w 0xdec30b84510c22 0x1c6430d83f1082a 0x42430985b900b2 0x6bc0bc81770baa)) (q (w 0x17ac18080c70336 0xd7c2dc40918f7e 0x32e3098607018f 0x10f436940cd85ae) (w 0xd5430a832f069a 0x8a430380cd0dda 0x183c029861b05ae 0xb5416586110dba))) (q (q (w 0x33c0588618819f 0xb4430640b1819a 0x14c37640b18162 0xe9429540cd8732) (w 0xa0430880470512 0x158430280e3065a 0xa9c184872a819f 0x33c06482e70656)) (q (w 0x4cc011811b0246 0x12f427f85210976 0x152c2a2854907ee 0x166c0da881d0bd6) (w 0x184151837f100e 0x104c08485d50f46 0x5ec08180b10af6 0x334031829507ca))))) (q (q (q (q (w 0x8e0bc819b0c1a 0x8c031c35d0c25 0x5e40cd860d019a 0x5ea011c29f0b72) (w 0x3260848395068e 0xcec0c882e107cd 0x1852067c38704e6 0xacc067870f06b2)) (q (w 0x3462078144819f 0x39c37481d506c9 0x14f417c8233064e 0x2e41ef841901fe) (w 0x1a9425785210572 0x1554023807b098a 0x1140c085570aa2 0xed40aa82db0fd6))) (q (q (w 0xccc1a685c10746 0x2fc04383590c2a 0xf9c06885eb038e 0x16e40cd80cf067a) (w 0x5ec0bc8023062a 0x181c2ea860f0c96 0x32442c82c500ea 0x15843048605059e)) (q (w 0x11141cc80b10af6 0x1cdc37683f10896 0x111414740238c2e 0xf439b80cd0c1e) (w 0x21e30b844b038e 0x183416780230195 0x2243124087810e 0x2e639b83990c1a)))) (q (q (q (w 0x185c225803d0db6 0x6d42cd403d810e 0x183405c8089010f 0x15ec01e83990e6e) (w 0xb1430740b98162 0x152429086c10193 0x3b401186130e0e 0x2e4052859b05fa)) (q (w 0x175437683990e6e 0x1c04058857b007a 0x242011c7370baa 0x1d141cf84ff0a8a) (w 0x183c32584de807b 0x72401e86070592 0xbf407680590302 0x166c30685b90c26))) (q (q (w 0x1f640bc86db045a 0x66c058857b07e2 0x8a01ec4450e3a 0xc5406440918fb2) (w 0x3b417e83f10dbe 0x2442cd80890c1a 0xe643768023007a 0x185c058857b0e6e)) (q (w 0x166c0d380888047 0x24628f86c0807b 0x1524034846d0559 0x11ea052c301082a) (w 0xff40c68727015a 0x2e617e80c0815b 0x14f4015807d09d9 0x1dec11685fc80fb))))))) (q (q (q (q (q (q (w 0xdfc35286830bc6 0x8043f984cf06f6 0x1632064c2fd01e2 0x32e30a80031006) (w 0x242d681690191 0x3260c280050d1e 0x163406484450d15 0x66c002868f1006)) (q (w 0x1a2a064c5cb0d1a 0x18e2067c61508a6 0x33c1bf882d059e 0x33c168858c819f) (w 0x6ec0dc85ad0bc6 0x1a340cd80c90c2a 0x1a3c00286148193 0x14221868e819f))) (q (q (w 0x32606481bd0c2a 0xb5c16487290b19 0x2e42a284ff0126 0x178c19084530d16) (w 0x6f40dc85ad0d1a 0x32433280cb0376 0x115422380ce8127 0x24e15080930cf6)) (q (w 0x102048c4ff0121 0x1ba064c1dd0362 0xbd4382406f87ea 0x33e32a874a8197) (w 0x24a053c2ef014d 0xd2419a40d1865e 0x3561a6809281a7 0x24a06bc34f0125)))) (q (q (q (w 0x1cd404940d9821e 0x37e111809281b7 0x24a071c70f0125 0x1f0c04940e582a6) (w 0x3a6291809281cf 0x24a079c2530125 0x20dc04940f983ca 0x3ee1a486a28127)) (q (w 0x3fe1ed83df0835 0xd12080c45301c9 0x68c056410581a2 0x11607c8044815b) (w 0xf9a02ac0550159 0x42c0bb40ad81a2 0x113c33f40f9837a 0x4461af8634821f))) (q (q (w 0x2a43084117859e 0xd642e340a9821e 0x1842087c2cf0c6a 0xdb43408101000a) (w 0x34406a86bf0872 0xb141678229021e 0x19e408b85c6821f 0x14340410f821e)) (q (w 0xc0401f80aa822f 0x19b41648110807f 0x19842e380a9007e 0x6ec3ef4111821e) (w 0xe641bd81110b52 0x198400186110152 0xfc42704111821e 0xc30880a90222))))) (q (q (q (q (w 0x19b2088c10f0cc2 0x1e5c1bf803f012e 0x160c1f883990b8e 0x1f7c05481110006) (w 0x25e0bb810f0cc2 0x1dac14b852d0cd9 0x6ec101815d0b52 0xc30880970362)) (q (w 0x25e054810f0cc2 0x80c21e87250145 0xb2c06a80830302 0x25c2c480d11086) (w 0xe6434b81168147 0x16243ae80a28153 0xd6c33c40a3812e 0xb5c31a80a90146))) (q (q (w 0x162437d80970b12 0xb5c0494097812e 0x210c04940a39086 0x43e1b880da8153) (w 0x38a088c1b902f1 0x39606a80e506d6 0x190208bc7530ccd 0x1430441198006)) (q (w 0x111c22a81258cb6 0xbd414b83be824f 0xb543208645012e 0x9dc13a82d10596) (w 0x1b34032412d84f2 0x1e9c224851b0cb6 0x104c00182f50c12 0x1822032c127012e)))) (q (q (q (w 0x4be07b865b0892 0x38a098c2d3012d 0x8ec329820d0796 0x6413b827506c2) (w 0x10bc097854e826b 0x139427386cd0a3e 0x49c04b827904f6 0x4be2238096824f)) (q (w 0x25a09bc44d012d 0xb1c04b413d859a 0x51622a80968287 0x25a0a4c2d5012d) (w 0xc84185409788a2 0x54e190831e8297 0x115a07ec32101f9 0x6ac00741558642))) (q (q (w 0x2be0d580ae801f 0x152080c4490201 0xb3c08c40558346 0x113c30482d70b02) (w 0x55e1b085be8233 0x16fc22583610ca5 0x18b208cc1190c5a 0x4bc092415782ae)) (q (w 0x40c0bd4125828a 0xfac222865a82b7 0x5ac162803082d7 0x90c01c8037006a) (w 0x55a018c247048a 0xc60188653059e 0x15ac068813501a9 0x49c2df835906be)))))) (q (q (q (q (q (w 0xb1411482d10b02 0xe401b80350062 0x195c12382450486 0xc6167862d0232) (w 0x195c032812d0b01 0xd601886410232 0xf4c20c878b0edd 0x1a74352803507a2)) (q (w 0x49417a87a70a3a 0x46432b80310c82 0x15dc00185d48063 0x1014201860a806b) (w 0x13418284e8806f 0x10141f184030b82 0x4c10280408073 0xd0400e86fb04de))) (q (q (w 0x100c20383e10826 0x6f401b8039080a 0xe60188462806f 0x11fa020c03109d9) (w 0xc4278404d8062 0x46601884d680cb 0x1ba2092c03108b5 0xc40ec41278062)) (q (w 0x4d6018869a825b 0x15203ec03100f9 0x86400e40318062 0x8a00ec4050806) (w 0x1401b80558e46 0x16e200ec01d0e2a 0x1c54002801d089e 0xde22f8038803b)))) (q (q (q (w 0x38a0abc4db0081 0x1e0c20e820d06e2 0x1d8433b40e38d4a 0x164a0b5c0ab105a) (w 0x151427f816b0146 0x1e642d980b9035e 0x1a4c2c1869506fe 0x19ac30d8453089e)) (q (w 0x16cc26786ce8147 0x7a417a839b01c6 0x72400f81510d2a 0x60c0cd80970896) (w 0x1bec05480830302 0x27c0af82d700e2 0x174433580a303d6 0x1cea00fc2d10eba))) (q (q (w 0x151427f82a70596 0xbdc34a8383083a 0x28e10880970896 0x28c071c35b0d25) (w 0x1dc0bd40a38352 0x14a20a8c0a30b66 0x8440a882f50206 0xb4433541518706)) (q (w 0x105c2a2815102d7 0x112c34a838307ee 0x18fa0a8c19d012e 0x5aa071c68901c6) (w 0x180c1cd85b30146 0x18fc34480e302a2 0x3a408485e9003e 0x8a200fc2d10eba))))) (q (q (q (q (w 0x1eca051c1310286 0x42406d40e38516 0x54637d809e81d3 0x46e091811b024d) (w 0x21a093c7f10bd5 0xe2043c1270362 0x2ea01cc16302b2 0x11c01840bb8602)) (q (w 0x144c2048128808f 0xb5c00f41278882 0x5e2e882d7002e 0x175200fc4f90e31) (w 0x111422985e9000a 0xa5c18a80de8253 0x179c04e87b881bf 0x566078874a813b))) (q (q (w 0x175a0b1c2d70aed 0x17942da816306c2 0x1401641638252 0x272016c1450baa) (w 0xd842da409d8826 0x1f543d685e082d7 0x179c016816306b6 0x37409485e5013a)) (q (w 0x10642ee85490a42 0xfc401682f500a6 0x2742f384490bd2 0xb3c0b585d681bb) (w 0x176c0b5c1290bca 0xbf42cb40dd81ba 0xb3c2eb416d8012 0xd42ed80f70e96)))) (q (q (q (w 0x1b2426985210116 0x175401681630b6a 0x5b409485e501ba 0x37401a81550bb6) (w 0x179c01681630116 0x572016c129013a 0x69c02c80dd8e22 0x5e404e85e70b2e)) (q (w 0x176c01a802d0336 0x1e640b1808b02d6 0x22c0b585db006a 0x74056402d82c6) (w 0xfcc1fa8040806b 0x27617e849e8083 0x1052094c0d101a9 0xdac06a416385ea))) (q (q (w 0x39606880e482d7 0x40406a836d0a15 0x20e20b6c2af01a2 0x52c0a2416f85ea) (w 0x33a0a5c3730f32 0x20bc0c280cf82d2 0x15ea0b8c5c90c6e 0xf342a441738162)) (q (w 0x164c20c84450b1e 0x15fc00283f701e2 0x5f60b985910ae6 0x1b242e7801b0b29) (w 0x3dc3a5852509aa 0xce01985d082ff 0x5fe002817f06be 0x18fc3e784450c75))))))))) (q (q (q (q (q (q (q (q (w 0x140bf85bd0c7a 0x5c600280f702e2 0x1864309801b0c0d 0x5f40b8859b0046) (w 0x6fc0ae82cf05a2 0xb9c36d819b0366 0x5c628681090296 0x33e0c280f7019d)) (q (w 0x5f62c380030cbd 0x5fe1178381059e 0xb20c1c0030b15 0x63c2cf417182e2) (w 0x62e3a086668313 0x17ba074c0e90059 0x6361f880ed062a 0x63e34480050c25))) (q (q (w 0x64634980050045 0xd7442282c9029d 0x704016414f866e 0x426084802c8327) (w 0x113c2c980050af5 0x51430b41958886 0x199c0a4858f0006 0xd7c16b863a832f)) (q (w 0x10f40c041998d0a 0x1d7404182290252 0x163c0cc82d70596 0x199c2e686170006) (w 0x1f940bc41998892 0x19cc066819b034e 0x574024863b0592 0x12600286850192)))) (q (q (q (w 0x16bc0e4804703bd 0x189c2b680730a5a 0x84c1ef86f7005a 0xfc4033880d0f0e) (w 0x151427f853f0982 0xb2431d82f50f0a 0xb40d280530ce6 0x80c29640478dee)) (q (w 0x14c339804702f2 0x1bdc0ae802d034a 0x1a4c0c880490192 0x199c34881970332) (w 0x1260dc802c808f 0xb2064c1bf0059 0x50401640cd827e 0x5060d9802c827f))) (q (q (w 0x42a0cbc12b038d 0x4ac3d1410b8256 0x67637b802c8333 0xb20cfc12b0fe9) (w 0x4ac02741a1845a 0x216042802c809f 0xb2047c08f0059 0x4ac07c40e781ce)) (q (w 0x45e095811681f3 0xb2088c1110059 0x1439b402d8296 0x52e08586ee8257) (w 0x63a095c12b0481 0x27c30641a386ba 0x5141ae81908363 0x6ce0a285b9012e))))) (q (q (q (q (w 0x1400b813d013d 0x5ec084818f0366 0x1d40d841b3828a 0x50c30741b9828a) (w 0x1efc2a284ff0156 0x18643fb859b0372 0x51409b80b102e6 0x5c04f41378366)) (q (w 0x1d9c09b8005054a 0x4de0d98137000a 0x174433580850345 0x64409b815d000a) (w 0x542042c097028a 0x5740a08085054a 0x6840d14085826e 0x5742dc80970322))) (q (q (w 0x2160a28085026e 0x21209bc1830c25 0x4414e4085825e 0x344082808f0b82) (w 0x23e0b480b68023 0x352008c1090021 0xb1411483e70872 0x15c02240b7859e)) (q (w 0x87c126826d02a6 0x2dc1f081710566 0xb4407e80210e1a 0x5d4066813f058a) (w 0x143436d829f0326 0x21400482cf0022 0x20cc069401183d6 0xacc167817b0212)))) (q (q (q (w 0x110c0b8807507ca 0xa72010c011010a 0x170418940458816 0x15c07d82b280af) (w 0x111400883e70812 0x114221808502e2 0x5e2008c29f0042 0x63a010c0750326)) (q (w 0x33c0c880e706be 0xb4416785930c7e 0xbf40cd85d103d6 0x21436d80c90b66) (w 0x1400880210d2a 0x5ec084818f06a6 0x142e881eb00ea 0x4240bd40118022))) (q (q (w 0x181c00d86130043 0x5cc2cd8075059e 0x12406486190046 0x4436d819b0326) (w 0x2242cd4011810a 0x66c0c980c90c32 0x5cc30681790037 0xca022c011010a)) (q (w 0xb5c00285bd06b6 0x1140018575008a 0x11141ae80468067 0xc008809f032a) (w 0xb5c22288448093 0x1240028017066e 0x18c2019c0450066 0x441af804985ae)))))) (q (q (q (q (q (w 0x5740a0817880af 0x21402b85850f9e 0x11141868443008e 0x170c00280110cd6) (w 0xce02280110066 0x8402bc1370cc5 0x11a03ac0330022 0xb5c22286370e96)) (q (w 0x32c07885490a42 0x504064815d0b56 0x198c04282f5031e 0x8434387710022) (w 0x64c03a80450066 0x8608880750df6 0xce0118453008d 0x116303844f0c79))) (q (q (w 0x27a01ec0030079 0x6542c78033088a 0x5e002801680eb 0x1ae2038c0710041) (w 0x574064c40d03c6 0x18643fb801b007a 0x4404281730c1a 0x3ec087403d8042)) (q (w 0x198c3528109083a 0x6b4021808f099e 0x20440c285a505fa 0xc07b86690b86) (w 0x10e0108011010a 0x161c29081590685 0xfdc06588210a92 0xec064408f85ea)))) (q (q (q (w 0xbcc2b9808f02ba 0x10c2c2859100e6 0x110c2228047007a 0x19c00880850892) (w 0x15d201dc0710042 0x5cc0ce858b06ba 0x4401d809f00ea 0x53c2e2403d80e2)) (q (w 0x1742021c2f503c2 0x15141ae841507e2 0xdec164804309fe 0x634337404385ea) (w 0x1c440ae81a70592 0x10c344809500b2 0x372021c45300ce 0x25431b80590fae))) (q (q (w 0xd6c1ae85bc80eb 0x4a021c04300ea 0x10c02c871104fa 0x27c0108085033a) (w 0xb401e80710076 0x113c0088453008e 0x10e1ae8662805b 0x11c016819d0299)) (q (w 0xb60088453089e 0x183c03ac09103c1 0x63c05e86070592 0x166c08482f701da) (w 0x8c3fb801b02ee 0xf4016861b0362 0x214038803b013e 0x4601080670022))))) (q (q (q (q (w 0x6e2bf80030c61 0xbd414b8501054d 0x19a2010c5910b0a 0x8a01dc5910006) (w 0x11141dd8453002e 0x12c43f38738807b 0x1dd4268807b0932 0x61400c800f02be)) (q (w 0x6ac07b80050ba2 0x1a5404f82cf0c7e 0x142c980970896 0x660088445007a) (w 0x8a01ec10b02f5 0x661dd801908a6 0x632038c0f90021 0xd6c2de407b835e))) (q (q (w 0x121c40c8128810b 0xdfc20e854706aa 0x36a047c1ab02ca 0x246068810102d6) (w 0x16ba04ac16d01c9 0x25e2ca801906ba 0x2f62d980050b35 0x642d783570b29)) (q (w 0x4f405180928193 0x28e00c812f0262 0x25600c88590129 0x37c2d382c90311) (w 0x2542d281630a7e 0x104c2d9815507e2 0x16bc008837f0b2a 0x32405180d10032)))) (q (q (q (w 0x622065c0970b56 0x1654001857305ae 0x32c224859b0032 0x169414f80b6819b) (w 0x32406880cb019a 0x2f204bc0970b56 0x25c2d8844f0886 0x1d8205bc799012f)) (q (w 0x2ac33b8145105a 0x6bc00c869306fe 0xd8431f40bd8022 0x6434982d70193) (w 0xb3c33540cb8ba2 0x6bc41640bd817a 0x13fc05e40cd86fe 0x2e441685450c7e))) (q (q (w 0x113c34a837f035e 0x2dc00c86930022 0x1a4c16780c8817b 0x1744045809f0032) (w 0x20f205ec0bd0c36 0x27c16785d10032 0x27e04580bd0b06 0x164a00bc0170161)) (q (w 0x1fe204fc09f0196 0x2a402140bd86fa 0xb5c318866706aa 0xb442e182d10032) (w 0x3261aa863c8087 0xe02065c39b012d 0xfc406440cf86aa 0xe2402340d3813e))))))) (q (q (q (q (q (q (w 0x3761c4801681b7 0xfc417a837f0f1d 0x19bc343828b062a 0x5bc2a840e58c6e) (w 0x32406787eb06fe 0x39405483a701a6 0x5c00880db01ba 0x27c16b82cb0292)) (q (w 0x5e02182a50032 0x6940d780cb02b9 0x173a054c01100a6 0xb5c065c63d06c2) (w 0xd6c1c040a98152 0x22c0b981450152 0x5c021809f000a 0x22c1c48172802f))) (q (q (w 0x5e04f8017000a 0x185c02182a501b5 0x27c0028019002e 0x10e38c809e802f) (w 0x27a045c2f50839 0x16e400280a98886 0x210c04740cf837a 0xbd400880030aea)) (q (w 0x17341ad85c90516 0x112400b408f8032 0x6ec04b88290aea 0xdfc145808f0b72) (w 0x33c2e780110b9a 0x1fa069c19b0032 0x25c16b85750156 0x10742a284ff0376)))) (q (q (q (w 0x442e6837f05ea 0x66c00c80cf0b9e 0x15d203fc0d30b7a 0x1fc2dc800305ae) (w 0x15d203fc0d30b7a 0x16e2067c0030292 0x1fe03f80cf028a 0x512069c449013d)) (q (w 0x10ac00b8575105a 0x6ec04b819b01a6 0x17340de85cf06fe 0x16f206dc0110032) (w 0x1fc2e180db059e 0x37603f813881b7 0x49c12a80e10135 0x17c00f819f009e))) (q (q (w 0x65c206871903c6 0x4403f85c30012 0x36c2dc8005013e 0x27c02880dd0826) (w 0x2606d85b9000a 0x113c04f80050b71 0xdfc2e7801f8886 0x1b6a027c0190b9a)) (q (w 0x1f542de40518012 0x171429081450592 0xfc420e803f0a92 0x25c2e78301035e) (w 0x642e68799089e 0x1442e18011009e 0x34c21580170aea 0x13e3ab8096807f))))) (q (q (q (q (w 0x173c04782d70b79 0xc0678575003e 0x1442e1803f0b72 0xfe03c8096803f) (w 0x185a028c0190b99 0x181a02fc15f0332 0x5f430740798f42 0x6e00d860680ff)) (q (w 0x27a01dc03b0c31 0x19c406408f800a 0x26e1a2817b041a 0x2112067c35903a5) (w 0xa408d40db8032 0x181a06ec13b0266 0x33c0478361012a 0x8a070c0db0032))) (q (q (w 0x36c04780e1012a 0x2561678019019e 0x6402384130255 0x39604a835701c3) (w 0x4b2073c09501c1 0xc6421880dd028e 0x1bc09983d30782 0x1a43c688290eaa)) (q (w 0x40c3cc8097035e 0x14fc36680d10136 0x151427f854b097a 0x148407a86210ace) (w 0xfc41bf81630a92 0xdfc0b1853f01be 0x27c068808f07e2 0x1d2037c01102c2)))) (q (q (q (w 0x25c03482f701da 0xb2403786750f32 0x39c0728145089e 0x14fc0b1406f813e) (w 0x161c1f8837f01be 0x440ca82c90b22 0x58a06ec14501a2 0x146c29f8323078a)) (q (w 0xbd41f8831501be 0x27c03780dc81bf 0x1be07280e7002e 0x25c05c85410ea9) (w 0x113c33480110f32 0x1bc32f8585062a 0x27c07381450592 0x4a037c017012a))) (q (q (w 0x5e40e1842701fa 0x18641f380b300ba 0x27c06f8619003a 0x6430b80e501a2) (w 0x183c00b80950c1a 0xb24098806f011e 0x1141b087368027 0x3fc0188096803b)) (q (w 0x4540338799002a 0x80c086810302f2 0x604079809b0392 0x18742b182f501a2) (w 0x152c25a853f0982 0x5140b1854509fe 0xc600881a507e2 0x29c133800b0269)))))) (q (q (q (q (q (w 0x80c0bc80670f96 0x4cc0c08123023e 0x69401881130276 0x148407a871102ba) (w 0x15142a484bd09fe 0x158c30e81630a96 0xd841bf816107e2 0x113c023801d0582)) (q (w 0x1e40a2871b0022 0x33c0c580930452 0x27c0098019002e 0x17ea009c095011e) (w 0x19bc33183f10efe 0x113c164835d0d0e 0x25404f80e1028a 0x44009801901b6))) (q (q (w 0x23c0318616803b 0x7443040318026 0x5c009809501c2 0x85a009c0190062) (w 0x7615382a900da 0xa4c02580b50185 0x147c3688329062e 0x7428184ff095a)) (q (w 0x19408c84a709ea 0x14f403e802b09b6 0xbd414b82f10172 0x4ca00ec0f1035e) (w 0xe41bc812102b6 0x136426d812508b2 0x1b418b825b042e 0x1b4419482ed00ce)))) (q (q (q (w 0x13fc29082a70552 0x152c2a28549097a 0xbd414b80f1003a 0x4a00ec1af030e) (w 0x1612009c5c30856 0x133c00783610092 0xae2e180190cce 0x4d400a80070141)) (q (w 0x4ec099811f0246 0x340ae882b0206 0x61436484d10932 0x159416b858501ee) (w 0x45c009809f0c3e 0x2f425c85c303d6 0xdfc0d5841d05d6 0xac35280b9012e))) (q (q (w 0x199c3a080190cce 0x4c18685c30032 0x1e00986f50022 0x312006c1b5012d) (w 0x189a009c06901da 0x642c740158032 0xc6003860c8057 0x5a01cc2c902fd)) (q (w 0xbdc00940178886 0x11600180888027 0x27a024c439013d 0x4bc04f4063887a) (w 0x1b621583b880cb 0x25a037c077012d 0x6ec04b407380e6 0x1f605f80fc80ef))))) (q (q (q (q (w 0x16e2044c0bf032d 0x16e2047c02306ae 0x6bc022405580aa 0x24c01a86188127) (w 0x4403980a300ba 0x42c0bc808f02e6 0xc7201ac01102ee 0x11417b80ed00ea)) (q (w 0x181c16481310c1e 0x5cc0338073018e 0xf430980350336 0x23c05140458022) (w 0x6dc219405d808a 0x1f404980b10c32 0x5cc00880b1054a 0x1182033c05d006a))) (q (q (w 0x40c25d813304ce 0xa9c035820d020a 0xb2430782971042 0x15842dc805f00f2) (w 0x11404780190c0a 0x152c25e808707ee 0x3d417a854509fe 0xdfc04585490a42)) (q (w 0x1cf430c819b0022 0x8c0b9803500ce 0xb3c02a403580ba 0x1a01ac0350062) (w 0xfc02b40078006 0xf4008403f80de 0x4201ec1eb007e 0x1b540fe403f8296)))) (q (q (q (w 0xf40d4814901e2 0x4400c868502ca 0x162c0c285c8808b 0x1a1a022c04500ab) (w 0x52402bc0b90152 0x11426786a500aa 0x1a14002803d0022 0x1402b40458032)) (q (w 0xf400880190d0a 0x80426786a500ca 0x11401f858b01d6 0x594002803d0352) (w 0xf600880190d0a 0x11601e80710c25 0x198c05582c90cdd 0x18dc16b858b059e))) (q (q (w 0x2e42a284ff06c2 0x6434280110b92 0x19ba02ac0450d0e 0xb5c164858b011a) (w 0x13fc29083610c6e 0x14fc2a285490a0a 0x1dfc34283f102c6 0x1a1c2e480190022)) (q (w 0x184c33180d3008a 0x15403b86db007a 0x184c0a2803d0c26 0x2142e6403d807a) (w 0x11a022c03d01b6 0x15601e835d0032 0x1542ba80090df5 0xd6c167857e8013)))))))) (q (q (q (q (q (q (w 0x2401e803f0056 0x136c00582148013 0x12e4020813b06be 0x1fcc00a84cf05f2) (w 0x6ac1ae800f015e 0x59c0af81070706 0x3dc001803d0022 0x2401a8065030a)) (q (w 0x641ae86908013 0x2a400f8009007a 0x3e00c86908013 0x3a004c0d30011) (w 0x24002802300e2 0x11c16780448013 0x2600c80090826 0x2401e835d003d))) (q (q (w 0x5603a86748013 0xda011c0ed00d2 0xd201bc11d0242 0xcdc0044005800a) (w 0xfe1bf882c807b 0x22020c03d042d 0x4140044045843a 0x15e068800880ab)) (q (w 0x2202ec0e90011 0x28c004405f8122 0x7601e801c80cf 0x1b2004c0ad0011) (w 0x35c06a80d906da 0xf9c06a804900ae 0x15c00c829f10b2 0xdc41bf805c807b)))) (q (q (q (w 0xa4c04c804080bb 0x1bec021808880d7 0x8f402f40438106 0xdac022405580aa) (w 0x210c06a8101049e 0x2c08f8000808b 0x57409d81330ede 0x3408184bd09fe)) (q (w 0x13c0bd854b0a8a 0x1cc2be85590116 0xbcc02e82970042 0xc401d807f0006) (w 0xb5c05b82c9006a 0x11c00f816100ce 0x60088019007a 0x400f80190e35))) (q (q (w 0x2dc01880350006 0x1840c04001807a 0x35402480630012 0x2dc00280011086) (w 0x1ec32f400180ae 0x401e86690b0a 0xb5c06980670022 0xdc0ab40098592)) (q (w 0x29414c83190082 0x159c099878d0eaa 0x13fc29086210b0e 0x940138029097a) (w 0x152c2a2854900a6 0xfc405c81af0976 0xb5c117801100ba 0x340118590801b))))) (q (q (q (q (w 0x7c0b0800905ee 0xb5c16480550206 0xf402380110002 0x2606980670032) (w 0x19a431880cd0b09 0x1340178080801b 0x158c18c84d90942 0x16c1e9800b0082)) (q (w 0x20b400987550512 0x1a40768703014a 0x2e17b80ef07e2 0x2c2bf8361003d) (w 0x152436684ad0a42 0x6bc1bf853f0a96 0x32c005c0110172 0x11c0088001001a))) (q (q (w 0x34c0338019007a 0x15c00480450012 0x2240bc4009807a 0x60401c8059003a) (w 0x6a407881fd0392 0x15642be822f02ca 0x152c26a80350006 0xc418080110182)) (q (w 0x11c16b803b0002 0x7600c803d0012 0x38a010c00500c9 0x10c01d801b06fe) (w 0x140238021003a 0x400480350022 0x113c000c019007a 0xc40018194800b)))) (q (q (q (w 0x400b8005006a 0x12c0354001807a 0x4c156825d004e 0x147425684ff013a) (w 0x17b405d854b0a8a 0x1a40d782fd06ae 0x197c2c3801f0002 0x2e429f86cd0fd6)) (q (w 0xb3c1f88047074e 0x8bc00882c901a6 0xe0008019016e 0x3b4164801501a5) (w 0xb3c334806905ee 0xb5c05b80030b22 0x161ab85748007 0xe22780030289))) (q (q (w 0x3a004c3590001 0x32007c0010192 0xc0f580330016 0x2e05b8413005a) (w 0xb42bf807b0c65 0xc00582c5016e 0xfc00480508017 0x2605b802d035e)) (q (w 0x2c00483550055 0x113c00740098002 0x43ae80090006 0x2001c14501a6) (w 0xc01a40098eba 0x6416780ce8007 0xaa005c001003e 0xc0058007000a)))))) (w 0x90002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h44 h52 h58 h60 h64 h73 h84 h90 h91 h122 h123 h124
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u92 := (R u124 (R u91 (R u90 Z1424 90) 91) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z1632 u64 64),(R u121 Z3132 121),Z4063⟩,⟨(R (R Z519 u9 9) u27 27),(R u101 (R u71 Z1999 71) 101),Z3384,Z4152⟩,⟨Z833,Z2348,Z3713,Z833⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2770,Z3949,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R (R Z1763 u66 66) u97 97),(R u128 Z3187 128),Z4087⟩,⟨(R Z572 u44 44),(R u121 (R u73 Z2106 73) 121),Z3441,(R Z572 u44 44)⟩,⟨Z1030,Z2435,Z3762,Z1030⟩,⟨Z1504,Z2804,Z3969,Z1504⟩⟩,⟨⟨(R u71 Z331 71),(R Z1867 u116 116),(R Z3263 u123 123),Z4114⟩,⟨Z675,(R u108 Z2205 108),Z3589,Z675⟩,⟨Z1119,(R (R Z2588 u116 116) u122 122),Z3874,Z1119⟩,⟨(R u90 Z1544 90),(R u52 Z2865 52),(R Z3989 u84 84),(R u90 Z1544 90)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R u37 Z1909 37),Z3322,Z4133⟩,⟨(R u71 Z749 71),(R u101 Z2310 101),Z3647,(R u71 Z749 71)⟩,⟨Z1195,(R u52 Z2666 52),Z3909,Z1195⟩,⟨(R u91 Z1585 91),(R u121 Z2939 121),Z4011,(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 (R u1 Z1672 1) 37),(R u121 Z3142 121),Z4068⟩,⟨(R u91 (R u73 Z535 73) 91),Z2025,Z3390,Z4157⟩,⟨(R u90 Z908 90),Z2376,Z3719,(R u90 Z908 90)⟩,⟨Z1461,Z2783,Z3953,Z1461⟩⟩,⟨⟨Z267,(R (R Z1813 u67 67) u97 97),(R Z3209 u122 122),Z4099⟩,⟨(R Z593 u92 92),(R (R Z2140 u44 44) u58 58),Z3452,(R Z593 u92 92)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2461 u44 44) u64 64),Z3778,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1514,Z2815,Z3973,Z1514⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3297 124) 128),Z4118⟩,⟨Z700,(R u124 (R u108 Z2257 108) 124),Z3612,Z700⟩,⟨(R u7 Z1145 7),Z2594,Z3878,(R u7 Z1145 7)⟩,⟨Z1553,(R Z2883 u64 64),(R Z3993 u84 84),Z1553⟩⟩,⟨⟨Z453,(R u37 Z1913 37),Z3328,Z4138⟩,⟨Z768,Z2330,Z3661,Z768⟩,⟨Z1200,Z2722,Z3925,Z1200⟩,⟨Z1603,(R u57 Z3010 57),Z4016,Z1603⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1726,(R u121 Z3150 121),Z4072⟩,⟨Z549,Z2033,Z3427,Z4163⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2383,Z3741,(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1473,Z2790,Z3958,Z1473⟩⟩,⟨⟨(R u7 Z304 7),Z1819,(R Z3233 u64 64),Z4105⟩,⟨(R (R Z620 u5 5) u9 9),(R u108 Z2158 108),Z3510,(R (R Z620 u5 5) u9 9)⟩,⟨Z1097,(R u121 Z2519 121),Z3824,Z1097⟩,⟨(R u90 Z1527 90),Z2829,Z3978,(R u90 Z1527 90)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1895 101),(R u128 (R u124 Z3307 124) 128),Z4123⟩,⟨(R u7 Z719 7),(R u124 (R u108 Z2265 108) 124),Z3616,(R u7 Z719 7)⟩,⟨(R u71 Z1172 71),(R u52 Z2648 52),Z3882,(R u71 Z1172 71)⟩,⟨Z1562,(R u57 Z2919 57),(R Z3998 u84 84),Z1562⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u101 Z1937 101),Z3351,Z4142⟩,⟨Z774,Z2339,Z3670,Z774⟩,⟨(R Z1230 u84 84),Z2753,Z3937,(R Z1230 u84 84)⟩,⟨Z1611,(R u57 Z3106 57),Z4054,Z1611⟩⟩⟩,⟨⟨⟨Z161,Z1750,(R (R Z3181 u58 58) u64 64),Z4077⟩,⟨(R Z568 u44 44),(R u57 Z2070 57),Z3434,(R Z568 u44 44)⟩,⟨Z1024,Z2392,Z3757,Z1024⟩,⟨(R Z1499 u89 89),Z2794,Z3964,(R Z1499 u89 89)⟩⟩,⟨⟨(R u7 Z316 7),Z1831,(R u128 Z3239 128),Z4109⟩,⟨(R u73 Z631 73),(R Z2193 u44 44),Z3528,(R u73 Z631 73)⟩,⟨Z1101,(R Z2566 u58 58),Z3861,Z1101⟩,⟨(R u90 Z1537 90),Z2856,(R Z3984 u84 84),(R u90 Z1537 90)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1905,Z3317,Z4129⟩,⟨(R u7 Z725 7),(R u108 Z2271 108),Z3632,(R u7 Z725 7)⟩,⟨Z1184,(R u52 Z2657 52),Z3895,Z1184⟩,⟨(R Z1574 u27 27),(R u57 Z2924 57),Z4007,(R Z1574 u27 27)⟩⟩,⟨⟨(R u90 Z485 90),(R u37 (R u7 Z1973 7) 37),Z3373,Z4147⟩,⟨Z778,Z2343,Z3692,Z778⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2762,Z3944,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R Z1628 u64 64),(R u57 Z3116 57),Z4058,(R Z1628 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u128 Z1636 128),(R u121 Z3136 121),Z4064⟩,⟨(R u91 (R u73 Z522 73) 91),(R u101 (R u71 Z2000 71) 101),Z3385,Z4153⟩,⟨Z864,Z2362,Z3715,Z864⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2771,Z3950,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z247,Z1765,(R u128 Z3188 128),Z4089⟩,⟨(R u108 Z576 108),(R u121 (R u73 Z2109 73) 121),Z3443,(R u108 Z576 108)⟩,⟨Z1032,(R (R Z2456 u44 44) u64 64),Z3763,Z1032⟩,⟨Z1508,Z2806,Z3970,Z1508⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1873 37),(R u128 (R u124 Z3291 124) 128),Z4115⟩,⟨Z676,(R Z2222 u123 123),Z3591,Z676⟩,⟨(R u7 Z1137 7),(R (R Z2589 u116 116) u122 122),Z3875,(R u7 Z1137 7)⟩,⟨(R u90 Z1545 90),(R u52 Z2866 52),(R Z3990 u84 84),(R u90 Z1545 90)⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R u37 Z1910 37),Z3323,Z4134⟩,⟨Z758,(R u101 Z2322 101),Z3651,Z758⟩,⟨Z1196,(R u37 Z2703 37),Z3915,Z1196⟩,⟨(R u91 Z1592 91),(R u121 Z2940 121),Z4012,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 (R u1 Z1677 1) 37),(R u121 Z3143 121),Z4069⟩,⟨Z546,Z2028,Z3417,Z4158⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2378,Z3722,(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨Z1469,Z2784,Z3954,Z1469⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1814 u67 67) u97 97),Z3211,Z4101⟩,⟨Z599,(R (R Z2141 u44 44) u58 58),Z3454,Z599⟩,⟨Z1076,(R u128 (R u108 Z2473 108) 128),Z3806,Z1076⟩,⟨Z1515,Z2817,Z3974,Z1515⟩⟩,⟨⟨(R u7 Z338 7),(R u101 Z1889 101),(R u128 (R u124 Z3301 124) 128),Z4119⟩,⟨Z705,(R u124 (R u108 Z2259 108) 124),Z3613,Z705⟩,⟨(R u7 Z1149 7),Z2636,Z3879,(R u7 Z1149 7)⟩,⟨Z1555,(R u128 Z2887 128),(R Z3994 u84 84),Z1555⟩⟩,⟨⟨Z455,(R u37 Z1915 37),Z3333,Z4139⟩,⟨Z770,Z2332,Z3663,Z770⟩,⟨Z1202,(R u101 Z2729 101),Z3927,Z1202⟩,⟨Z1606,(R u57 Z3011 57),Z4050,Z1606⟩⟩⟩,⟨⟨⟨Z141,Z1727,Z3158,Z4073⟩,⟨Z552,Z2034,Z3430,Z4164⟩,⟨(R u52 Z985 52),Z2385,Z3752,(R u52 Z985 52)⟩,⟨(R Z1495 u89 89),Z2791,Z3959,(R Z1495 u89 89)⟩⟩,⟨⟨(R u7 Z305 7),(R u52 Z1824 52),(R Z3234 u64 64),Z4106⟩,⟨(R (R Z621 u5 5) u9 9),(R Z2168 u122 122),Z3512,(R (R Z621 u5 5) u9 9)⟩,⟨Z1098,(R u121 Z2525 121),Z3829,Z1098⟩,⟨(R u90 Z1531 90),Z2833,Z3979,(R u90 Z1531 90)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1896 101),(R u128 (R u124 Z3308 124) 128),Z4124⟩,⟨(R u7 Z720 7),(R u124 (R u108 Z2266 108) 124),Z3618,(R u7 Z720 7)⟩,⟨(R u71 Z1174 71),(R u52 Z2651 52),Z3883,(R u71 Z1174 71)⟩,⟨Z1563,(R u57 Z2921 57),Z4001,Z1563⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R u101 Z1939 101),Z3353,Z4143⟩,⟨Z775,Z2340,Z3689,Z775⟩,⟨(R u57 Z1253 57),Z2755,Z3939,(R u57 Z1253 57)⟩,⟨Z1612,(R u57 Z3110 57),Z4055,Z1612⟩⟩⟩,⟨⟨⟨Z164,Z1755,(R Z3183 u58 58),Z4078⟩,⟨(R Z569 u44 44),(R u57 Z2076 57),Z3436,(R Z569 u44 44)⟩,⟨Z1025,Z2401,Z3758,Z1025⟩,⟨Z1500,Z2795,Z3965,Z1500⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1840 u44 44),(R u128 Z3241 128),Z4110⟩,⟨Z635,(R Z2194 u44 44),Z3531,Z635⟩,⟨Z1102,Z2574,Z3866,Z1102⟩,⟨(R u90 Z1538 90),Z2859,(R Z3985 u84 84),(R u90 Z1538 90)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u37 Z1906 37),Z3318,Z4130⟩,⟨(R u71 Z739 71),Z2276,Z3635,(R u71 Z739 71)⟩,⟨Z1187,(R u52 Z2659 52),Z3897,Z1187⟩,⟨(R Z1579 u27 27),(R u57 Z2925 57),Z4008,(R Z1579 u27 27)⟩⟩,⟨⟨Z493,(R u37 (R u7 Z1974 7) 37),Z3375,Z4148⟩,⟨Z795,Z2344,Z3696,Z795⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2764,Z3945,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R Z1629 u64 64),(R u57 Z3117 57),Z4059,(R Z1629 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u128 Z1642 128),(R u121 Z3137 121),Z4065⟩,⟨(R u91 Z529 91),Z2011,Z3386,Z4154⟩,⟨Z865,Z2372,Z3716,Z865⟩,⟨Z1411,Z2773,Z3951,Z1411⟩⟩,⟨⟨Z261,Z1773,(R u128 Z3199 128),Z4091⟩,⟨(R u108 Z579 108),Z2117,Z3446,(R u108 Z579 108)⟩,⟨(R Z1046 u5 5),(R (R Z2458 u44 44) u64 64),Z3764,(R Z1046 u5 5)⟩,⟨Z1509,Z2808,Z3971,Z1509⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 Z1879 37),(R u128 (R u124 Z3295 124) 128),Z4116⟩,⟨Z678,(R u124 (R u108 Z2252 108) 124),Z3596,Z678⟩,⟨(R u7 Z1139 7),(R (R Z2591 u116 116) u122 122),Z3876,(R u7 Z1139 7)⟩,⟨Z1546,(R u52 Z2871 52),(R Z3991 u84 84),Z1546⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R u37 Z1911 37),Z3324,Z4135⟩,⟨Z764,Z2325,Z3652,Z764⟩,⟨Z1197,(R u37 Z2710 37),Z3921,Z1197⟩,⟨(R u91 Z1597 91),(R u121 Z2942 121),Z4013,(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1712,(R u121 Z3144 121),Z4070⟩,⟨Z547,Z2029,Z3424,Z4160⟩,⟨Z917,Z2381,Z3724,Z917⟩,⟨Z1470,Z2786,Z3955,Z1470⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1817 u67 67) u97 97),Z3230,Z4103⟩,⟨Z602,(R (R Z2143 u44 44) u58 58),Z3458,Z602⟩,⟨Z1080,(R u128 (R u108 Z2480 108) 128),Z3820,Z1080⟩,⟨Z1516,Z2821,Z3975,Z1516⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1891 101),(R u128 (R u124 Z3302 124) 128),Z4120⟩,⟨(R u7 Z710 7),(R u124 (R u108 Z2261 108) 124),Z3614,(R u7 Z710 7)⟩,⟨(R u71 Z1167 71),(R (R Z2641 u116 116) u123 123),Z3880,(R u71 Z1167 71)⟩,⟨Z1556,(R u128 Z2900 128),(R Z3995 u84 84),Z1556⟩⟩,⟨⟨Z458,(R u101 Z1932 101),Z3337,Z4140⟩,⟨Z771,Z2333,Z3665,Z771⟩,⟨Z1205,(R u101 Z2740 101),Z3931,Z1205⟩,⟨Z1607,(R u57 Z3013 57),Z4051,Z1607⟩⟩⟩,⟨⟨⟨Z155,Z1734,(R (R Z3179 u58 58) u64 64),Z4074⟩,⟨Z558,Z2064,Z3432,Z4167⟩,⟨Z991,Z2388,Z3754,Z991⟩,⟨(R Z1496 u89 89),Z2792,(R Z3960 u84 84),(R Z1496 u89 89)⟩⟩,⟨⟨(R u7 Z306 7),Z1825,(R Z3235 u64 64),Z4107⟩,⟨(R (R Z625 u5 5) u9 9),Z2170,Z3515,(R (R Z625 u5 5) u9 9)⟩,⟨Z1099,(R (R Z2537 u81 81) u97 97),Z3830,Z1099⟩,⟨(R u90 Z1532 90),Z2839,(R Z3980 u84 84),(R u90 Z1532 90)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1901 101),(R u128 (R u124 Z3309 124) 128),Z4125⟩,⟨(R u7 Z722 7),(R u124 (R u108 Z2268 108) 124),Z3619,(R u7 Z722 7)⟩,⟨(R u71 Z1175 71),(R u52 Z2653 52),Z3885,(R u71 Z1175 71)⟩,⟨Z1568,(R u57 Z2922 57),Z4002,Z1568⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R u37 (R u7 Z1962 7) 37),Z3359,Z4145⟩,⟨Z776,Z2341,Z3690,Z776⟩,⟨(R u90 Z1331 90),Z2757,(R Z3940 u84 84),(R u90 Z1331 90)⟩,⟨Z1618,(R u57 Z3111 57),Z4056,Z1618⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R (R Z1760 u66 66) u97 97),(R (R Z3184 u58 58) u64 64),Z4079⟩,⟨(R Z570 u44 44),(R u121 Z2096 121),Z3437,(R Z570 u44 44)⟩,⟨Z1027,Z2408,Z3759,Z1027⟩,⟨Z1502,Z2796,Z3966,Z1502⟩⟩,⟨⟨(R u71 Z320 71),(R u108 Z1846 108),(R u128 Z3246 128),Z4112⟩,⟨(R u73 Z644 73),(R Z2195 u44 44),Z3534,(R u73 Z644 73)⟩,⟨Z1109,Z2577,Z3868,Z1109⟩,⟨(R u90 Z1539 90),(R u52 Z2860 52),(R Z3987 u84 84),(R u90 Z1539 90)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R u37 Z1907 37),Z3319,Z4131⟩,⟨(R u71 Z745 71),(R u37 Z2294 37),Z3644,(R u71 Z745 71)⟩,⟨Z1191,(R u52 Z2660 52),(R Z3899 u84 84),Z1191⟩,⟨(R u91 Z1580 91),(R u57 Z2926 57),Z4009,(R u91 Z1580 91)⟩⟩,⟨⟨Z500,(R u101 (R u71 Z1988 71) 101),Z3380,Z4149⟩,⟨Z807,Z2345,Z3708,Z807⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2767,Z3946,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R Z1630 u64 64),(R u57 Z3118 57),Z4060,(R Z1630 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z3138 121),Z4067⟩,⟨(R u91 (R u73 Z531 73) 91),Z2022,Z3388,Z4156⟩,⟨Z877,Z2373,Z3718,Z877⟩,⟨Z1447,Z2780,Z3952,Z1447⟩⟩,⟨⟨Z264,Z1788,(R u128 Z3200 128),Z4095⟩,⟨(R u108 Z587 108),(R (R Z2138 u44 44) u58 58),Z3449,(R u108 Z587 108)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2460 u44 44) u64 64),Z3776,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1510,Z2811,Z3972,Z1510⟩⟩,⟨⟨Z334,(R u37 Z1880 37),(R u128 (R u124 Z3296 124) 128),Z4117⟩,⟨Z690,(R u124 (R u108 Z2255 108) 124),Z3610,Z690⟩,⟨(R u7 Z1143 7),(R (R Z2593 u116 116) u122 122),Z3877,(R u7 Z1143 7)⟩,⟨Z1550,(R u52 Z2878 52),(R Z3992 u84 84),Z1550⟩⟩,⟨⟨Z440,(R u37 Z1912 37),Z3327,Z4136⟩,⟨Z765,Z2329,Z3654,Z765⟩,⟨Z1199,(R u37 Z2716 37),Z3923,Z1199⟩,⟨(R u91 Z1598 91),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4015,(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1723,(R u121 Z3149 121),Z4071⟩,⟨Z548,Z2031,Z3425,Z4161⟩,⟨(R u91 Z961 91),Z2382,Z3733,(R u91 Z961 91)⟩,⟨Z1471,Z2788,Z3956,Z1471⟩⟩,⟨⟨Z288,Z1818,(R Z3232 u64 64),Z4104⟩,⟨Z615,(R u108 Z2145 108),Z3481,Z615⟩,⟨Z1088,(R u121 Z2516 121),Z3823,Z1088⟩,⟨Z1520,Z2824,Z3976,Z1520⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1892 101),(R u128 (R u124 Z3303 124) 128),Z4121⟩,⟨(R u7 Z716 7),(R u124 (R u108 Z2263 108) 124),Z3615,(R u7 Z716 7)⟩,⟨(R u71 Z1169 71),(R (R Z2644 u116 116) u123 123),Z3881,(R u71 Z1169 71)⟩,⟨Z1557,(R Z2908 u116 116),(R Z3997 u84 84),Z1557⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),(R u101 Z1936 101),Z3339,Z4141⟩,⟨Z773,Z2335,Z3666,Z773⟩,⟨(R Z1229 u84 84),(R u101 Z2742 101),Z3935,(R Z1229 u84 84)⟩,⟨Z1608,Z3105,Z4053,Z1608⟩⟩⟩,⟨⟨⟨Z158,Z1735,(R (R Z3180 u58 58) u64 64),Z4075⟩,⟨Z560,(R u57 Z2067 57),Z3433,Z560⟩,⟨Z1023,Z2389,Z3756,Z1023⟩,⟨(R Z1498 u89 89),Z2793,Z3961,(R Z1498 u89 89)⟩⟩,⟨⟨(R u7 Z315 7),(R u52 Z1830 52),(R Z3236 u64 64),Z4108⟩,⟨(R u73 Z626 73),(R Z2191 u44 44),Z3519,(R u73 Z626 73)⟩,⟨Z1100,Z2541,Z3854,Z1100⟩,⟨(R u90 Z1533 90),Z2850,(R Z3983 u84 84),(R u90 Z1533 90)⟩⟩,⟨⟨Z386,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3314 128),Z4128⟩,⟨(R u7 Z723 7),(R u124 (R u108 Z2269 108) 124),Z3620,(R u7 Z723 7)⟩,⟨Z1182,(R u52 Z2654 52),Z3886,Z1182⟩,⟨Z1569,(R u57 Z2923 57),Z4005,Z1569⟩⟩,⟨⟨(R u90 Z478 90),(R u37 (R u7 Z1971 7) 37),Z3372,Z4146⟩,⟨Z777,Z2342,Z3691,Z777⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2758,Z3941,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨Z1627,(R u57 Z3112 57),Z4057,Z1627⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R (R Z1761 u66 66) u97 97),(R u128 Z3186 128),Z4085⟩,⟨(R Z571 u44 44),(R u121 (R u73 Z2100 73) 121),Z3439,(R Z571 u44 44)⟩,⟨Z1028,Z2430,Z3760,Z1028⟩,⟨Z1503,Z2799,Z3968,Z1503⟩⟩,⟨⟨(R u71 Z322 71),(R u108 Z1849 108),(R u128 Z3247 128),Z4113⟩,⟨Z652,(R u108 Z2198 108),Z3545,Z652⟩,⟨Z1113,Z2586,Z3873,Z1113⟩,⟨(R u90 Z1543 90),Z2862,(R Z3988 u84 84),(R u90 Z1543 90)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1908 37),Z3321,Z4132⟩,⟨(R u71 Z748 71),Z2299,Z3645,(R u71 Z748 71)⟩,⟨Z1193,(R u52 Z2663 52),Z3907,Z1193⟩,⟨(R u91 Z1584 91),(R u57 Z2928 57),Z4010,(R u91 Z1584 91)⟩⟩,⟨⟨(R (R Z514 u9 9) u27 27),(R u101 (R u71 Z1997 71) 101),Z3382,Z4151⟩,⟨Z810,Z2346,Z3710,Z810⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2768,Z3948,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨(R Z1631 u64 64),(R u57 Z3123 57),Z4061,(R Z1631 u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
