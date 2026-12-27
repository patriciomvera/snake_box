import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2475727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117660227125306) (lf 155653) (lf 155653)) (lf 2886000675) (lf 1026937276964864197) (lf 1925227)) (node (lf 2214731785) (lf 837765199746654370) (lf 14027432081) (lf 1007667)) (node (lf 118209782161559) (lf 3959873587) (lf 14967070875) (lf 3178761)) (node (lf 990878240020267148) (lf 34638576148527) (lf 53332690051153) (lf 3227987))) (node (node (node (lf 4630814725) (lf 125358553464916) (lf 4630814725) (lf 4630814725)) (lf 15369347237) (lf 44535120437257) (lf 68726792429645)) (node (lf 7674638256168252833928) (lf 130304007577771) (lf 51132995510293) (lf 8255266875)) (node (lf 88520954929289) (lf 855785096552431766) (lf 68725718556701) (lf 3227927)) (node (lf 12819112095) (lf 140200686117023) (lf 9445746397716005191888) (lf 3285391))) (node (node (lf 1188989885118226436) (lf 127005875298467) (lf 876635) (lf 15906480301)) (node (lf 15944596496389) (lf 7449600047) (lf 51682885550102) (lf 69827176546398)) (node (lf 10404369013426501148690) (lf 4501284810151336230954) (lf 121510330736797) (lf 3227943)) (node (lf 53328528777241) (lf 35738289143856) (lf 486444291670442020) (lf 117658213859356))) (node (node (lf 112710479126669) (lf 1044936280432230536) (lf 14832738501) (lf 17248936173)) (node (lf 30238247673875) (lf 11879702701) (lf 119311307448473) (lf 17249067201)) (node (lf 51129505521685) (lf 35738221912093) (lf 12913153249393756520478) (lf 3178821)) (node (lf 123708011454623) (lf 1613893) (lf 1071984270166769830) (lf 1572928)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 1630279) (lf 7449960547)) (node (lf 5436088337) (lf 59926672416811) (lf 15101206673) (lf 67076786634802)) (node (lf 819742003801809042) (lf 11289668611578869858322) (lf 68725987057755) (lf 3178765)) (node (lf 2214846487) (lf 69823216705567) (lf 436900847076114464) (lf 3195229))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 468418346611163144) (lf 13429720636300764741676)) (node (lf 5570207763) (lf 1062946280693907620) (lf 50583239688212) (lf 68727664902236)) (node (lf 6789122479188201341064) (lf 855785096552431766) (lf 105181121517887267174711324) (lf 3244315)) (node (lf 14966579355) (lf 140200551866543) (lf 9445746397715736690848) (lf 3187075))) (node (node (lf 10268778629) (lf 15637733541) (lf 1925339) (lf 69826438324327)) (node (lf 10182728842672787832836) (lf 11745452199) (lf 122060287959190) (lf 141304358887615)) (node (lf 102814874558611) (lf 105015911211163) (lf 8265136760400524181660) (lf 3178801)) (node (lf 35736342700049) (lf 35738154827808) (lf 61029808365639) (lf 1409068))) (node (node (lf 112711552966797) (lf 32438613270563) (lf 14832738445) (lf 17248936113)) (node (lf 47832447000599) (lf 1450159) (lf 977398781112287384) (lf 17248821441)) (node (lf 3394471143134332141588) (lf 11658630518499585654812) (lf 140202833862875) (lf 3162439)) (node (lf 106113677893777) (lf 55530236715013) (lf 57731273498697) (lf 1835104)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 55528357404707) (lf 179227241136199) (lf 16040960235)) (node (lf 11879456909) (lf 59926672416805) (lf 5704933395) (lf 16913301716)) (node (lf 18143619768341) (lf 30239992635415) (lf 68725718605853) (lf 3260687)) (node (lf 4228112411) (lf 106115691405495) (lf 123710025212121) (lf 3211615))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 1324087980348203042) (lf 128107668906183) (lf 15906726061)) (node (lf 5570256915) (lf 1433647) (lf 121510330671253) (lf 68726725247036)) (node (lf 7969822190145161576584) (lf 12416639129) (lf 121510733455517) (lf 3277089)) (node (lf 1318945) (lf 7084410014100092207262) (lf 6778806307) (lf 109961363914776))) (node (node (lf 110511187435657) (lf 15637880999) (lf 6241787981) (lf 1648386740300103726)) (node (lf 117108525670547) (lf 16040452263) (lf 123709622509781) (lf 140754603065534)) (node (lf 120409073901723) (lf 12550750362) (lf 69825498701915) (lf 3309875)) (node (lf 87045020344130017658339344) (lf 141300197744817) (lf 468430992672604198) (lf 109962706092076))) (node (node (lf 253969) (lf 102816082665643) (lf 53331750395977) (lf 1153052362330144976)) (node (lf 10256632915856673923090) (lf 1450157) (lf 6376104027) (lf 3195139)) (node (lf 86322065875085) (lf 35738356244527) (lf 140202833862815) (lf 3162443)) (node (lf 123705863905425) (lf 11953940561512800755716) (lf 15638257893) (lf 2080894)))) (node (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (lf 11611185315) (lf 15436792007) (lf 1941613)) (node (lf 14026940553) (lf 59927477723173) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 17593863929864) (lf 30239925518358) (lf 68725987057741) (lf 3227925)) (node (lf 6375858207) (lf 106115691372719) (lf 141302345490593) (lf 3178861))) (node (node (lf 13745036271621) (lf 15503515811) (lf 8560226109437932765320) (lf 15906676941)) (node (lf 1220629) (lf 7449485359) (lf 47834326425623) (lf 2089087)) (node (lf 32437539397651) (lf 34638710399027) (lf 123709890928797) (lf 3260709)) (node (lf 53328528793625) (lf 1581121) (lf 59930162520101) (lf 138548666662936))) (node (node (lf 9887797112474236461060) (lf 828759099600830600) (lf 7315628109) (lf 16040911023)) (node (lf 117108525670533) (lf 35737416622125) (lf 123709622509721) (lf 17249067261)) (node (lf 981886983952621714) (lf 68723839311931) (lf 69825498701855) (lf 3309885)) (node (lf 106113677910173) (lf 1153027620231119008) (lf 130857454854342) (lf 126455380754476))) (node (node (lf 1433745) (lf 129205167038635) (lf 1513262256791060496) (lf 1153052362061512880)) (node (lf 100615582834835) (lf 12953460881) (lf 8255168603) (lf 3285391)) (node (lf 720662262378037388) (lf 35738356211743) (lf 140202699579551) (lf 3293515)) (node (lf 1335331) (lf 117111478853765) (lf 15638241481) (lf 138550679928886))))) (node (node (node (node (node (lf 286725) (lf 125356808634426) (lf 286725) (lf 286725)) (lf 3422871587) (lf 954875284611965060) (lf 7449976939)) (node (lf 3288473609) (lf 1053937981860438178) (lf 15101206729) (lf 811091)) (node (lf 100615985488019) (lf 3691405347) (lf 122060556427418) (lf 3211529)) (node (lf 990879889489035404) (lf 34638576148511) (lf 53332690051105) (lf 3277139))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 15369281669) (lf 57729796874249) (lf 68726792429613)) (node (lf 1204243) (lf 130303739125925) (lf 50583239802948) (lf 8255135803)) (node (lf 119307817394327) (lf 104465954168998) (lf 68725718491165) (lf 3277079)) (node (lf 14966595743) (lf 105015911309487) (lf 8302034753247350751392) (lf 3309935))) (node (node (lf 84122371432581) (lf 1035927981531652258) (lf 181426532859980) (lf 139104127393965)) (node (lf 46731190542357) (lf 11879702695) (lf 122610110881991) (lf 69827176546366)) (node (lf 87421711769747) (lf 4501284810151336230938) (lf 139103053717661) (lf 3309863)) (node (lf 35736342732817) (lf 35738289143840) (lf 486445941139210276) (lf 123155772080156))) (node (node (lf 112711552868493) (lf 1044936280432214152) (lf 15906480325) (lf 16040960209)) (node (lf 47830433718291) (lf 106114751783085) (lf 123709622395033) (lf 141304358772929)) (node (lf 51131384602653) (lf 68723839311917) (lf 12913288357932669026334) (lf 3227973)) (node (lf 88521223381137) (lf 55530505183301) (lf 130857387475110) (lf 1638472)))) (node (node (node (node (lf 1335429) (lf 116561118134336) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 56630687899719) (lf 8255299691)) (node (lf 5436219409) (lf 33538124898341) (lf 1008921229187940496) (lf 2072805)) (node (lf 963857191877664914) (lf 1499191) (lf 53332555816989) (lf 3162383)) (node (lf 4228128799) (lf 69823216672815) (lf 53332622934048) (lf 3244381))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 30239724199971) (lf 468418346611146760) (lf 13429788191944845393964)) (node (lf 1812127763) (lf 8707655931444491223180) (lf 14832836821) (lf 68727664902204)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 123709890978005) (lf 3277083)) (node (lf 12819095703) (lf 140200551866527) (lf 9445746396616225063072) (lf 3219847))) (node (node (lf 110511187370117) (lf 12416589991) (lf 15705260236) (lf 69826438324271)) (node (lf 10182981046450943836164) (lf 12819226795) (lf 118761685827734) (lf 141304358756543)) (node (lf 120407060603027) (lf 12752216234) (lf 9298154428528259072156) (lf 3211569)) (node (lf 53328528744465) (lf 106115691389105) (lf 61029808136231) (lf 100067101294636))) (node (node (lf 918820095555379332) (lf 58827831877675) (lf 15906480269) (lf 15906709713)) (node (lf 30238650327059) (lf 12953460911) (lf 1008925627905540248) (lf 1157564759124213952)) (node (lf 88521223397525) (lf 11658900734477227884572) (lf 123710025195679) (lf 3211591)) (node (lf 123705863938193) (lf 55531042086981) (lf 7047274569) (lf 1867876)))) (node (node (node (node (lf 1409359877) (lf 116561655005256) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 127008023060679) (lf 15906726059)) (node (lf 14026940557) (lf 59927477755949) (lf 6107619411) (lf 8523849851)) (node (lf 17593863946260) (lf 34638307581975) (lf 53332555767885) (lf 3293455)) (node (lf 6375596059) (lf 106115691405487) (lf 123710025212113) (lf 3277151))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 1324114368627269666) (lf 119310502109321) (lf 130307900350637)) (node (lf 3025491222364862709779) (lf 3288719403) (lf 990910679573102740) (lf 17249050845)) (node (lf 7969822190145161560200) (lf 12953526425) (lf 139103053766813) (lf 3326241)) (node (lf 18144022470681) (lf 9371810785588751483038) (lf 7181492323) (lf 116558433779736))) (node (node (lf 13490069641) (lf 11879620745) (lf 7315529805) (lf 16040943847)) (node (lf 86321931657349) (lf 16040583343) (lf 119311441764553) (lf 140754602934462)) (node (lf 120409073868947) (lf 104466155389082) (lf 53332690034719) (lf 3195197)) (node (lf 87046200935750735069642768) (lf 141300197744801) (lf 495453140528185382) (lf 117659287601196))) (node (node (lf 385055) (lf 129204361732267) (lf 53331750395921) (lf 1153052362330144944)) (node (lf 10256777031044749778962) (lf 106114751766673) (lf 6241869907) (lf 3227907)) (node (lf 121506572230797) (lf 35738356244511) (lf 140202699612375) (lf 3195211)) (node (lf 123708011454617) (lf 117111747322053) (lf 15638257865) (lf 102266795671606)))) (node (node (node (node (lf 4630618117) (lf 138551887888456) (lf 4630618117) (lf 4630618117)) (lf 15369281699) (lf 1646665) (lf 68726792478821)) (node (lf 11879587985) (lf 59927477723149) (lf 1744981) (lf 8523833451)) (node (lf 88520954929301) (lf 34088551759894) (lf 68725987057693) (lf 3277077)) (node (lf 3468267126628559306774) (lf 106115691372703) (lf 123709890961617) (lf 3309933))) (node (node (lf 40133852209157) (lf 12282355879) (lf 8560262138234951729288) (lf 15906676909)) (node (lf 15944596496403) (lf 7449468971) (lf 51682885648454) (lf 69827243663455)) (node (lf 50031738724379) (lf 34638710399019) (lf 139103322218701) (lf 3309861)) (node (lf 53330676293663) (lf 35738356260913) (lf 486445941139456068) (lf 1277980))) (node (node (lf 86321394720901) (lf 1044936280432230564) (lf 14027432133) (lf 17114718383)) (node (lf 954846693886673028) (lf 35737416605713) (lf 119311441666201) (lf 141304359002337)) (node (lf 1286173) (lf 33539064438813) (lf 69825364451415) (lf 3326269)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 130857454854310) (lf 138550008840236))) (node (node (lf 1433759) (lf 102816082649251) (lf 14027432137) (lf 1153051262549885104)) (node (lf 118207768879251) (lf 1581233) (lf 4501428942933745877018) (lf 3293443)) (node (lf 8117288054694580748428) (lf 69823350956087) (lf 1144037465621479582) (lf 3342667)) (node (lf 2617548835) (lf 125907571875973) (lf 1908965) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 126456320278586) (lf 286739) (lf 286739)) (lf 6644097059) (lf 1026932878649892996) (lf 7315742819)) (node (lf 5435957257) (lf 1053944579064422562) (lf 123709085524113) (lf 811059)) (node (lf 118209782145171) (lf 3691405331) (lf 1810525) (lf 3227913)) (node (lf 1302559) (lf 69823216705591) (lf 53332689952801) (lf 3342675))) (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 468418346611163204) (lf 59930162339885)) (node (lf 1543675923) (lf 130303739076749) (lf 50583239802900) (lf 2072701)) (node (lf 119307280507017) (lf 104465954168982) (lf 105180088500219139439820828) (lf 3326231)) (node (lf 10671579287) (lf 105015911309471) (lf 9445746397716005191840) (lf 3342703))) (node (node (lf 9731907717) (lf 11879637157) (lf 1794253) (lf 9298226494919463764140)) (node (lf 46730922074117) (lf 12819243183) (lf 122060287959238) (lf 69827176415294)) (node (lf 102815008792731) (lf 4501284810151336165402) (lf 139103053652125) (lf 3326247)) (node (lf 53328528777233) (lf 292768064666468384) (lf 1062977070777794724) (lf 125354795368476))) (node (node (lf 95118293049477) (lf 1400875) (lf 13758931085) (lf 16040960177)) (node (lf 30238650343447) (lf 11879702701) (lf 1008925627905638600) (lf 17249050849)) (node (lf 2213753419977885646860) (lf 68723839311901) (lf 12913288357382577635358) (lf 3260741)) (node (lf 106113677893785) (lf 55531042054213) (lf 1908841) (lf 1736788)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 93469629776035) (lf 179226167279687) (lf 7449960491)) (node (lf 2951695242168969035784) (lf 33538393350181) (lf 5839167571) (lf 2072789)) (node (lf 963870386419851410) (lf 34638307680295) (lf 68725718605909) (lf 3211535)) (node (lf 6375612447) (lf 69823216672799) (lf 53332622835744) (lf 3277149))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 110514274869385) (lf 15906726117)) (node (lf 3422740499) (lf 1062946280693907596) (lf 14564368533) (lf 68727664771132)) (node (lf 7969822190145161576596) (lf 12953526455) (lf 139103322218715) (lf 3326235)) (node (lf 14966579351) (lf 140200551833775) (lf 6913040483) (lf 94568200896536))) (node (node (lf 13490004101) (lf 11879637129) (lf 1679437) (lf 69826438291503)) (node (lf 86321931657363) (lf 16040452267) (lf 999917878962077846) (lf 140203773386943)) (node (lf 120409073885339) (lf 12752216218) (lf 1826911) (lf 3260721)) (node (lf 53330676293657) (lf 106115691389089) (lf 495453140528414790) (lf 102266124582956))) (node (node (lf 918828891648401540) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 15906513073)) (node (lf 47832446984211) (lf 12953460909) (lf 1008925627771322520) (lf 3162371)) (node (lf 88521223397517) (lf 1564735) (lf 140202833862871) (lf 3227975)) (node (lf 123708011454621) (lf 55531042021381) (lf 7047258185) (lf 1884262)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 1315075282931302404) (lf 14362935495) (lf 16040943787)) (node (lf 10805715081) (lf 59926672416781) (lf 5839151123) (lf 8389615723)) (node (lf 13745371906056) (lf 34088551858214) (lf 68725987057749) (lf 3326223)) (node (lf 4228112407) (lf 106115691405471) (lf 123710025212065) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419427) (lf 8560262142083443769540) (lf 139104127639725)) (node (lf 10403111059) (lf 3288719399) (lf 1761367) (lf 16980484317)) (node (lf 1269787) (lf 105565532897432) (lf 123709890928845) (lf 3178789)) (node (lf 35736342749213) (lf 9371810785588483047582) (lf 6913024035) (lf 117657945423896))) (node (node (lf 13490135177) (lf 15637815461) (lf 6241755205) (lf 17114718443)) (node (lf 117108525703317) (lf 8781505959783715651750) (lf 119311441764505) (lf 1153061708313116862)) (node (lf 837756402579759250) (lf 35738222026797) (lf 69825498701911) (lf 3244349)) (node (lf 87046201075363972919820304) (lf 869299194036617376) (lf 495452590436827174) (lf 123156845821996))) (node (node (lf 148437157003280) (lf 102815948431523) (lf 53331750363153) (lf 1071986469257216176)) (node (lf 10256777044239291965458) (lf 12953460909) (lf 8255152219) (lf 3252619)) (node (lf 121506840682637) (lf 69823350956091) (lf 122610245099679) (lf 3244363)) (node (lf 123708011454609) (lf 125907840344261) (lf 1908967) (lf 105565330604086)))) (node (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 44535120453701) (lf 59930565189677)) (node (lf 14027071633) (lf 3984766962290204688396) (lf 51132995624981) (lf 8523833435)) (node (lf 84122774184073) (lf 279253416822489110) (lf 68725718556749) (lf 3326229)) (node (lf 10805829787) (lf 140200686117047) (lf 123709622460577) (lf 3211631))) (node (node (lf 40133852274697) (lf 15503581351) (lf 8560262142083443769480) (lf 16980484301)) (node (lf 46730922074131) (lf 4228243495) (lf 51682885648406) (lf 69827243663423)) (node (lf 10404368998033204142098) (lf 67624193466427) (lf 123709890863261) (lf 3326245)) (node (lf 18143888220177) (lf 35738356260897) (lf 486445941139456036) (lf 100066027552796))) (node (node (lf 95117487743109) (lf 1044931881714614408) (lf 14832771277) (lf 140203773485231)) (node (lf 954848892909928580) (lf 1369129474381430828) (lf 123709622493385) (lf 141304359002305)) (node (lf 33537319477275) (lf 68723570860077) (lf 52232909938719) (lf 3277119)) (node (lf 106113677910169) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 1490998))) (node (node (lf 11678236816) (lf 129205167055019) (lf 15101206733) (lf 1007715)) (node (lf 100615985504407) (lf 1450129) (lf 14967087323) (lf 3326211)) (node (lf 990879889489084564) (lf 69823350956079) (lf 1144036915530088606) (lf 3178833)) (node (lf 3422855203) (lf 117111747289221) (lf 15638241481) (lf 109963645616186))))) (node (node (node (node (node (lf 141839281831940) (lf 138550948364346) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 1026937276964839556) (lf 7315742763)) (node (lf 3288604689) (lf 1417261) (lf 14027399313) (lf 679987)) (node (lf 118209782210711) (lf 3959840803) (lf 53332555817045) (lf 3326217)) (node (lf 2214846491) (lf 69823216705583) (lf 53332622934096) (lf 3178845))) (node (node (node (lf 13221568645) (lf 139652204838996) (lf 13221568645) (lf 13221568645)) (lf 1026915284114751620) (lf 468414498119122952) (lf 68726792233005)) (node (lf 3422724115) (lf 792728653582860428) (lf 46734747664404) (lf 68726792364093)) (node (lf 119309428072601) (lf 101167352037526) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 12819095707) (lf 140200551866551) (lf 9445746397716005126304) (lf 3252619))) (node (node (lf 110510650499205) (lf 11208532105) (lf 1925325) (lf 1957999)) (node (lf 46731190509573) (lf 16040468655) (lf 999917878962077846) (lf 69826371108926)) (node (lf 120407194837147) (lf 4501284809600976371738) (lf 9298167940976811344076) (lf 3326251)) (node (lf 53330676293661) (lf 35738289045536) (lf 1892455) (lf 138548935098396))) (node (node (lf 112710479093893) (lf 32438747504683) (lf 15906611405) (lf 17248936169)) (node (lf 47830836387863) (lf 12953460911) (lf 1008925627905638552) (lf 17249050817)) (node (lf 3394345040695296950284) (lf 68723570745373) (lf 123710025195735) (lf 3342661)) (node (lf 123705863938201) (lf 46734143692805) (lf 7047274597) (lf 1753174)))) (node (node (node (node (lf 10872832132) (lf 125357211287616) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 179227241021511) (lf 4501501009324950700074)) (node (lf 10805715085) (lf 26941055082509) (lf 6107603027) (lf 1876181)) (node (lf 1253401) (lf 34638307680279) (lf 51133398294557) (lf 3244303)) (node (lf 2080595991) (lf 96114251522628260181950494) (lf 53332488618016) (lf 3162463))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 114912455614601) (lf 16980484331)) (node (lf 5570224147) (lf 1062946280693858444) (lf 14832804037) (lf 563017030879117372)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 123709890977949) (lf 3178785)) (node (lf 14966841503) (lf 140200551833759) (lf 7181475939) (lf 1245208))) (node (node (lf 10268844169) (lf 12416508041) (lf 5436448837) (lf 1648378493627318318)) (node (lf 117108257235091) (lf 12819226791) (lf 122060220711062) (lf 140754603065566)) (node (lf 102815008776339) (lf 104466155389082) (lf 53332690034775) (lf 3326257)) (node (lf 53330676293649) (lf 141300197744825) (lf 495453140528414758) (lf 105564659515436))) (node (node (lf 918828892453707908) (lf 96218878664867) (lf 1712209) (lf 17248886993)) (node (lf 47832447049751) (lf 11879686289) (lf 1794139) (lf 3187075)) (node (lf 121506840682651) (lf 35738356244535) (lf 123710025162911) (lf 3342663)) (node (lf 106113677861009) (lf 11953868503918762827780) (lf 128108608659657) (lf 2064508)))) (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 10773348923200854310916) (lf 15436677319) (lf 130857723322538)) (node (lf 11879456905) (lf 33538124849165) (lf 6107586579) (lf 8389615707)) (node (lf 17593863946248) (lf 34088551858198) (lf 53332555767837) (lf 3195157)) (node (lf 6375596055) (lf 140200686117051) (lf 123710025113761) (lf 3342687))) (node (node (lf 1122313) (lf 12282290339) (lf 7969930299079227113608) (lf 16980484325)) (node (lf 84672462880915) (lf 4228259887) (lf 52232641470535) (lf 140754468831452)) (node (lf 32437673631771) (lf 1531963) (lf 139103322218709) (lf 3227941)) (node (lf 35736342749209) (lf 9371806279240076607646) (lf 1876069) (lf 125354526933016))) (node (node (lf 900803498022609028) (lf 15637880997) (lf 7315497029) (lf 17114718439)) (node (lf 117108257235077) (lf 1450033) (lf 123709622509769) (lf 140203706269886)) (node (lf 981871590655615122) (lf 35738222026781) (lf 53332690001951) (lf 3277117)) (node (lf 88521357631641) (lf 1153027620231119024) (lf 131407143297191) (lf 125355869110316))) (node (node (lf 1302673) (lf 129204227498147) (lf 1513254010118275088) (lf 1153052362329948336)) (node (lf 87421443301523) (lf 11879686289) (lf 6376087635) (lf 3260675)) (node (lf 121506572181645) (lf 35738356211759) (lf 140202699612319) (lf 3260747)) (node (lf 7084274890716363292816) (lf 125908377215173) (lf 15638257865) (lf 116560447045686)))) (node (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 11611185285) (lf 40136939708425) (lf 68726792478765)) (node (lf 14027202705) (lf 97318390292645) (lf 46734814781461) (lf 8523833403)) (node (lf 119307280507029) (lf 105015642742935) (lf 51132995575837) (lf 3211543)) (node (lf 10805829783) (lf 140200686117039) (lf 141302345441441) (lf 3244399))) (node (node (lf 1188963496839159812) (lf 15503646887) (lf 8560262142083443753096) (lf 16980484269)) (node (lf 46731190509587) (lf 7449468967) (lf 47834259308566) (lf 69826438225983)) (node (lf 10404369013426501156891) (lf 2287666513556575436826) (lf 139103322218653) (lf 3211559)) (node (lf 35736342732825) (lf 292768064666468384) (lf 468429893160960036) (lf 102265050841116))) (node (node (lf 95118293082253) (lf 1044936279761125512) (lf 15906513101) (lf 1144045712696983726)) (node (lf 1237015) (lf 1369121227842879504) (lf 123709622493337) (lf 17249067233)) (node (lf 33537319477269) (lf 68723570860061) (lf 69825364418591) (lf 3350935)) (node (lf 123705863954585) (lf 1153027619828400288) (lf 127558852591782) (lf 1523770))) (node (node (lf 1187857) (lf 129205167022243) (lf 123709085556881) (lf 1007699)) (node (lf 118208171548823) (lf 12953460881) (lf 14832853147) (lf 3350935)) (node (lf 990879889489084556) (lf 69823350956063) (lf 1843297) (lf 3342673)) (node (lf 6644080675) (lf 125908377182341) (lf 1908937) (lf 116560715481146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20de25e8687062d 0x20e6077855706f2 0x20ee2fa823f04c1 0x1f241ec65b0da1) (w 0x1d2241fc1eb03b6 0x1d416f870b0f52 0x19ca421c0871083 0xd64355484585e2)) (q (w 0x1bfc37e48478d32 0xbf433c46fd800e 0x1a6435548498912 0x98c10382429097) (w 0x11242a5484d84c2 0x213e0f783de8a97 0x110c37987a70ee9 0x1bd43794851800e))) (q (q (w 0x1eac38646f3800e 0x1bd600380750de2 0xaba429c1c70785 0x215e17e885580be) (w 0xf0a42cc4890b4d 0x824142485b839a 0x129a42ec2af055a 0x13c426485f87c2)) (q (w 0xccc1d082fb00fa 0x218617a83da909b 0x162a431c20b0485 0x1bfc38a48658a36) (w 0x1c563b786ff80ea 0x18643b7c5050d61 0x21a60a2834c90cf 0x10438587a90e01)))) (q (q (q (w 0xe74426486b80ea 0x21b60f8807c909b 0x112a437c5210d59 0x21ce29e88718a5e) (w 0xbdc15780930cf5 0x8fc2ef48758c76 0x21e62a686c090ef 0x162a43dc1bf0791)) (q (w 0x2d4084487d8aaa 0x71c2c5487f834a 0x1dca441c5171103 0x1d4221870d0f56) (w 0x221e1c286c4910b 0x19e2444c1a902ad 0xbec339488b85f6 0x16b42f385be911b))) (q (q (w 0x2246241843c911f 0x12a2449c3330fc1 0x33c09748958a2e 0x17f412e489789c2) (w 0xbec3e748998442 0x1eac393489b85e2 0x227624684a68e4f 0x10f421d845b080d)) (q (w 0x227e173807c88b7 0x2286173823b04c1 0x1f2451c3990641 0x228a452c2c50342) (w 0xe5403e48a38476 0x22a61ce86d0914f 0x972455c237064d 0x6841eb48ad846a))))) (q (q (q (q (w 0x1a6435648af87be 0x22ce31186aa9163 0x104c26548b58d26 0x22e62ff87e2916f) (w 0x97a45dc6570da1 0xebc19248bd847e 0x23061bd86c2917f 0x230e178863f0cf5)) (q (w 0x1f2462c21b04bd 0xdb41a648c78596 0xbc411082629193 0x233617482609197) (w 0xc92467c23b00f9 0x81c13148d18722 0xe8403e48d384c2 0x138c2d548d5873e))) (q (q (w 0x14fc0f388d78906 0x8ec1d1832091b3 0x23761d3832491b7 0xd44463c1a1118d) (w 0x23860ce88df869a 0x229a471c5550d89 0xe9419248a78726 0x239e1da834c91cb)) (q (w 0x12a2474c27506a1 0x15b436948eb8a2a 0x1f2477c6db11db 0x201a478c3a90756) (w 0xe8c1a548f386aa 0x23de3b9844291eb 0x133a47cc149016d 0xb3c13048fb8826)))) (q (q (q (w 0x23d613888f491fb 0x23fe0a283a50699 0x1ab2480c8f500fa 0xe1418b49038d02) (w 0x196c1748678920b 0x242634086c4920f 0x1092485c69f0681 0x12f2486c427010a)) (q (w 0x14042bd490f891a 0x18242dd49118352 0x2041e349138c06 0x1a4c35549158106) (w 0x24663d586f0922f 0x110a48dc5ad0b79 0x1f2377c6ef0ee2 0xf72163c09b058e))) (q (q (w 0xbfc44f491d8666 0x247e2ff867a913f 0x248602583f90875 0x19c2491c2e900f9) (w 0x26c03e49258c5e 0x1d72494c1a3124f 0x1d41c787110f42 0x7bc17c891c9257)) (q (w 0x24b61c8834c923b 0x24be2de867d0d55 0x177a498c5f104b5 0xc9a2f7c4130bde) (w 0x77c43649338202 0x24d606f811290db 0xa120acc1a502b1 0xaba142c2c90416)))))) (q (q (q (q (q (w 0x8a42e8493780d2 0x110c37c87769273 0xc8a3bbc78d0df3 0x48412c493b846e) (w 0x24fe17d867a927b 0x4044a0c3310649 0x25161b683229287 0x22724a3c3e50951)) (q (w 0x1a0c253494987ca 0x145c4a3494b8b7e 0x56605a8158929b 0x16ea4a7c1010995) (w 0x123425149518b5a 0x25560df83c292a7 0x25523bac7750885 0x414193495786ae))) (q (q (w 0x8a420485de92b3 0x257624684a492b7 0xc8a4afc1c70791 0x190c49b4961847e) (w 0x25962d685cc92c7 0x163a386c70d00e9 0xb8c03e49678382 0x102c2e842e385e6)) (q (w 0x25ae074831692d3 0x25424b6c54d099d 0x38437a495187ca 0x19fc252496f81ca) (w 0x25ce20985d892e3 0xc924bac0550875 0xc9a4bbc07d0342 0xf0a4bbc9770476)))) (q (q (q (w 0x185433a497986de 0x22ce34c88b292f7 0x19e24bec4750851 0x1dec221497f8c22) (w 0x260628d86ac8ef7 0xbb41eb49838d32 0x228e19688a285db 0x1c124c2c6570bb1)) (q (w 0x38408a47058f4e 0x262606f84be930f 0xc524c5c05504c1 0x1e9c3b1498d856a) (w 0x1ea437680068ec7 0x263e34986c48ddb 0x2646249854f0975 0x264e17e805304c1))) (q (q (w 0x265611e86590bb5 0xa9a4cbc2750419 0xa0a4ccc21904ea 0x1534264499b8c2a) (w 0x1ab24cfc0df133b 0x123425f49a18d26 0x269633f84a29347 0x111c2a549a78d5a)) (q (w 0x26a619983de8a97 0x12fa4d5c04f0141 0xf7a4d6c48d0816 0xebc03e49af85f2) (w 0xe6403e49b1875a 0x191c43c49b38736 0x26d606f84bc90f3 0x1b0a4dbc4fd0989))))) (q (q (q (q (w 0x112a4dcc36d0c8e 0x19ec4ddc4670c22 0x8ec19149bd8cf2 0xc8c07e88ce937f) (w 0x191c33c49c1864a 0x271611085c49387 0x127e341849f0b7d 0x10f24e3c1ab016d)) (q (w 0x14c05049c9806e 0x17cc32b86789397 0x21ce43987be939b 0x19da4e7c36d07b5) (w 0x17c0bc49d18c82 0x275627f834c93a7 0x1332388c7a10e21 0x9e41a544cd8826))) (q (q (w 0x1e403b83b693af 0x276e31d89c493b3 0x1cbe38587a90e5d 0x1d24eec07503a2) (w 0x15342c3472f8e5e 0x278624f84a293bf 0x278e2af855b1109 0x19ea4f2c05f10b9)) (q (w 0x13c09449e78bf6 0x27ae31d85c493d3 0x19da4f6c32d07a9 0x4ca22ec45d08ce) (w 0x40426349ef80aa 0x27c632d8676898f 0x27ce23384690559 0xf524fac1070649)))) (q (q (q (w 0x153426249f7865e 0x11a4014806e93f3 0x27ee02789ab0266 0x1cc63a687a10e61) (w 0x1d3627184830b45 0x193c3b987ab0f39 0xbbc03e47738886 0x27fe13a834a93fb)) (q (w 0x1f2500c2710695 0xd32172c2f705ca 0x135c2d04a038292 0x18a2502c56d0906) (w 0x110c3b887a90f32 0x1dc608283248c53 0x16f23ccc6930d51 0x26c4524a078d0a))) (q (q (w 0x22961f284248137 0x173a504c5150d51 0x9dc1544a0b8c8e 0x28363498a0884ef) (w 0x1a507c04504b1 0x8f416a46f18de2 0x1c48c871e9423 0x1c4638880749233)) (q (w 0x12f24bac41312e9 0x1ab2509c48d01d2 0x16b42e74a1592e2 0x266e166899a942f) (w 0x2652431c2c910c5 0xcb445049958bea 0x232e2fd88ca9143 0x246a482c3011209))))))) (q (q (q (q (q (q (w 0x1384490491b8bce 0x27162f889c49243 0x27024c9c5ff1325 0x1bdc00349c18662) (w 0x1e37d80068def 0x1d237dc70f00e9 0x1c4c03a470b8e16 0xc263a8830880eb)) (q (w 0x1262221c7790885 0x1e1424c470f8f06 0x12663c084988e27 0x1e3a3a8c7a90ed1) (w 0x1ea438547698f52 0x1c5e3d587168e17 0x1e223a9c7ab0ea5 0x1eac37847798f56))) (q (q (w 0x1e063d588f68de3 0x1c623b6c7a70ed9 0x1e9c39047198f4e 0x1cde3d387368e43) (w 0x12623a0c7a70e81 0x1e8439c44998f4e 0x1d963d087648e73 0x1a37bc7a10ded)) (q (w 0x1e5403a40078f2a 0x110e3ca844280eb 0x1c72383c75f0e0d 0x1d7c392471d8ebe) (w 0x1cb63af872c8e4b 0x1cf2399c75f0e65 0x1d7c3a2473d8ebe 0x1d1e3af87468e8b)))) (q (q (q (w 0x1d6a3a7c75f0e9d 0xe7c426475b8ebe 0x1dd431082168ebf 0x85e37686f30e6a) (w 0x2da39ac153001d 0x1a2207bc0f7029e 0x1c3c37e87838b62 0x15442aa877b0df2)) (q (w 0x1e262d786888f0b 0xd2a3c7c0450141 0x1cd41a64795874e 0x14424380a08f43) (w 0x1ea64eb844a8f4f 0x236c3d5c04f00f9 0x33c07c80f70252 0x86411b820c909b))) (q (q (w 0x1bfc3cb48f784ea 0x13c42b080871433 0xf0c1e086ad031a 0x19ea50dc693131e) (w 0x16aa50ec4890dbe 0xa9a50fc4890dbe 0x2d40864a2180be 0x1c54208410d834a)) (q (w 0x288e1f384a88e2b 0x1b4a394c7290279 0x1e8c3274a258a9a 0x12442524a2780ea) (w 0x28ae31e844a9453 0x2ce24880e10165 0x28b62a885591109 0x252a517c63f0d6d))))) (q (q (q (q (w 0x16b42e84a3187ca 0x28d63b6840e9467 0x11c45164a378df6 0x144c3bd4a3988ea) (w 0x28f637e8a3b8a0e 0x28fe06185170949 0x1f0e0e681bf0f85 0x290634f837511c5)) (q (w 0x290e23b86ef0ef9 0x29161be837f0df5 0x291e20486470bb1 0x292611480df0655) (w 0xf7c1ec839b05c5 0x29362a684bc9497 0x1b124abc37512ad 0xf3c19543898712))) (q (q (w 0x141c2524a4f864e 0x2c06d4a51891e 0x29561ba86c494a7 0xe2252bc6470bb5) (w 0x7521c4c69f0ab2 0x63436241d58e5e 0x246407a4a598316 0x129248cc48d0922)) (q (w 0xf0a52dc48f09e2 0x13ea52ec1b706e6 0x123c09d850f14b6 0x129422a852694bf) (w 0x1e4c2b0848d113a 0x296c38587110f0e 0x1be43c685268f0f 0x129422a84a68a4f)))) (q (q (q (w 0x1d66003875894c3 0x298e228844f0951 0x1b0a532c5070b15 0x29842934a678572) (w 0x214e1ab88528a4f 0x1c32534c1950225 0x66a535c38d0716 0x25bc38685590372)) (q (w 0x18d42254a6d94d6 0xf22537c7c90c86 0x120c2d34a71839a 0x18de31b87ea94e7) (w 0x1b1253ac47d0b4d 0xe0c18b4a778a9a 0x29ee034846c94f3 0xd253ec1b70785))) (q (q (w 0x29843bd4a7f80ca 0x2a0633f86a10d46 0x217a541c03d0231 0x63c1a1485f8172) (w 0x2a1e1ce8324950b 0x1b0a292c7770a49 0x123c25147778c96 0x1e6e221879a9513)) (q (w 0x1b0a545c385068d 0xc045454a8d870a 0x2a4612085da951f 0x2a4e3ba85b10de5) (w 0x174254ac6550d9d 0x39453c4a978d06 0x16bc2dd4a798602 0x2a6e15c87729533)))))) (q (q (q (q (q (w 0x21ba0c3c1870685 0x1a22437c69906be 0xc1c3c14a9d8922 0xdcc0c383c28f07) (w 0x6240cb858a830f 0x2a8628a86ac953f 0x2682551c0b91139 0xe0437d4aa58a42)) (q (w 0x182434443838706 0x2aa628686ac954f 0x181c09e872d0ef5 0xd0c05583410686) (w 0x16ec34184a28c0f 0x279632a89e49557 0x291e25d8a470d81 0x1732556c5550d81))) (q (q (w 0xdec3624aaf8c8e 0x197632e86d09563 0x2742559c56d0989 0x1bc24e8c2f70902) (w 0x1bd255ac303060a 0x1bea55bc0e701c6 0x19d22aec7750aba 0x12544284ab988de)) (q (w 0x1a043614abb8926 0x2afe241843e957b 0x1034560c76d0ee9 0x248e17e89229587) (w 0x2b16164820b0505 0x372563c47b08d9 0x376098812f03c6 0xf0a564c3590fbd)))) (q (q (q (w 0x2b361bc8acb8376 0x1712557caaf0d9d 0x7040894acf88c2 0x2b4e0f489ae95a3) (w 0x173256ac5550b0d 0x10242604ad78816 0x25ac34384bc95b3 0x1a743604adb81d2)) (q (w 0x2b7e34185cc95bb 0xc52570c69d1109 0x123425d4ae39212 0x2b8634d8ae095cb) (w 0x166385870900b1 0x178a384c461080d 0xd8c1e04ae78cae 0x2bae1f085ba95d3))) (q (q (w 0x2192576c67d0d51 0xdfc4424aef8382 0x1752579c37d15e3 0x2bb42dd45d58452) (w 0x2bde0cf832495eb 0x2aba57cc67d0b75 0x153c4424aaf8a9a 0x73c442454f8aae)) (q (w 0xf041e48acd06ee 0x1164284877495f7 0x1ab257ec6ad0d56 0x2c062848aff8d2e) (w 0x1bc2581c44f1109 0x45a582c0bd018a 0x3a44d64b0781d2 0x2c2e34384be9613))))) (q (q (q (q (w 0x422586c5150b15 0x1e442b14b0f835a 0x2c4e20584c09623 0x1a5c442862705bd) (w 0x1d2435686b10d2a 0x187c3554b158e16 0x1dec16f8b178d2a 0x1d2458a85090a32)) (q (w 0xddc1bc86ff0e16 0x2c5602984388e93 0x140a58cc5ff0cf1 0x2042c64b1b828e) (w 0x6bc3684b1d810a 0x1b3a58fc6570d9e 0x1aaa590c56d0dbe 0x6c40894af995f2))) (q (q (w 0xf5c57b82c69647 0x100a163c39d07b2 0xabc016868f08ca 0x2bde31d8221138a) (w 0x2302592c4d30989 0x76403e48c18d26 0x2ca61238438964f 0x2b9249bc2f1126d)) (q (w 0x194c2ed4b2b8812 0x2cbe3298972965b 0x230a593c1e9164d 0x1b6445d48c38dca) (w 0x8fc19883229177 0xae415a85ce9663 0x2cd63a086fa9667 0x2cde099819f025d)))) (q (q (q (w 0x2ce619880fd0261 0x1b5a45ec3311179 0x1d841f74b3b8cae 0x141435b46ed8dda) (w 0x14462888afe967b 0x2bfe08084d50995 0xca259fc0f9112d 0x26cc03e832981fa)) (q (w 0xccc5a0c2f905ce 0x2a4e2d78a929687 0x162a5a2c23f064d 0x16ea285c50b0aa2) (w 0x1aaa5a3c4a70d06 0x1aa25a4c6950c36 0x18c413b4b4b92e2 0xb2c167820c969b))) (q (q (w 0x17dc20985e0969f 0x6760ce89268bc3 0x15542e6867d0d81 0x86c00749278816) (w 0x1a4c4c04b518446 0x27f616289fc96a7 0x25e12d809704bd 0x4c25aac027080d)) (q (w 0xc9a5abc12d0046 0x15a43694b598482 0x35427084b296b7 0x42e0d2810a96bb) (w 0x98a5afc05304c5 0x15643624b6180aa 0x20f25b1ca6b0e1a 0xe441eb4b65873e)))))))) (q (q (q (q (q (q (q (w 0x2da6165828296cf 0x22d25b5c463080d 0x88c1314b6d86c6 0x1b0a5b8c04d16df) (w 0x42a5b9c37d0c9a 0xd743e4410b816a 0xfec21c4b758fde 0x121c21c4b77809a)) (q (w 0x2a5e54b84be96f3 0x1145bdc21f04c5 0x941304b7d85de 0xeb41914b7f84b6) (w 0x14bc2814b818476 0x2e161d386d09707 0x133a5c3c6930d81 0x6ac1914b89835e))) (q (q (w 0x19fc25d4b8b864e 0x21425c6c55511c6 0x2bf25c7c3e307d2 0x16b44b44afd9692) (w 0x11d42c649698bd2 0x11d40e7858e9723 0x2e5608284ce9727 0x28ca135c26b0c1d)) (q (w 0x30c4a64a338bd2 0xf641738b26972f 0xe8c1914b2787ae 0x27d403e4b998476) (w 0x15c45049f59366 0x9412d4b9b80f2 0x228411d82e71736 0x2e762f885de9737)))) (q (q (q (w 0x2b4e5938ad31365 0x34606c80d1001d 0x2b0e2aa85511585 0x10c626784310991) (w 0xc8a507c21f141d 0xbe45af4b278722 0x2e7611f8b9c973f 0xd4256fcadf097d)) (q (w 0x2422487a116d2 0xa0a3d0c153001a 0x2da61c983510412 0x284236816f02ad) (w 0x9414f82a3069a 0x5be02e80090066 0xa8e29585350895 0x2b425d0c40b1039))) (q (q (w 0x9e41a84ad181d2 0x17a41f285be9747 0x13f42be4ba58b5a 0x2ea616583b4974f) (w 0x9da55fc4e3157d 0x33c07b421d843a 0x9de3738a2e81ef 0x2382597c5f3165d)) (q (w 0x1b845b248e180ee 0x2dc62fe8b7096cb 0x25425bbc5fd16ed 0xbbc50749518bd2) (w 0x876319821c941f 0x2aa2059c3050165 0x190449b46338d2e 0x2aa61ae87de926f))))) (q (q (q (q (w 0x2e6a4c1c35f1305 0xcb45694b9b865a 0x2136198884c95a7 0x1d2252fc6a314bd) (w 0x14544d043bb8776 0x2ce05e80b28e93 0x27a257bc2f115ed 0x53428149e98666)) (q (w 0x18c432986169757 0x18c42254bad84f2 0x8a452b4baf8c82 0xd440d78ba894af) (w 0x265e10c89969753 0x2212397c72f03a5 0x245c35686210a12 0x1ac25d8c6931692))) (q (q (w 0x3d25d9c6210a32 0x3d25dac7110e46 0x3d608b8119014a 0xd325dbc4010069) (w 0x9c41534bb9829a 0x2ef612b86729777 0xd2a5dfc2fb07bd 0xbfc46a4bc184fa)) (q (w 0x2f025e1c3df07b2 0x1d43d14bc18726 0x1b1416086c0978b 0x2f2603282ae978f) (w 0x1ada5e5c35d1541 0xbec1ed4bcd8c5e 0x2f4617d83d4979f 0x2d1a5e9c14d02fd)))) (q (q (q (w 0x2f5e2f68bd587ca 0x19ca5ecc6550ced 0x17325edc67908be 0xe4c1a74bdd9586) (w 0x28a605e8a2897bf 0xc525f0c14d11d1 0xa9430b4be3870a 0x24041da8b4f05a6)) (q (w 0x229c4788351034e 0x2f84034805f0896 0x7343d742a584ea 0x1a4c4714b4f878e) (w 0x69c4fe899897c3 0x16f2152c2a511d2 0xa9c30c88e9841e 0xa944ff49fd855a))) (q (q (w 0x27fe11c8996854b 0xc525f2c99f0d89 0x19041564be78d0a 0x2e6403e4be985ca) (w 0x14cc2254beb9716 0x2f8a5f7c54517db 0x38418c4be38602 0x1ae41da4bf1860a)) (q (w 0x2fd6107891a97e7 0xb645fbc2db0e19 0xdbc1e04bf98f02 0x2ff616d888497f7) (w 0x170a5ffc0df0635 0x13542624c0187ca 0x12e625c85d09807 0x269a5e4c21f1791)))))) (q (q (q (q (q (w 0x73c37f4c0587ca 0xcac1288324980f 0x214e1b788529813 0xc9a605c53f0d6d) (w 0x2c143864c0d81f2 0x30461b389a0981f 0x37c2604c138a36 0x305e2aa890e982b)) (q (w 0x32a5b4cb690699 0x148c3584c198e36 0x307620584ba9837 0x1cee003873b0429) (w 0x307e11480df0641 0x30862c584510b19 0x982611c52f1755 0x21da612c099013e))) (q (q (w 0x12ca43bc5f70826 0x87c12e80270046 0x309e2a686c6804f 0x1592498cb511261) (w 0x1312614c58f09e2 0x1e5c2b24b0f961e 0x8a41b683209857 0xb1e16388a8985b)) (q (w 0x15e4454c65b00f9 0x30be4d886d30da2 0x30c631e847b0ce1 0x2612619c62f1455) (w 0x37c08b4c358be6 0x30e632b8b20986f 0x16ea61dc4770b0d 0x11542124c3d8c32)))) (q (q (q (w 0xbbc3218854987f 0xb1e36e82c69883 0x2a6a621c6db0d9d 0xbc12c4a9b8c06) (w 0x1245ab812f0136 0x2d161988b44988b 0x1f2623c1e30265 0x1446234c4980a2)) (q (w 0x191c2a686d4988f 0x8dc4624c4b86da 0x31364d889c0918b 0x19ca627c2410bbd) (w 0x20ea628c671013e 0x3fc1d84c539246 0x315e0f1807c98ab 0x4b409980ff0f55))) (q (q (w 0x29fe0698a7e8f57 0x211262cc36d0785 0x77403e48458bea 0xbfc33d4c5b83de) (w 0x15e62bc807c98bb 0x27325a1c23f1685 0x8fc1904c5f890e 0x2c2014c618662)) (q (w 0x19d4237842498c7 0x15142254c6587c2 0x15e62bc86d298cf 0x31a6213890d007d) (w 0x31ae29885410895 0x2e52303ca850c0d 0x244608280b71222 0x49c542c1e312ed))))) (q (q (q (q (w 0x31b65f7817c972b 0x60c01a85450801 0x31c6069800e98df 0x48c5424c73819a) (w 0x2f1c3b986c098eb 0x8fc2fa85de98ef 0x31ee56487ee98f3 0x128a63ec1bb0b15)) (q (w 0x27844a343e787ce 0xd543e449e187ca 0xd8c3e443558fbe 0x29043e64c7f8fde) (w 0x29044034c818fa6 0x29043df4c83905e 0x1a6c3ba47bf8f82 0x103c2278ac08f83))) (q (q (w 0x254c2c3869b0d3a 0x2b062aa88e3171a 0x2b2a642c55515c9 0x70c37d4c8786fe) (w 0x7145c84c89836a 0x8fc4a288e29723 0x19fc4da8326928b 0x283c0074945928a)) (q (w 0x265c1938beb01f2 0xd841ab87c90fbe 0x314a4cbc331047e 0x8fc1938b8b024a) (w 0x29043f341258662 0x251611f8944936b 0xd64645c6991541 0x20ac5208802991b)))) (q (q (q (w 0x200e6418c8116da 0x5f24c0c3651301 0x82c1a54c818a66 0x274c03e4c838656) (w 0xb6c1e449d38292 0x32460eb8178991f 0x324e55685c90d11 0x1a2264ac72301e1)) (q (w 0xb941574c9795c2 0x160c1e14c998c76 0x13c5c4807c9937 0xc9c63a82cf0252) (w 0x2e260808331064a 0x201452ac69f14a9 0x139420b8b88900b 0x8dc0074b898936))) (q (q (w 0x33464ec0d3064e 0x139408083311712 0x25b42c54b898936 0x328628b87ba993f) (w 0x12409481b1193e 0x105c4888b89001e 0x4041938237024a 0x2446198849b09ca)) (q (w 0x1b0c5b986491459 0x19fc53b84ce993f 0xf9434587c49947 0x328c25284a70a2e) (w 0xc941b684170fc6 0x244405c84e50202 0x126c0928b890662 0x31d463981288f8b))))))) (q (q (q (q (q (q (w 0x6c4650858a9223 0x17fc5bc4b898aaa 0xe9403e889d07c2 0x4a405c88830f7e) (w 0x24443f385551712 0xc941938237059e 0x136c20c80550662 0x1efe4678320859f)) (q (w 0xb3e3e28125059d 0x234c131802b001d 0x1542ff89230f4e 0x2e6452a88008f4f) (w 0xcc43d3807d121e 0x24462aa87e68f4f 0x305c41647a78f4e 0x37c09187a6905b))) (q (q (w 0xb3c07c80fd09b6 0x263c3f742cf8f8a 0x1394167894306da 0x145c4d047a78936) (w 0x1e9a3e2c7ef06ca 0x105c272810112da 0x4a23d3c49b024a 0xcc44558c7518e2)) (q (w 0x2de60eb8c5692db 0x1544b64b898252 0x3345ca812892db 0x25b602a833112da) (w 0x243a3e2c7c50f75 0x1f9c2aa896d01be 0xb3c3d384db0f8a 0x13c0f18128859f)))) (q (q (q (w 0x1f164da87de8f4f 0x2bc24b6c4d50fc9 0x2e344c88b911842 0x71c49386490c9a) (w 0x1eec3f3840b0bd6 0x25b43f349278fc6 0x13843f249b58aaa 0x1a7c25e880095e3)) (q (w 0x2c4c4004b958cfe 0x2e5436283750ffa 0x1fb2400c911100a 0x23943df4927924e) (w 0x1f2472c3310f4e 0x1e9c46d88e5074a 0x1f14493833101aa 0x4944b684e5136a))) (q (q (w 0x2c4c3f347c5859e 0x40448887ed0fc6 0x49457887c501be 0x75c03e4125859e) (w 0x1240698b88859f 0x1b1461685d08f8b 0x239625d867f0d06 0x2602092c1250fc1)) (q (w 0x1cfc11849118d26 0x1e9c16749278de2 0x25b64918b70859f 0xf0404382d90e5d) (w 0x4943f449818786 0x87c11d8258824b 0x26d602487c505c2 0x962578c3570f75))))) (q (q (q (q (w 0x1942589c21905ca 0x4943f84b898f3a 0x29962a88a64824b 0x2e5633a846f0b1d) (w 0x30b63f78c7f0e91 0x25da62bc08b0b19 0x404097812d012a 0x236c04a807c98eb)) (q (w 0x1f7a04ac12f025a 0x514648435786ae 0x328634587ea9923 0x32962538ca387ca) (w 0x2a92653c1950979 0x121c21e4aa586ca 0x239660a88e49953 0x155460ac5eb0816))) (q (q (w 0x3e4066812e9957 0x34c59b896c995b 0x32b42fe88c5001e 0x31d24b6c33100aa) (w 0x32761988101193a 0x1fb42d685e70ba1 0x1f9444187ba995f 0x32a2658c7e70aaa)) (q (w 0x102c4094ca98bfe 0x3272659c90f0982 0x32761988c75019a 0x25402780cd01b9) (w 0xe941d1807d0f8a 0x37c20583250ffa 0x1a342f38cb311ca 0x2a8c04a40dd8662)))) (q (q (q (w 0x20b41f280df11fe 0x37441188051032 0x32842aa868d0662 0x2a1409840959482) (w 0x1ff6654807c81bb 0x3f448787ff1732 0x25402a80dd01be 0x106434683311482)) (q (w 0x49464e87e70aaa 0x10241148cae812b 0x32c4080894f064e 0xcc409280950fd6) (w 0x3a04ac68b0d1a 0x256463088ab188a 0x1ffe11f83310202 0x1f9c2aa83311289))) (q (q (w 0x201609287ff8ffe 0x17c62f88b511179 0x2563f088050129 0x20163dd89110fdd) (w 0x208e44b80d7001d 0x20b60928c9d1009 0x1f206ec33101b9 0x37463880fd188e)) (q (w 0x1545cc82a5195a 0x1d243f18ac918fe 0x1fb43f287ef182a 0x37619887e70aaa) (w 0xcc409687a712ed 0x87c007489781aa 0x200c58982e104b2 0x8ec5cc880112da)))))) (q (q (q (q (q (w 0xcc409981e300fa 0x3f407c80df01aa 0x2e644004803912e 0x200c027805500fa) (w 0x37444b80df01fa 0x2544168331024a 0xc9a04ac095100a 0x1ffc04a40dd8662)) (q (w 0x2563f487e1024a 0x4962aa83311829 0xfec3ffc22514fd 0x200e38b871e9003) (w 0x20ca04ac0950fe1 0x22ac4114805974a 0x208e198810118ea 0x20b634486bd0b9d))) (q (q (w 0x124418b80a50949 0x289a419c6f1156a 0x225e55886c70d36 0x1e02472c06518dd) (w 0x1a74560876b0a26 0x3214471840f0d36 0x191c11485dc928b 0xafc3a08232929f)) (q (w 0x16c45f387750d86 0x1164283867d0b5e 0xf942e189e10b7e 0x124438c80c892db) (w 0x289e2518775003a 0x315a53fca390849 0x5346404a85810e 0x1c8400080f29547)))) (q (q (q (w 0x2a7c38686fb1066 0x113c25148339726 0x1bdc38d80c89583 0xed60d083b4988b) (w 0x23e2613c647184d 0x223c4b64c4781f6 0x315e016840492db 0x301a630c9a50d85)) (q (w 0x3346234c078376 0x18ae3cd862a98df 0x1e6e48d888f07d6 0x178a025c04b1001) (w 0x8a434086c30c8e 0x3ca2f1c31b062e 0xafc18a48018e3e 0x2ad434383e698e3))) (q (q (w 0x2e4c419870d062e 0x133406f85e287cf 0x180c5c744cd8826 0xc1450386c30b7e) (w 0x178e34086850606 0x10ee22d80330875 0x116e34d86bb17b9 0x1aee0e782db078d)) (q (w 0x1b0c64f86490f36 0x223c1f283eb08b6 0x116e2d685e70aa2 0xc523cdc08b1081) (w 0x20ce15a82b9157a 0x112a503c5590f36 0x2fb25eec1491746 0xed40bc817d00d2))))) (q (q (q (q (w 0x280c1a8827904e2 0x55a1dac0cd0292 0x12440794bed834e 0xfec2e24c75891a) (w 0x268464d8ab09903 0x18aa64dc69306f6 0xd643e6462b88a6 0x267c4c747db8fb6)) (q (w 0x11cc37f499f862e 0x11ce32787730f4a 0x1b1c2c682bf0b96 0x1a7418a88390976) (w 0x2ac4340867f0d36 0x2ac264ec55506f6 0x1fbc3f386930aaa 0x32be1b283c2995b))) (q (q (w 0x2fb41a84cb1838e 0x124c27d4bed8696 0x71c1b083c289f7 0x2eee1708bba9967) (w 0x25b265ac0950fb9 0xb844b1496d8bda 0x49e09382cf0802 0x2a7c5b1869b1475)) (q (w 0x1c8c079807300e2 0x1c637e86f70de2 0x19401a812711c9 0x3182093c21f0092) (w 0x1c4406482bf003e 0x3cc38f87230e2e 0xafc38842cf814a 0x19fc63a86c30e46)))) (q (q (q (w 0x178a167c2cf094a 0xb863f187eb0bda 0x144c14c829115f5 0xf9c1f285bb1226) (w 0x1f8c3f582e10bda 0x154418186850f92 0x1b0c15f89090ab2 0xdec18d83170d02)) (q (w 0x2942534401821e 0x84410980710922 0x1f8c3f583e512da 0xdec08784010f92) (w 0x136c200c68b096a 0x172c18a45e3996a 0x251464286c71212 0x1f9c38fc37b0aaa))) (q (q (w 0x178c4b1c4e50836 0xed400745e3996a 0x245437f43b5854a 0xf9c51c8a3b0856) (w 0x1b0c0fd82bf1226 0x1a7c5f183891562 0xf9e2f683e506f6 0x34c4728123024d)) (q (w 0xf9c3ef83b50092 0x1fac1f2896d041e 0x178c04a810f0d16 0x1f8c25a8cb506f6) (w 0x281c2c7412789b6 0x71c28b8883078e 0x178c14381270f76 0x32d44b18cb506f6))))))))) (q (q (q (q (q (q (q (q (w 0x163a093c7e50fc2 0x73c1e383e78116 0xf1c54282de8bc7 0x239651d874f180e) (w 0x73c20582bf112d 0x1c7c41c8c850d8e 0x1c7e1bd8555193a 0x1e6a44bc2b50f35)) (q (w 0x1e6e1e3858f0572 0x31124b1c55918f9 0xc0c25284a307da 0xb3c18b496d8d0e) (w 0x25b465042cf862a 0x43c4b182cf060a 0xdec3e486bb1966 0x13343f64a07896a))) (q (q (w 0x242464f854d099b 0x223a5b1c37b0d02 0x1c41f68c458426 0x1f2445b87ed045a) (w 0x325a038c0df096a 0x25d2630c5ad045e 0xf8463087ed0bee 0x29424880eb094e)) (q (w 0x2d8c18a831700e2 0x281c289868b0fd6 0x1f2435d810f0802 0x1c7c571407186f6) (w 0x163a075c37b0aaa 0xb3c0e383c7112e 0xdec2f18963062a 0x25b40e3879a8803)))) (q (q (q (w 0x100434083050d86 0xdec4b1868b0fd6 0x2674558471f850e 0x156447248978d36) (w 0xafc472499d80e6 0x116c26648e58d8e 0xf943f188e50a9a 0x40528215094e)) (q (w 0x26740798c75000a 0x225c51d87250e7a 0xdec18a831701be 0x1d641b540018fce) (w 0x160c1da83c30022 0xc1418089090fbe 0x1a2c3f580010606 0xa1c38f85170f76))) (q (q (w 0x43c07587e700e2 0xdec09386a5012a 0x32cc2004001996a 0x3ac4b185e3059e) (w 0x17b44f0407186f6 0x49e2f3896481d7 0xb3e0a685330a05 0x1f821dac6490c1d)) (q (w 0x1faa000c7e50002 0x25b41f080490ffe 0x31bc15284a3001e 0x1c45648687060a) (w 0x1fbc3dd85150e92 0x1f746568c2d021e 0x2a943f740718fc2 0x25403887e10803))))) (q (q (q (q (w 0x1a34000c7e50002 0x1336551844a80e3 0x135438fccad0fb9 0x244c10b85ba8eb3) (w 0x1a14181830505c2 0x2ac42a8899f0d86 0xf841fc87e30bda 0x19434780350fd6)) (q (w 0x3c0088049043e 0x2b2463f8c47054a 0x1eec06a869306c6 0x326c3f7837b1222) (w 0x1c43ac87ef0fba 0x25438f80950002 0x17b4489400180e2 0x1fa400087e080e3))) (q (q (w 0x86411c825c8003 0x268c3b5840e812b 0x600087f0842f 0x2b3458b8bfd15f5) (w 0x2b345fc8afa85c3 0x1a742a886c48e3f 0x1e6e3cd86c28eb3 0x2f4a3ffc3eb0951)) (q (w 0x9e415448978a66 0xdc12e46358c6a 0x215e42b890091cb 0x2ff24b2cb1d022d) (w 0x1c1c3bf496d962e 0x298c21084770082 0x12a42c78119010a 0x267e3238674933b)))) (q (q (q (w 0x30ea503c2bd0b9d 0x2b8e37f8a2d0efe 0x1ada5b1c0010f5d 0x2fe62a28bd38c7a) (w 0x28f25fec0eb1941 0x16c42d780c5017a 0xf942f685bf1296 0x1fa45fe868b0fd6)) (q (w 0x1f741148bfe9297 0x104c43b85df11f6 0x1b1c301862a947b 0x246c22d82930b1a) (w 0x25ca22dc3c314ca 0x25143f38a3d184e 0x1a2c3f5845b0fda 0x17fc3f486a5078e))) (q (q (w 0x18bc4bd445b8fc6 0x19d4166865e928b 0x251422588770c7a 0x163c2aa846f0fce) (w 0x23fc49185ff0b16 0xcac03f88ce928b 0x44c08c80df10d6 0x1fb444784a107da)) (q (w 0x128647f87e310ee 0x3c237804d0879 0x3214641858d0812 0x1f9c273810b0aaa) (w 0x251434587eb0942 0x280c1a5834d029a 0xdfc1be87dd0fbe 0x116c1b6837b06ea)))))) (q (q (q (q (q (w 0x44a587e30bfe 0x116e3f48b63039a 0x464250c0171339 0x30c43bc517112a) (w 0x2d8c0e6845b0f76 0x1d6c3bd445b8fd2 0x1a7c34d869d06d6 0xdac533884086d7)) (q (w 0x19fc560836a9297 0xd1e132834692f7 0x128608c84a10951 0x96251ec3750785) (w 0x149c4b84a679246 0x2b0633f84a68a4f 0x11a422e82cd10b9 0x258c3cd445d93e6))) (q (q (w 0x1f8c07587ea8f37 0xbc433d85ff0bf6 0x30b430c858f08de 0x73434985151412) (w 0x216a4f9c7af0fde 0x18843544b6386c6 0x2ffe30d86a897fb 0x422d86eb13e5)) (q (w 0x27ce08284c888b7 0x3262613c63b0cf5 0x126c22d4225844a 0x1e6a22dc6b90772) (w 0x289c2544b6396c6 0x24dc5dc844a944f 0xb42014c3b93ae 0x30b461d87ba988f)))) (q (q (q (w 0xdb41ba87df154a 0x2d8c352845b041e 0x1a4c28a87af039a 0x2d8e35c83b90002) (w 0x1e6a616c1cd1339 0x15644a54c3b92e2 0x145c289836b0d8a 0xf1c08c89151876)) (q (w 0x25ec2c7494b839a 0xa341e3479b8f36 0x252c4bdc1cd10b6 0x112a4a5c1cd0786) (w 0x30ee0a689011882 0x59c44a801b1859 0x6e0e680c30a2e 0x30b61a689d71875))) (q (q (w 0x291437982111941 0x1ae44a287e31726 0xd340a6834b039a 0xdec3ee8c2d0f92) (w 0x83c1b683750fbe 0x1a224a2c0c5017a 0x1bcc00383090f82 0x1a2c3f582111526)) (q (w 0x3144a28513093a 0x1f240e68a65017a 0x4d400d87bb185a 0x1f7400087af069a) (w 0xdb41ba87df06f6 0x116c1078b630fde 0x972003c6b90772 0x1f417482c90bfe))))) (q (q (q (q (w 0x32943f1886b00fe 0x1a2c3f582111232 0x44c08c8037002a 0x23fc61687c9000e) (w 0xd2c09a801b0f76 0xdfc3ef87dd069a 0xdb41ba837b06fa 0x2d8c3f7845b041e)) (q (w 0xee400087af039a 0xdac34440078d72 0x144c24e81fd03fe 0x2f4062879b0e76) (w 0xf0c4bd894b0186 0x2d8c3d78007039a 0x1ae41dc800108b6 0x2f8c52b86c2800f))) (q (q (w 0x7fe0e4870c8037 0x174a003c0070fd1 0x30542f5840b0d7e 0x102c35f8ade85d3) (w 0x278a184cc150bd6 0x123460e436b8386 0x12762ff889088b7 0x174e28f83eb0945)) (q (w 0x31223cdc6191235 0x21b4096813301fa 0x13c09947c189c6 0x21b407f813090d7) (w 0x97c13182c31246 0xb0e2ff805509c6 0x1f2448c4190939 0x23fe2ff892316be)))) (q (q (q (w 0x40e0818143016d 0x248c47f823b04b5 0x14f45ee41438bfe 0x52400749198a5e) (w 0xa940c1817d00ca 0x252e41f817e928b 0x1cba4bdc2010465 0x7ac46f4a57831a)) (q (w 0x2d8e02180a096bf 0x190e29d86430d6d 0x112a0ffc1b703fd 0x8ca616cbab00d2) (w 0x16c45f387810e7e 0x12fa5f3c5bb1532 0x1234074831b12b6 0x2ff628e8bfc92b7))) (q (q (w 0x30ee4a2853d0895 0x1a6c34e867f0a4d 0x275c6398c3a8a4f 0x1f240f38bb911ee) (w 0x2bca61dc7af0f76 0x37c4d14c418392 0x1eb44a187d298c3 0xae44b688428f5b)) (q (w 0x1b0c1e083c30abe 0x143428e8693131e 0xae450d48439342 0x1c2bf88430782) (w 0xba2421c6930d86 0x44a184c309183e 0xc5a50dc1bf0186 0x41c03e4c1f956a))))))) (q (q (q (q (q (q (w 0x320e09a834c98fb 0x27a262bc46518ad 0x14c65449e983de 0x32663708bc2992f) (w 0x149a4bac4db12e9 0x1dc0b745278d26 0xb861b182e082df 0x25d24b6c36312d9)) (q (w 0x17b460045f78bee 0x5be222816e92eb 0x295a4b6c2d912d9 0x295e1e183c1010e) (w 0xc5a551c0b91545 0x64e0c9818f1212 0x62452c8681062d 0x300626b84168313))) (q (q (w 0xd1a55ecabd12d5 0x143c0a04347826a 0x63c0558bb48283 0x326e11f832a976b) (w 0x205a64ec6210b75 0x2faa40bc5eb0bce 0x18fc6054beb809e 0x116c35f85cc993f)) (q (w 0x1bdc64a4ca58816 0x1afc2ea83208def 0x102c4d1845b01be 0x258444845d586da) (w 0x138c19880551286 0x22f416184189123 0x138c02a849d0662 0x22f6019800e8587)))) (q (q (q (w 0x234a64ac1df1671 0x230a654c5ff1246 0x253c18d4cad8bfe 0x29ea4a7c0e9157a) (w 0x12ea53dc47d0c82 0x12f265ac4f10926 0x1afc2e74cb78926 0x2c2e585896a9973)) (q (w 0x241265dcc570965 0x19ea5f2c69f17ca 0x3a45854cbd8c82 0x32fe114831a9617) (w 0x11e6385877d08f1 0x1dea4a5c0691295 0x1424660c6270c3e 0x11642788a9a9987))) (q (q (w 0x171222cc9171342 0x21fc2814a9b8c72 0xc044b54cc5899e 0x33263098350998f) (w 0x2b6a665c03d0851 0x14743144adb8aaa 0x18d61078634999b 0xc5c117822d12dd)) (q (w 0x2cc440c496f862a 0x1fba40cc5e70bda 0x31cc4a24b3196da 0x1f243dd81e7054a) (w 0xa1c63d87ef06ca 0xdb44484ccf98fe 0x400387b299a3 0x1f22669c6b90772))))) (q (q (q (q (w 0x16b46524cd5945e 0x250c4b087e70fda 0x20643f1836d0662 0x2f34515481986da) (w 0x14fc6058bb9194b 0x236266bc7bb0dca 0x334440c48d98dca 0x1f743f58cd30f5e)) (q (w 0x2eda40cc7e506f6 0x1f04024821f00ca 0xcc4639800f0746 0xa9461d853d1232) (w 0x210c63f8363199e 0x206466987ef0f76 0x74a3e0c4010f5e 0x29640e9c2df0e62))) (q (q (w 0xf041e182b9010e 0x31ec42147318d86 0xae452b48438fde 0x20643e0884294af) (w 0x25441488ba48f83 0x57c0b184a89087 0x254a0afc3c1078e 0x5861f2894902c2)) (q (w 0x31a423c80c714c5 0x322438a8705084a 0xf942f6884305b2 0x1b0a0b1c1b50386) (w 0x4b415c80b91582 0x58c26c81011082 0x70c0da81610fce 0xf94198857f0362)))) (q (q (q (w 0x2e9431a844a8e2b 0x1f243f6853b0a5a 0xd5c1b0899719aa 0x57c16b87150786) (w 0x89a38ac6e507ca 0x325455f8ca90066 0x17fc02a82c31186 0x1c543f184e30906)) (q (w 0x2fac3ef42278662 0x1fb434f823f18a6 0x2604421818514b2 0xb0e19883c10786) (w 0x18f42258aa3168d 0xd5435b8bcd0c32 0x1f242f683e50586 0x14fc46c8a2f0fc6))) (q (q (w 0x15fc11387bb03ce 0x1f0440c8cd30dca 0x2a22113c7eb0f5e 0x89c3ee42c38a1a) (w 0x6d441988408e2b 0x6d61e083c30386 0xf020e1c3650fdd 0x1a4c4c786c314ae)) (q (w 0x296415c81d28f83 0x1f020e9c0870d86 0x289a3e0c7ef0afe 0x25445d282c30d4e) (w 0xbc43e448c387ca 0x8a4107825d11b3 0x10241f085d1111e 0x17fc02a849d157e)))))) (q (q (q (q (q (w 0x192446187e309c6 0x1a4c5fe83630b5a 0x14f45d6844a9187 0x1f2466787ed0a5e) (w 0x230c4cbcc7b0f76 0x1f041b186930d86 0x179c1b189969187 0x10043f787c11186)) (q (w 0x100640c87af19a6 0x5861e1816102c5 0x6c446b852d1379 0x58e1e083c305ae) (w 0x5861f2816102bd 0x58e24186e502c5 0x1f063f684130fcd 0x5843f185ff02c5))) (q (q (w 0x20643d78cd30afe 0x1c5440c81b50802 0x12a431a849e82c3 0xf940af82d70946) (w 0x120c656415f8bda 0x14b4225815f0fc6 0x1f2466a86430a0a 0x5841b083570dca)) (q (w 0x57e200881919a6 0x15fc1e181891301 0x57c38a881919a6 0x1a044c6872e82c3) (w 0xf0c04381d30312 0x334c2bf81610782 0x5860af87151032 0x5340b1cba91755)))) (q (q (q (w 0x2f3431e8cd70896 0x1eec1aa853f1816 0x6d61dc82870dca 0x1b943dd8c9f0f91) (w 0x57c0b081b503a7 0x89c66986b90802 0x2a6a0afc7e50fd6 0x267c360416187ea)) (q (w 0x89e345815e836b 0xba43a282050461 0x1f8c3f68cc10baa 0x268428689170fce) (w 0x22444b0837d06f6 0x1f741b683311286 0xba61bd87af19a6 0x20bc40d83091069))) (q (q (w 0xcc44a1889112c2 0x1752184c36d0ff2 0x1f443ec86290c0a 0x232c02789c08803) (w 0x10043d645d58662 0x143428e89170baa 0xcc44b085b71342 0x10061b6889106da)) (q (w 0xd4c3a6856f02ad 0x3415284490a96 0x90c32f841910c6 0x226416885d710da) (w 0x120c02a8675093a 0xbc431d85fb09c6 0xabc032840282af 0x55c55287bd126e))))) (q (q (q (q (w 0x18ec11082f113d6 0x17ec35c84010f96 0xc24174836d02be 0x55e66987af06f6) (w 0x55c3f985d50f99 0xdd41bd830905d2 0x57c3d78cd306da 0xb6452c872e82af)) (q (w 0x2a941e083c305b6 0x55c669857f0d26 0x2a9439842e98fde 0x55c669857f0d26) (w 0x55e11387ef05d2 0x27ac113c465188d 0x18ec11082f1055e 0x23ca174cc7f0bf6))) (q (q (w 0x58a184c7db06c6 0x52448c8bb910ae 0xfec1fa800f17ba 0xa9431d85f913d6) (w 0x24645af894482c7 0x58c3dd43538292 0x31fc0e182e90442 0x126c1dc868b18f6)) (q (w 0x5fa0b1c0070d72 0x52441f8919185a 0xcc156800f04e2 0x14f453d893700d2) (w 0x15344eb8bb90896 0xbc436186c106da 0x126c34843fb854a 0x2e4636416382c6)))) (q (q (q (w 0xb2c362883f0a4e 0x5345d583510a9a 0x18f466b844b06da 0x1b9429f8c0b179a) (w 0x58c003857f0f76 0x10063728a2e82c7 0x31ec1aa828703a5 0x185a0b1c00702c6)) (q (w 0x25c413c834b1372 0x190c282852d0896 0x1f24372863f19aa 0xd8406183570386) (w 0x8320b1c00702c6 0x14fc2004235846a 0x149c3c386c48803 0xdf40418840893b))) (q (q (w 0x149e1e4811906fe 0x58c0df80c30786 0x1c14381d30a97 0x18a61bd87dc8bab) (w 0x1a2c3f5891b0fd9 0x30c0b28295051e 0x1c9c0a0895c852b 0xa54055870d176a)) (q (w 0xdf404186291936 0x37c1b6837b06fe 0x152c1e183c90232 0x58c0df80c31436) (w 0xdb466b40ab866e 0x13320a0c0ab000e 0x302c05c8bcd0c7a 0x15fc3dd849d0a7e)))))))) (q (q (q (q (q (q (q (w 0x1f2416c86e50d4a 0xf0c04381b1036e 0x175405581410782 0x242a055c163000e) (w 0x1f7a0a0c30704d2 0x303a134c0ab12ae 0x21c15c849d0282 0xf041e186c303a6)) (q (w 0x1f7c1ba869f14ba 0x15fc35280ab04d2 0x149a055c163000e 0x2a4c2df41d382c6) (w 0x2f241a9800e84d3 0x2e43dd87c9054a 0x1c1e481d305ae 0x74e0b189170c32))) (q (q (w 0x1eea14ac9450f91 0x221430187c907f6 0xdfc00381d30392 0x1474286869306fa) (w 0x58c48b86191342 0x14344b683c8800f 0x31040b189a10a3a 0x143428e8007162e)) (q (w 0x1e1bf81631342 0x1c0e9c0ab0fdd 0x2212003c1d3154a 0x143428e82b90c06) (w 0x1a4c4d089170d86 0x6dc1e08087060f 0x1fbc0b180070786 0xdd43ef40078156)))) (q (q (q (w 0xc1c0e94007800e 0xf041e18087036e 0x269a003c163000e 0x1be2055c51d07d6) (w 0x1ac44d3869508ae 0x284a0b1c6330d5a 0x188435841d38a9a 0x2d240558884860f)) (q (w 0x58c3ae40ab8c66 0x81418c4353871e 0xe3e31386b0840b 0x140444443fb8a3a) (w 0x133649189ca893b 0x269c04586951605 0x163c53886330d5a 0x22a2286c1cd0a2a))) (q (q (w 0x1b7c36986d10ae2 0x145400383528a4f 0xd4c0cc8b0c86a7 0xd4e0e68a71056e) (w 0x21622a5c0610999 0x13a22eac83f0a7a 0x20fc0308a1f099a 0x1b4c2b888ed0a4e)) (q (w 0x11f436f86d10cb6 0x2ae05587ea8c6b 0x81655a82050d11 0x1c560748a25121d) (w 0xdb436f88ed0fce 0x14343f4472f8fba 0x1cbc3ee837706f2 0x19843348bc88a1b))))) (q (q (q (q (w 0x153463f86d30dae 0x3c39787e9161a 0x31fc3dd82a51406 0x14341de83651592) (w 0x2872286c6a506da 0x2ac3e4863b0bf2 0x1fc16b82b712da 0x152c3dd46618c66)) (q (w 0x19841e4887b0362 0x654205844d0fc6 0x2b9448787ed0896 0x1f9c2a686570caa) (w 0x1b4c36880770912 0x1b7c2938b5b11da 0xa84050419586da 0x2514018802308da))) (q (q (w 0x112c007853d08fe 0x17c5018bb9107e 0x23d448089d7054a 0x2b2463f87950f76) (w 0xdb40ca86a506ca 0x62c53440238a1a 0xa860cc8ca6832b 0x1204320816f10a9)) (q (w 0x52422582f7001e 0x275c48082a5029a 0x31fc3ca834d0f76 0xdb43ef835306ca) (w 0x1fa4286830b0d4a 0x8c3f48c8d0046 0x120417b8cbc8047 0x6560ca892a82df)))) (q (q (q (w 0x8e00380230fe1 0xd4e36f88ed0fcd 0x163423b842317a9 0x1e4c3be861d0aca) (w 0x1c4438588851082 0xf2408c8a510106 0x1ffa211c1cd000e 0x1fa465084230a26)) (q (w 0xde41bb80230fde 0x108e1b683530fba 0x1954286cbf90895 0x1b4c36885730a97) (w 0x30c3f787bb0db2 0xdb401187e70846 0xf2415b81948847 0x1b640e68c2f00fe))) (q (q (w 0x8c18587ef0fd2 0x152c3684195800e 0x1fbc3dd86d91772 0x8c1b681950186) (w 0x5a20cac7e70fbe 0x65421141698a2e 0xb3a0cac36d06a6 0x8c3f742cf8ae6)) (q (w 0x1f2442187ea8047 0x11dc2828a2f0d16 0x11341e4858d0b16 0x195437f844b0efe) (w 0x1fb403f854d0ae6 0x22ec61786d30da2 0x1f741b983710db2 0x23bc3f481cd06de)))))) (q (q (q (q (q (w 0x1f9c011819506da 0xd4e36d8714832b 0x243c2a686d90da5 0x65401180e906da) (w 0x195431a844a86e3 0x14fc36d86d116b6 0x92c50e44238936 0x18f4192832b04a2)) (q (w 0x37c29386550896 0x1b4c368854d097a 0x12341b686db16b6 0x65401183710fba) (w 0x1fb422d87e28497 0x944127823f087a 0x102423783250656 0x243c572858d01be))) (q (q (w 0x1f741b686d30a9a 0x1fa427381cd0db2 0x12d401183710496 0x65624d810f032a) (w 0x163c2b280851431 0x92e08c8a511106 0x162c225850517a5 0x1b4c368854d0c2a)) (q (w 0xef45dc82518db2 0xd2c3f388ef0fd2 0x6541b783718fbe 0x92a23bc02306da) (w 0x11dc3dd80c30a2e 0x1fa41de837706f2 0x8c00387e711de 0x652125c36d032a)))) (q (q (q (w 0xdc6011836d06e2 0x279223bc8bb0fd9 0x18fc17b86d100f2 0xcdc1aa86d9185e) (w 0x65401187e706e2 0x92e12587dd06da 0x1b6466a89d504a1 0x1eec3ef83610696)) (q (w 0x6541de824b15e2 0x8c3f388ef0fd2 0x43c211424b86da 0x94217bc02306da) (w 0x2ee41a587e9077a 0xdb40ca802305ee 0x1fac2d6847685ef 0xcf419c86890d16))) (q (q (w 0x6541b682f70fbe 0xbde125848d0046 0x1fa428286db19a9 0x12340118a3f12ba) (w 0x1eec1b080c30496 0x28ba011c19505ee 0x1c3f841958db2 0x2572011c0230497)) (q (w 0x18cc4b642f78186 0x1954225433987f6 0xdc629e8a74867b 0x112a211c02310b5) (w 0xad450c44778a06 0x3a4509831b0ac6 0x29cc27485a48a97 0x19862ff88488c6b))))) (q (q (q (q (w 0x69c1b88b830895 0x195432d83b1107e 0x23b42b683b91642 0xce442046698dbe) (w 0xf0c1e081b70392 0x1fc02046d78046 0x1cc601183c28e5f 0x15b4611833d1641)) (q (w 0x1cc40d883710cd2 0xdc63dd86df0ada 0x6dc0e4854b0fb9 0x1f9c1e183c10c66) (w 0x15fc011800706e2 0x152e21187e886e3 0x3334355437186e2 0x19f42d685b30d5a))) (q (q (w 0x2ccc36b46698c66 0x17c02380a08e9b 0xa944808a03001e 0x1eec34c87df074e) (w 0x2ccc05540478f92 0x186433d85e50bf2 0xce433480470d56 0x6c40db81c905ae)) (q (w 0x8c3f683c30782 0x2ae36f8a04808f 0x33123aec1a10761 0x3004264477d8ae6) (w 0x1e1e0df87308eff 0x10c62678431082d 0x149a3bfc77f099d 0x121c48f47ad9362)))) (q (q (q (w 0x179c3a683c08f7b 0x22c4439474d8b5a 0x1cc40d888590a0a 0x15b454a8c7d0f0e) (w 0x23b41d38b210cb6 0x15b461c877f0dbe 0x1d36011874c8f97 0x1e1c1b887cb0a95)) (q (w 0x20fc29f88588f97 0x1f43f78a1b0f76 0x1dfc32d81ab01be 0x1b7c61c8b210da6) (w 0x1dfe2a587cb0ada 0x1f2e03e88f11079 0x191c25e8a490b9d 0x1f3636986d10a9a))) (q (q (w 0x1fba1b8c78706e1 0x2c8c31a47d19942 0x284c2a6895d0a0a 0x3a436f849b021e) (w 0x23c439781168fb3 0x8bc381880703fe 0xc6c60f8b090602 0x7fe074802312d6)) (q (w 0x20d432b8a4d0d9d 0x1c543ec80c503fe 0x1b7c24687f901d2 0x1f7c4c988f083ff) (w 0x2c2418082290fc6 0x1c56074896b0636 0x1fb432b8a4d1885 0x1f7407483530e2a))))))) (q (q (q (q (q (q (w 0xee408781ff066a 0x7fe3f3848d0046 0xd4e2a5877f06e2 0x13a21b8c77f0fcd) (w 0x257428285ab008e 0x1534244890f0222 0x126c08786d30a4e 0x1cc40d8878706a6)) (q (w 0x1b7c3e883710efe 0x12243d640478b8e 0x1b5c59985e50cf2 0x141433486350d9a) (w 0x126c087895d0672 0x1dfc39881b70362 0x1b7c01183c105ae 0x14140b1433986a6))) (q (q (w 0x15342b186350f26 0x11a0b1c6330936 0x58c48781110672 0x108c0d881b70dbe) (w 0x1cc408780070efe 0x1eb2023c3710fa2 0x1fb461a84e9143e 0x10244ae8505008e)) (q (w 0x58c4878ae50222 0x1c24d810f0dbe 0x6dc0d8842306a6 0x1dfc1b887d10e62) (w 0x28d43ba40478a96 0x44453089490e9a 0x2d240b1890f15ca 0x1cc40d881b70c66)))) (q (q (q (w 0x108c2468007021e 0x18d4366866082c7 0x2adc54087828673 0xefc0738b330dfe) (w 0x16b424680230226 0x149c0d883388a4f 0x1f8c3ef87ad00fe 0x22744a4850507da)) (q (w 0x1dfc24d810f12ba 0x179c2d687cd074e 0xdc436f848d008e 0x7ec447433986a6) (w 0x1e0432883eb0b9e 0x1e0c3d286a10d46 0x39c55b86ff0e1a 0x149e2d685e7091a))) (q (q (w 0x2a5431a85d510e1 0xefa2a5c83f0dbe 0x44608885271666 0x1eb403f854b149a) (w 0x126c08788070f8e 0x1dfc0b18023000e 0x16b43e683a7075a 0xd4c36f848d0bce)) (q (w 0x243a1dfc0c50186 0x1fc31a854d0222 0x1eec3d6853f107e 0x30c06283bf0fbe) (w 0x1f341d683a70672 0x126c08785e70b5a 0xd4c3bf8023000e 0x1b7c0238371091a))))) (q (q (q (q (w 0x102461a87e28223 0x1b3c2a68ae51292 0x30d219cc6df0cae 0x20fc50f84e91656) (w 0x1fbc3dd87ad0a7e 0x15341d683390186 0x1fb432b86cf0da2 0x43c36f81630222)) (q (w 0xdc41a9877f0936 0x92c21187e9008e 0x11410f8034808f 0x2f741d4894a808b) (w 0x4460a489191406 0x118c3c7816b0089 0x1f41778bc908be 0x9e4225814500ca))) (q (q (w 0x2ee41a6800f04e2 0x58e1528a030696 0x5f20b5c86900f9 0x112a125c181011e) (w 0x1e3c510861308fe 0x87c03282ef10aa 0xbbc478816285df 0x19410f8bbb107e)) (q (w 0x4461528111001e 0xb7a177c5150941 0xc6c60f82b50e96 0x283c2fa824285bf) (w 0x37c47c800f16fa 0xbbc05c80c505be 0xcd43ee807f169e 0x43c1d483a711e2)))) (q (q (q (w 0xa9414380230772 0x1fbc0e6804718fe 0x1fa40238c7f02c6 0xb7e2b48c2282c7) (w 0x58c0238c7f0222 0x1eea088c04718f6 0x1fbc023816386ca 0xb7c65241118222)) (q (w 0xb7e36c853f1816 0x17d44ad87c11869 0x246c4ba87ed0fc6 0x1f243e8828d0526) (w 0x8c1e381110d4a 0x2a52011c7dd008e 0x1fa4225858b0a9a 0x28bc28285450a66))) (q (q (w 0x8c36c840105df 0xb7c3f440238222 0xce608881cd05bf 0xd843dd40238046) (w 0xcf21b8c7c906a7 0x7fc66a8b210a5a 0x1b6c32183530d4a 0x11c088802306e2)) (q (w 0x30c25087e883ff 0x18fc35b85050f76 0x8c1b881110db2 0x1eea0ffc1ff008e) (w 0x8e01181ff037e 0x4443ca825105bd 0x7fe01183a71772 0x1ea405a8c0902dd)))))) (q (q (q (q (q (w 0x14040d4849d00fa 0xe9c1a686d90da6 0x2d6c3d4416f91ea 0xdc20d4c6db0c86) (w 0x8c02381ff02de 0x7fe19c816f8222 0x7fc3e181a906e1 0x11c01183a702de)) (q (w 0x10041aa40238222 0xd5436c82ee82df 0x11c088802302de 0x7fe2bb8b1a8353) (w 0x6a40e6816f0fd1 0x4460118111008e 0x8c08883570f75 0x1e00387f1008e))) (q (q (w 0x96a011c4d11565 0x8fc57340478436 0x8841fb89ea8223 0x10243be416f8bfe) (w 0x94601e808c8353 0xf2416d83bb10b5 0x19ea16fc363039a 0x1c3f242ef8c72)) (q (w 0x2ac61c84168673 0x15b40118a950546 0xddc16c8ae88047 0x1a5c2b184bc8157) (w 0x13c425e42a38cfe 0x1ab43558cc10926 0x1c4437f87930546 0xddc1bc88408547)))) (q (q (q (w 0x45c1e483c30106 0xf0c1bc82a2867b 0x3a41e482db05b2 0xd4e2bf86b90fce) (w 0x1f9c07480ab0545 0x1ae41a981b70392 0x31fc3e487dd0afe 0x8e3f783390046)) (q (w 0xdb41dd8a251509 0x1fa20dbc85b14e2 0xd4e1e482db0776 0xd4e1a981cd0fd1) (w 0xd4e1a9885b0fd1 0x31fc1a981b70fa9 0x72464740238046 0x20a407482a2836f))) (q (q (w 0xd4e1bc8a7c8547 0x2ac0db82df0545 0x73419e41b786a6 0x6dc3e987d501d2) (w 0x1fbc01187dc836f 0xa8e5e286508047 0xeb62618b3b082d 0x8c36f82df0fd1)) (q (w 0xefe22a85ba85bf 0x132426784d30759 0xeec06f8a850a9a 0xf2442d833d06da) (w 0xb7c36f87d5039a 0xb7e63f83390046 0x31fc35c86df036d 0x8e3ee802305be))))) (q (q (q (q (w 0x6de20585eb0ba1 0x60f88c5b0001 0xf0415982891081 0x1a643558341030e) (w 0xb7e1ae88b28513 0x1f5a19cc6230d61 0x1fea19ecb49162e 0xc2440887cf06ba)) (q (w 0x66404588848613 0x2bbc2c784530d2a 0xadc28886b10d5a 0x7341b2851b14e2) (w 0x2a40538688875b 0x44c08b80130196 0xeee2fd8c268027 0x28da1fbc2371625))) (q (q (w 0x100625e84bb01de 0xe1c1a082bb0d85 0x108e13f834a8577 0x26c222fc0c315a1) (w 0xf22231c3231326 0x1dd223fc1c706c2 0x280224ec6b10a32 0x11641e044a18726)) (q (w 0x1166349898f0d86 0x19e2261c37506b2 0x1a545ff4527890e 0x158e1b386b08a97) (w 0x2c2c56f8c4b0981 0x314511457781d2 0xf40e581168bab 0x18d634c86888c27)))) (q (q (q (w 0x2f92321c69f1519 0xd7c3dd4661870a 0xfcc22546d78fde 0x6405286f28db7) (w 0x2aec5c78c9c8033 0x229a38ac4950926 0x1cbe1ef83d703de 0x101a398c0fb0995)) (q (w 0x3202203c02d08ca 0x135441144658bfa 0x2bb42de474b80aa 0x15041f98b5c8e9b) (w 0x17ac20585768efb 0x1ab466186aa8aef 0x21c59a897a8eff 0xc541a08187056a))) (q (q (w 0xdbc1808bfb0786 0x32c20c3c69906b2 0x188c57c43ad875a 0xe6c44f478786c6) (w 0x1ab23c9c3df07b2 0x145c4b347ad86ce 0x1f0e34c8bca8f83 0x1dda3e3c2e707ad)) (q (w 0x1c2c37785650716 0x113c1f887610ed2 0x108404280e5002e 0x29444b8858b0f82) (w 0x30c08c8113112a 0xd7c4d044218a2e 0x6cc089444f8a42 0x18643cc41b381ca)))))))))) (q (q (q (w 0x163c0e586fe8ddf 0x156423987730a32 0x1da632787a50aa2 0x1aa23bbc69f110d) (w 0x1ac23d2c6970a12 0x8dc02347c18a2a 0x1f360248b6e808f 0x1f3e370891d1899)) (q (w 0x1cba2bcc8d50af1 0xbfc45347d38666 0x5ae453816a8fab 0x1f561ec87d507bd) (w 0xf7c1ec82f3114d 0x154199826285e7 0x316c09188a28faf 0x1f6604084288247))) (q (q (w 0x1b761ce86dd0da5 0x163a0abc00702ad 0x842dd47db8396 0x72c4b247f39236) (w 0x1ffe17d89e68ff3 0x105a403c83b0fd9 0x171c32f44178b8e 0x10662e384188cbf)) (q (w 0x1fb232bc6570fd9 0x177c3f645d98bb2 0x176e2ed87ec8bbf 0x90a2eec5dd0fd9) (w 0x2438b8e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144009973669503121),(3,5704785945),(9,683379777538968316343981645846),(12,1787947745307435021),(13,70126220505434772992385079),(17,77078318979195458072092697),(19,574470677118448055489593131141),(34,7231902881003271716997),(35,8560320675683251912867),(37,8449514104402369257605),(44,22971287808256118655918084),(56,499958389288804420),(58,222654191878160),(74,8560329678483788947592),(75,1044936279761125521),(77,12819243169),(85,562985691240587309),(89,382836206641291283),(104,117108861280405),(110,100616455266454),(117,454914145604149284),(122,84023517546409379762479112),(123,959369535638675603),(129,824246153520513171),(133,117658147291287),(134,117659959255191),(136,140203236311223),(145,977387234293719193),(146,55314001523069623900758089),(147,60480052568134),(160,4685752250888431706147),(161,905324692453490846),(171,954832945695694908),(172,119859250946199),(175,1026937271796375576),(176,1044961021390299300),(177,85770296107069),(180,29319587342380859885043732),(181,869297544097931408),(183,125908377215149),(195,563006032876888119),(196,571991241227771935),(201,571991241227755547),(202,140204712886445),(206,97318457319579),(212,77077138554231570199412807),(217,247715023881969684),(218,71335183583358810579746910),(219,463924643527991334),(225,138542827675677),(233,1004350551364132889),(234,29016581061176261829951504),(255,1148538865956675741),(258,118781463152016709908611076),(267,14462706768784740909078),(270,1058471818326024355),(274,1031419433027993733),(275,116561655931021),(282,96218677280931),(289,819750800901554279),(293,990878240020267153),(296,24181209833117721066348556),(308,257522056869060610790890029060),(309,36876296268389996135145517),(315,139102986444973),(322,128655344099495),(324,37781330218942910156914704),(330,8117409653533988519980),(336,47834259251231),(337,4649079464410648657936),(338,102815948365981),(349,4686022466866073976879),(353,68725584339012),(355,1148557006153908407),(359,9408979008708549238941),(367,68726255214637),(368,309514329593226966059486396461),(369,106114751766686),(370,11879686302),(372,9298190454025936707645),(374,1153027620231119021),(375,9445777926760882086064),(377,9445602263284059578528),(379,414379000178384921),(387,563005484933161020),(388,1135012671697289277),(404,7010591510957521100953),(412,563005484933021741),(414,1026915281429946428),(419,6309484598225279606834),(425,292766964819157017),(426,102266124640317),(427,102258943959069),(437,2576128491667288936085156784250909),(440,94568469504061),(449,1783460091014864912),(452,69825498406943),(455,563000536124063789),(470,563003284097572889),(474,38387896264766051968630826),(477,1153047412648313005),(479,3984965149814424313933),(499,436899744678412305),(507,6789226072975619637384),(509,562996687833366573),(512,252568180981081323446043262992),(515,125358554259597),(523,13423403111),(524,14362927207),(528,247617327481424526622398324761),(529,129205368479907),(536,1049465171914449046),(541,574473094970082794893888233608),(545,222658218901580),(551,572025877857525789),(556,4686036000755103023164),(557,463922444504834121),(558,633896635371543598595803840685),(559,3579060210200169652249),(561,1148528418247598246),(562,1062975419631042693),(569,274854729019146898384798203934),(571,1053964373361000602),(572,3542139695506580029456),(575,436884901204434973),(588,14647120165776485146642),(590,119688268314313756066398268),(591,3837377677628765667349),(592,106115422871725),(604,31435871780660140518457367),(609,572025878998425659),(611,8191327264457341984921),(614,7674750846159809552524),(637,4501428942933745917978),(645,572010485097168925),(646,1153060608533020829),(648,68725584134173),(658,32040076413534074370097180),(659,9445804950007443751057),(677,68726658211932),(679,32040113316027771239383056),(686,119687567279481713177509904),(689,563009333223596061),(699,77380660758732454326886425),(700,9445881501854723326096),(745,454910297112158237),(746,414377899861417989),(748,130857454583910),(749,130857454321766),(750,1071984267951915110),(751,127556637737062),(752,1071983719337238694),(753,436899745752399889),(759,1040457422434017446),(760,8523427186984063484040),(763,1040449724913057945),(771,20272937941218944043466908912402530327),(777,436889297707253777),(788,100064081485887),(789,4575283480919508918316),(793,68725584339004),(794,563003834994483250),(795,16980484196),(801,69826370822199),(811,17114718310),(814,1153061708111528111),(815,1144045712696524903),(816,972895725535322167),(820,4612149943620537385004),(861,436884902143959057),(875,138548934582331),(877,1053962173867958469),(878,1148557008100139191),(886,25390246441303525124358148),(887,130300651741276),(888,216056316706820),(889,218255339962372),(890,1697253593662491852804),(891,16321753078515690612342788),(892,220459195646028),(893,217706389553168),(894,224852409729028),(895,224853215133712),(898,3252489),(899,3350793),(900,1026942225304035460),(901,213858098855952),(902,215507366297616),(903,14757800630218742456338),(904,220455168622608),(905,15052948535398095282194),(906,20771337627079354755444987540480999428),(907,3219733),(908,3252501),(910,3350805),(911,262472608100382515613655293997),(912,3252503),(914,3350807),(915,3219739),(916,14610226646838981910546),(918,3350811),(919,9445602263284059603097),(920,972895730300821651),(921,3350817),(922,986391133604241540),(923,3252517),(924,3285285),(925,198178726851264516),(926,3350821),(928,3252519),(930,3350823),(931,3350827),(932,572025878663045180),(933,968391031363395737),(934,4612172464368527310884),(935,3350833),(936,3187015),(937,3219773),(940,69825498669118),(941,3350845),(942,7084410014100092207265),(943,9408884439162212049049),(945,3252549),(946,3285317),(948,2576175538225186152380106398875673),(950,3252551),(951,121504424362044),(952,968378385838825619),(953,4095654622005155168302),(954,217710416576588),(955,69825297080375),(956,3219805),(957,224307486343244),(958,959379434061930649),(959,15053106181177134776365),(960,216061149134924),(961,549494685379813411),(962,172883715272957970601425180759861584084996),(963,4612154448318535573549),(964,549497985189953586),(967,7674638256168252833925),(969,1153027619828457632),(970,140200283398314),(972,69827377856604),(973,130299040931876),(976,120409074008211),(978,68726725288027),(979,6789108968389319229585),(980,981896881705017517),(981,65289927187899670227787924),(982,563017029804990493),(990,1153051260469248145),(991,7010591510956984156304),(992,563009333559468092),(993,563003285439995949),(994,6789185531782209126533),(995,1153027620231119023),(997,1153061704890040464),(998,8560320675682781962373),(999,1148524020603740313),(1000,1015908),(1001,1153027620029726873),(1002,1153027620029792416),(1003,8560194579841018003609),(1004,3837283095438648680465),(1005,436899746758729745),(1017,3984965150914137309189),(1020,436900842579345425),(1022,7969898772230957154440),(1023,1153051262348558529),(1024,14462634679850527547410),(1025,2285845),(1026,76775201828336747751743524),(1027,828762948562387046),(1035,125357748199527),(1046,314468205850267247214774861862),(1049,571991241227903023),(1051,423386197889835030),(1052,436896996973273119),(1056,220701673461628944),(1057,3800484189480675581997),(1058,1153052362330136749),(1059,68726725025851),(1061,68726724984891),(1062,7859155249146639884435),(1063,9445602261634255102097),(1064,3911115109376611991556),(1065,436884901942714397),(1069,436884902144081945),(1070,71335257271255916770336908),(1071,108311895253074),(1072,1153027620231028896),(1073,126456052408487),(1074,563003286043754525),(1075,130306959974460),(1077,7969822190145161560209),(1079,68725181472797),(1082,9445777926758532939921),(1083,3579051173862111911956),(1084,131406605836410),(1085,292766964349378585),(1086,572010485164728352),(1087,100065961246871),(1088,436900847075991581),(1089,436900846606229533),(1090,3911115109377417396240),(1093,1153052362061512897),(1094,1153052362330144961),(1095,56631627382820),(1097,12416393280),(1098,436895897662758932),(1099,9335038892430503157900),(1100,8449514106052710547592),(1101,11878793260),(1103,12953460894),(1104,1044941228704391304),(1105,106115154436246),(1106,3837377677628564643910),(1107,106115691405456),(1109,101167352012950),(1110,8560081979953923776648),(1111,1153027619828400287),(1112,68725651243067),(1114,572025878931275821),(1115,1040450275608436886),(1116,1908808),(1118,108312969625746),(1119,1148519072331456662),(1120,572025879535296567),(1122,8560320675683251806344),(1123,105014837387408),(1124,12550619199),(1125,125906430828680),(1126,1044936280365121672),(1127,100616522416272),(1128,869297544769233046),(1129,1044936280432205960),(1130,140200686117008),(1132,1450028),(1133,842274297670394006),(1134,1148520721666203798),(1135,102815142985872),(1136,12550676639),(1137,572024229395619902),(1138,1044931881714614281),(1139,76773873937526454616309914),(1140,743153319124181090),(1141,563003285440069652),(1144,140200551866512),(1147,102816619536547),(1149,1040453574143320214),(1150,8560149538896942063752),(1151,905324691849511070),(1153,68725651243059),(1154,69822948237334),(1155,1153061707910348975),(1156,69825297104947),(1157,4685752250888431747114),(1158,468414498119122961),(1159,51682885672982),(1160,572025878662881309),(1161,499958389490360388),(1162,35738288791561),(1163,69827377856572),(1165,59380540940324),(1167,1153051260939215024),(1168,8560248627436069265541),(1169,1450142),(1170,9445872507302671352016),(1171,1992455546986249207812),(1172,122607426191521),(1173,38083487868852574695440400),(1174,106115422937242),(1175,4612172464368527048740),(1176,8523427187535362965650),(1177,968375087236694169),(1178,83015275585556),(1180,752158319288533062),(1181,104465954168995),(1182,55617081703874596701413527),(1183,1153051262549885121),(1184,104465886814358),(1185,118210252169369),(1186,8117409660681015500948),(1187,454914145604149268),(1188,454911396825079828),(1190,3726679198787327729684),(1191,574474000999981850562608422937),(1192,486445391383535689),(1193,50583374045252),(1194,292768064666312729),(1196,968375087236694163),(1198,50583374045204),(1199,436884902009765917),(1200,127006345199799),(1201,572010485164548127),(1204,463926292795432998),(1205,391847256133091353),(1206,37782252619199738525622302),(1207,31132127499067310207008772),(1209,1071984270166909129),(1211,828762947555868816),(1212,292766965087789088),(1214,3837359656632313847816),(1215,9445800448059164459184),(1216,237704134875028256363372576792),(1217,68725986779165),(1218,140203303690438),(1219,247711724743057416),(1220,83018967040070),(1221,8560194574893215695001),(1223,69827377741886),(1224,53332421566534),(1225,110513267982481),(1226,1892527),(1228,842269898952695948),(1229,131403183644834),(1230,29319845709387882234544132),(1232,69827377725500),(1233,47834460635158),(1234,67626139820100),(1235,563000536661000252),(1236,1153027619291398297),(1237,7674638256168789745804),(1238,463918596079820822),(1239,1153027619828269201),(1240,140200551833744),(1241,106115691372688),(1242,55617339989812977199136901),(1243,995415928669397190),(1244,131404458352762),(1245,131407546130650),(1247,104465954169007),(1249,1153049061915754607),(1250,1062976521021980845),(1251,860274950338150547),(1252,8560262142083443769353),(1254,9445881510651823202480),(1255,1153027619291398207),(1256,1153052360249286801),(1257,463042169349179571497212215443),(1259,129205368479917),(1260,1144019321196298385),(1261,127558718357677),(1262,19344510362924130330935312),(1263,122602056810576),(1264,3837377681477190885412),(1265,38387305910397901178519568),(1268,869278850789572753),(1269,1044961020786090148),(1270,869299193969508512),(1271,7969898764533436194964),(1272,9445881513400602067119),(1273,999917878961954963),(1274,7932969247590541803664),(1275,7121298996998213730457),(1276,118761685827679),(1277,36724304899071363174228330999664812177),(1278,53199119402182096639008866),(1279,127006143783075),(1281,104466155282579),(1283,4058752127208773902383),(1284,563017030879158357),(1285,1076417492459208742),(1286,572025879401341013),(1287,828757450333233285),(1288,8781690615065086386346),(1289,423386199433338905),(1290,563000536660934676),(1291,495453140528439334),(1300,50583239335955),(1301,139104127631578),(1302,38387305919409498479771664),(1304,3837377677628094578708),(1305,463926291855884326),(1307,3763460089245669244944),(1308,38387305919409498815537198),(1309,1837526928593756245),(1310,571992890830970912),(1311,436895898602283033),(1312,572010484829003835),(1313,3911115112128210075664),(1314,1783495275789672464),(1315,70126220505434775140098130),(1317,9445602261634725028000),(1319,1157531219388579990),(1320,53332421550100),(1321,954852741401976978),(1322,69825297129531),(1324,69827175915551),(1325,52232909922324),(1326,292766965087592473),(1327,409874299294556180),(1328,46734747738132),(1330,572010485097603104),(1331,828753601908424840),(1333,1765480877145907216),(1334,65134747899657533583067453200170876932),(1335,139104127500332),(1336,436884902009765913),(1339,122604070322238),(1340,32439284260889),(1343,2576128494387741050672339195822126),(1345,328780366661976081),(1346,53332622581777),(1347,1148524020201087126),(1349,38387896044061079367925786),(1351,4686022466316049661978),(1352,1071984270166646947),(1353,3726688208735562776580),(1354,140754603040990),(1355,3837386685926659637270),(1356,486447590608248900),(1358,549493036313624595),(1359,53332488216599),(1360,563017030140862524),(1363,549500184615862322),(1364,102262970490925),(1365,3984965149814021595204),(1366,572024230268117079),(1367,77380660763244851725328454),(1368,572024229194113079),(1370,216057726263300),(1372,1071986469256953937),(1373,3911101602428839280644),(1374,4685968438514153873433),(1377,38387305919409498479984711),(1378,128654404575399),(1379,8707854107422362206348),(1380,102262970523709),(1381,436884902144081951),(1382,436884902009823263),(1383,8707908163813372436644),(1385,140750441865373),(1386,572010485164728400),(1387,4058752127208774099017),(1388,109407715909654),(1389,4685909891718998056985),(1390,69826371108955),(1391,4058752127208035762198),(1392,4686026979260921790480),(1393,2576128492271936313337056757792784),(1394,51682885673030),(1396,562985691710357549),(1397,887268507200036962),(1399,563003286043729945),(1400,85766269542459),(1401,38387305887873854989656080),(1402,4612172464368527310916),(1403,127008962576557),(1405,262472608100382515613655294000),(1406,14610384323408374276156),(1407,968391031162069145),(1408,68725987041340),(1410,1769961385082691605),(1411,391843406298685448),(1413,391851654649405465),(1415,65289927250954462520598674),(1416,14462814860124271362078),(1418,8560226109437932765329),(1419,68726657876013),(1420,1153052360450842800),(1422,53332622319625),(1423,140754603008159),(1426,999917329072070854),(1427,869297544769233062),(1428,70125372288515545213755557),(1430,129208187412646),(1431,129208120172745),(1432,1134976931864256557),(1433,468430992672432175),(1434,162181052350480),(1435,7969822189595405746312),(1436,7969817686545936883848),(1438,140754468831325),(1439,64382716314359581811826824),(1440,7121271975400516665497),(1441,1040437629077037209),(1442,127005875183766),(1444,68726658211900),(1445,563009333223923732),(1446,1058442681066487971),(1447,684600474036846640),(1448,15369281682),(1449,572025878662840349),(1450,1026937276964839561),(1451,7969822190145161576581),(1452,1040432681274597526),(1454,8117526769666905841817),(1456,8560194574893215678617),(1457,62870636594534725597626501),(1458,17114341551),(1459,9445602263284059660464),(1460,8633945524040033935514),(1461,1067478470241067140),(1462,572025878931316781),(1464,1031434827935907973),(1465,572024229798092847),(1466,138550008324155),(1467,1031438677367636101),(1468,95668317429913),(1469,8560118009301302313093),(1470,1044936280230731909),(1471,1044936280432230533),(1472,140200082071727),(1474,1153061708312830135),(1475,69827377872990),(1476,1765480330611736622),(1477,101167352037535),(1478,572010484829044798),(1479,32040260867454665727688722),(1480,436900845800628241),(1481,436899746289295377),(1482,71939794175205103886893088),(1483,3726679198787327729689),(1484,102816686727343),(1485,8560190076241860485272),(1486,127008962560183),(1487,8560194579841554874513),(1488,9371846778646071795783),(1489,129205167038618),(1490,463926292661215268),(1491,1144036915731415198),(1493,999920078253678749),(1494,129208119943341),(1495,15906586797),(1496,314474552637028732027707572240),(1497,563005485268705340),(1500,120409275457693),(1502,9445804952205393264805),(1503,140750441873568),(1504,129205569806511),(1505,1153061705292906656),(1507,69827176415279),(1508,1062946280693801093),(1510,140754468823260),(1511,140750441922720),(1512,106115624272032),(1514,3984965149813551734804),(1515,486444290798067732),(1516,9445881513402414268592),(1517,1153052362061488304),(1518,8043699253277296402579),(1519,869297544165146778),(1520,572025878663061566),(1521,69822948237350),(1523,17946687566265440769844575520957063214),(1524,923333042776555660),(1526,981887534513750162),(1527,139103926198429),(1528,30239120105491),(1529,7084410011900531949695),(1530,90716957892709),(1531,14462540114705189806110),(1533,292766965087789104),(1534,563017030409297997),(1537,999917329072046233),(1538,4612140932572992053308),(1539,1842025578270933025),(1542,828762947891437715),(1544,572025878327173149),(1545,572025878662717469),(1546,55617339782617703566205001),(1547,572010484829167638),(1548,14757773576730912636932),(1549,563009332217085981),(1550,463922444504809545),(1552,53332622811168),(1554,1044950024864448657),(1556,866596112242180292797012377630),(1557,15053110669932885622814),(1560,9445872507302469804233),(1561,16980484314),(1563,83015275585544),(1566,1067410293070250052),(1567,3837341646082565283910),(1570,463926291520135173),(1572,905319193217540233),(1574,140200014717072),(1575,1044962120432017571),(1576,1153052362330144913),(1577,1040432681274556552),(1578,532372252379549026161985265815),(1579,125357748953229),(1580,105007723020320),(1581,106114550341785),(1582,9445795942808658911377),(1583,9445881510651353235601),(1584,83018967064646),(1585,954875284611965091),(1586,589330793883374830065117896774),(1587,1139539363418030237),(1588,79792941346134117385961476),(1589,128657693253789),(1591,968376734759198867),(1592,499933647189983279),(1593,89070979195029),(1594,10256772556582583205911),(1595,38387896255756103330775116),(1596,15503769783),(1597,138550947881021),(1598,968374536876777616),(1599,138550008356925),(1601,12752216091),(1602,572010484829167686),(1603,572010483352567839),(1605,563003285440004155),(1608,6899798442230055862412),(1609,314473646016451012196487979058),(1611,118760746303633),(1612,140200686059680),(1613,127006345191574),(1616,2072676),(1617,139093925765189),(1621,55617339782617703767531593),(1623,562985691710226461),(1624,563003284097843229),(1625,436884902143959069),(1626,51133398310982),(1627,51683154124822),(1628,38387232159456451948437542),(1629,68916889258320926084333709),(1631,91813382119446),(1632,1837537374759501869),(1635,391847256401567769),(1636,130307900006554),(1637,3837283095438648614929),(1642,140754468700204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475727,get4 s2475727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb240cc5c710c5 0x17d43f645f38be6 0x1d7e2e3875e8beb 0x1fb211fc23f0fd9) (w 0x19643f646538ca6 0x104e20987ec8cb3 0x1fb2120c2410fd9 0x175c3f642398472)) (q (w 0x8f611e87ec8baf 0x1fb2411c8b70fd9 0x26143f645ef8bde 0x20d64e687ec9053) (w 0x1fb241dc9c50fd9 0x26543f6483d9422 0x212654887ec907f 0x1fb242aca470fd9))) (q (q (w 0x2cb43f64857963e 0x218e59787ec90b3 0x1fb2434c9730fd9 0x17843f6486d95ee) (w 0x21c64ff87ec8bc3 0x1fb2439c8fb0fd9 0x24c43f64887975a 0x22465a287ec9113)) (q (w 0x1fb22fbc5f70fd9 0x314c3f6489d989e 0x211642287ec9153 0x1fb2459cc5f0fd9) (w 0x2d643f648b79686 0x17c62f887ec9177 0x1fb2461cc790fd9 0x2e743f64095812a)))) (q (q (q (w 0x23b64b087ec91af 0x1fb2477cc9b0fd9 0x6c3f648f3929e 0x44608887ec8037) (w 0x1b52218c5c70861 0x132a2e3c65b073e 0x121c58a47ed961e 0x29642c548f58bfe)) (q (w 0x146c35848f98ab2 0x9d41528bec91f7 0xbe44d54901801a 0x8d613d82349233) (w 0xbcc39781dd05c5 0x1cbe01e897c85e7 0x90442489b90645 0x212607489048483))) (q (q (w 0x1f248ec33111d9 0xca444f493180fe 0x1e4a1e8c33307a2 0xe743e7432f865e) (w 0x24de4d983dc8f9f 0x252e476804f1365 0xcbc1eb839918b5 0xd32197c33305f6)) (q (w 0x67c1ed4399914e 0xec24a7c1090356 0x6bc47882c51362 0x1b44367867318a2) (w 0x2bfa4abc6570bea 0x4c23a5c74b082e 0x194c339495b98b6 0x17d437382fb0c5e))))) (q (q (q (q (w 0x2596329861692c3 0x24b41ec82e70339 0x6761968b670722 0x1772496c4d31045) (w 0x8a42e589678bea 0x2af418d84090c8e 0x25c6074837b1616 0x1cc24b9c6570d9d)) (q (w 0x77444f47318826 0x25d632b86d083bb 0x1f24bdc3331315 0x9f403e497d96ca) (w 0x2616160865084fb 0xcb44c989b311d9 0x15420a498b847e 0x44619881111152))) (q (q (w 0x245c31983fb0c0d 0xd741c2844f120a 0x21aa227c6930602 0xc0431a460783de) (w 0x21ae1bd84588c6b 0x1e3a4c6c5ff16c1 0x5f23c7c07d16f2 0x15e246fc24b11be)) (q (w 0x1e6c459457996ca 0x252c40348b38f7a 0x8ec49e88a29297 0xd645fd493d98b6) (w 0x1464643896c932b 0x162a4cbc9a10a12 0x11d4128499f8d7e 0x6e1c2801a84a3)))) (q (q (q (w 0x25ea24ecb490939 0x104c2ef49b985f6 0x1b9c17d87d2937b 0x249632989248fa7) (w 0x1fa24e0c467159d 0x7b43f444dd89ba 0x1b8e37187e883db 0x1fa2372c6e50fd1)) (q (w 0x137c3f445378a6e 0x1ba637487e889bf 0x1fa22c8c5910fd1 0x7ac3f4453f8a7e) (w 0x79e0f387e883d7 0x1fa229cc5390fd1 0x14ec3f446df8dbe 0x14f629e87e88a77))) (q (q (w 0x1fa229ac5350fd1 0x15b43f4447d88fa 0x15a62b487e88adb 0x1fa22b5c56b0fd1) (w 0x16643f445718ae2 0x15be2b787e88b33 0x1fa22c9c5930fd1 0x120c3f445958b2a)) (q (w 0x121624287e88907 0x1fa22cbc5970fd1 0x16743f444898912 0x166e2cd87e88b3b) (w 0x1fa2271c4e30fd1 0x13643f444d789ae 0x167e2cf87e889b3 0x1fa2268c4d10fd1)))))) (q (q (q (q (q (w 0x14ac3f441f383e6 0x14b629687e88a57 0x1fa2297c52f0fd1 0x7843f445678ace) (w 0x77e0ef87e883c3 0x1fa20edc1db0fd1 0x7c43f441f583ea 0x16ae2d587e883e3)) (q (w 0x1fa22d0c5a10fd1 0x169c3f445a58b4a 0x168e2d187e88b4f 0x15ea2d4c5a90fd1) (w 0x15fc245457b8afe 0x13ae2bf84ea8917 0x15222a3c57f0a8d 0x15fc27345498afe))) (q (q (w 0x13b62bf84ec89cf 0x1baa272c57f09c9 0x17ec4ed457f8afe 0x603c80008dd7) (w 0x171a3f4c5311755 0xcb43c945c78dc2 0x24660f789188f27 0x181a398c4db0e61)) (q (w 0x17fc4dc46078666 0x133603b84cc9373 0x24f24a5c3331295 0x62c0c4493d8666) (w 0x62e34f82ba8313 0xa2215dc1c10841 0x196433c428986b2 0x7d4210c07d113e)))) (q (q (q (w 0x27162d085ab0346 0x19ea4dec2391379 0x14ec35b49cb8906 0x27562b68a94939b) (w 0x2762d2809d0b41 0x23524edc4131649 0x14d42d049e58912 0x1b6c21a49e788fa)) (q (w 0x13742b3841310c6 0x15c436a49ff8906 0x12140fa85a89403 0x28460f0807c940b) (w 0x112a50cc2fb07ad 0x11ac06d87a11992 0x280206dc1710052 0x121421b41718cca))) (q (q (w 0x1a1418885d08ccb 0x63e0c786f68623 0x105237bc6e71399 0x273646b823f12b2) (w 0x752500c47d0b55 0x1d8c3ba40818102 0xf6a50dc3ef03ab 0x27fa50ec1f505fe)) (q (w 0x27fe2098b250be6 0x1ba40fa81e10841 0x237e0a688de8843 0x19e250fc79f0c9d) (w 0x1b2433a4a219246 0x14c12e46c98cf6 0x28962b686d29447 0xa224e5c5ff1395))))) (q (q (q (q (w 0xdbc4ca83c3010e 0x1a6435740878602 0x265624486768513 0x1676244859d126d) (w 0x10f249bc4890b51 0x2f040b54a278906 0x246a0b5cbcd0a92 0x17fc33945498c46)) (q (w 0x7840fa807c945f 0x291e1728676946b 0x16824aac36512a9 0xd640434a4989ae) (w 0xaa404788c686b3 0xbc448f4a4d855e 0xdce1b98aca923f 0x295e4d981f50f25))) (q (q (w 0x2e3c076c0ed097d 0x1aac5a4867f0d2e 0x16b41b186230b76 0x16fa52cc40b0bce) (w 0x22d2531c21307d2 0x22042b64a6986ce 0x1fc4b748818a9a 0x212e1ae884a94e7)) (q (w 0xce232ec2c50cb9 0x17fc483433986c6 0x29d64d983d6920f 0x28142e38a110b51) (w 0x112a508c4830ada 0x29f62968a7b8a76 0x19e2540c56912e5 0x135c5084a898912)))) (q (q (q (w 0x2a360f5807c9423 0x17c2548c5eb15ad 0x1f22f8c89101f2 0x3e406687a70206) (w 0xa2631182889537 0x2142551c7811711 0x31c24f8aa58422 0x128c254848f0922)) (q (w 0x2ace15f82a2893f 0x2ade2fa823f10b1 0x1dea55ec5210951 0x128c37e850f0a3e) (w 0x1a0c2d8801d017e 0x16ec5ea85c31532 0x2a92287c5ed07ca 0x233228fc6250c3a))) (q (q (w 0x403e48cd847a 0x2afe1b388fa954b 0x10fe2ff8483087d 0x65c15f89130545) (w 0x268c4b485cd121a 0x102c2d683e508b6 0x1676374859c9227 0x2b064d989bf13e9)) (q (w 0x1aac30286031521 0x196441e46058d2a 0x2b2e2eb8674907b 0x2b3e1cc814f00f9) (w 0x100a568c63b1089 0x1ba44464ad788fa 0x44c0408114911b 0x4563748a568103))))))) (q (q (q (q (q (q (w 0xbec08a86e907ad 0x15545424115865a 0x1ba40f983dc94af 0x103c3b68a1e950b) (w 0x1b1c33f869b0976 0x161a50fc55511c6 0x11543b94ae78112 0x179450f8b1d0856)) (q (w 0x8a432384090bba 0x12ec2e584730b0e 0x242418a82bf0cfe 0x1b1c34d883701de) (w 0x287e2aa88e30d3a 0x10ac01f80030465 0x2b84380874308aa 0x287c38580750802))) (q (q (w 0x177423985e50b0e 0x8a415f84090b96 0x1a6c32383150976 0x2424077867f0d3a) (w 0x155441b88e30d8e 0x1384099440195b6 0x1f4c3f0447380aa 0xe14363c7df0f5e)) (q (w 0x2ab2380c40106f6 0x20b22e4c67d0b92 0x172425d44b98972 0xc6225dc5550d06) (w 0xc3c25e44b98972 0x172c556430f8d0e 0x12f426083190cfe 0x155438080e9061e)))) (q (q (q (w 0x191c4b345c98802 0x172425e867f155a 0x100418783190452 0x155407484c10812) (w 0x1c06294858a8b93 0x1772327c6030c9d 0x1776114831315b2 0x2862385cae70b15)) (q (w 0x3a3fdc7fb0dce 0xa40bf42398472 0x1f4c3fd482d82fa 0xe142e487af0666) (w 0x1f84200836d06f6 0x1bba2e4c40106f6 0x224c5e846ef8a0a 0x2b943858a368ff7))) (q (q (w 0x14541878c851926 0xe2c1c68555091a 0x2b8a41bc6930802 0x152c3cc870b0c42) (w 0x35446f86da9213 0xc6407487af16ba 0x180432485f30bba 0xe143ef8647061e)) (q (w 0xc4c2e584c09433 0xc3c25d85e70972 0x1dca25cc5550802 0x1eec25c838b1432) (w 0x141428d85090a32 0xe342aa8aad1212 0x1fac34984010716 0x106c41b87e50d1e))))) (q (q (q (q (w 0x221225cc5c90fde 0x574301847109f6 0x2d4c5c887990b0e 0x1a4c2aa851b10ca) (w 0x3a465b888482bb 0x161c30189dd08e2 0x15543cc858b0e16 0x10041c5838d06f6)) (q (w 0xc642fa85dc8977 0x277444280e90c92 0xc3c1c5838d06f6 0x1fec3d7430f8c8e) (w 0xdb40d8830f0396 0x14242aa837b0fc2 0xe2c0ae84bb0a32 0x1a4c5568401071a))) (q (q (w 0x17243f784b90fc6 0x1f840f287fa861f 0x1ebc074801289f7 0x221438b860909f6) (w 0xc3c2c6847514d6 0x1eec1bd836d0aaa 0x12ec28a85190a12 0x10041c6838b02ba)) (q (w 0x12e43f18693155a 0x2f42009c5c90fde 0x120c338415d8666 0x5460a8834e861f) (w 0x1006345868d02bd 0x27ba25cc607114d 0x1ba45e744bb89c6 0x169c0d7857c89f7)))) (q (q (q (w 0x16aa2e4c44508fa 0x181e26e85dd8906 0x169c2d2848309d1 0xeac0f189d28c13) (w 0x33450188f10752 0xb6c16c86fa8ce3 0x1fee4788a248ee7 0x26c447882d30eb9)) (q (w 0x20de36786d30ebb 0x1b3c04e875d0b49 0x1f23aec4d9144a 0x1092484c1f103be) (w 0x252a229c45708a6 0x1a0c25f48b7916e 0x3a4a5c40b036e 0x26ac0148691019e))) (q (q (w 0xc7c2fd866f0252 0x13c12c8263046e 0xbec0ae86e71366 0xf52091c1230662) (w 0x19be02782639366 0xcc41e8893d04b2 0x13c126826287a3 0x316c19881230262)) (q (w 0xf52091c3d10476 0x227c62d824d863e 0x8ec091833101fa 0x77449e412387a2) (w 0x4c2091c1230f26 0x1faa131c05509c6 0x11a42e443d18bf6 0x26cc19045c980de)))))) (q (q (q (q (q (w 0x48c1988247009e 0x228c62d81288643 0x228c4ad493d8662 0x3e4067893c9147) (w 0x7cc26f813292b7 0x2a5c5598ade93df 0x1f9c65587f09433 0xcc401787cf13de)) (q (w 0x105c57f87e30246 0x49445b4a1f916e 0x28de4fd85aa824b 0x2a1437489b30912) (w 0x48c12a83310432 0x24dc4d94a9783e6 0x2ace0f98a850dd2 0x27bc06a8a97001d))) (q (q (w 0x256c198812509be 0x105c57f87e30fce 0x1fc2092ca1f116e 0x452092c1250f9e) (w 0x2a1c40f88271956 0x22dc19880f912b2 0x12242e4891892b3 0x2a1437489b315a6)) (q (w 0x1f3c4138cab03e6 0x3c10c8933103e 0x92412a88b70662 0x16744d545c98246) (w 0x7cc54281331366 0x404413881f1956 0xbc015893d0f9e 0x1f8c09289590b92)))) (q (q (q (w 0x92412a88b70662 0xcc445141258246 0x4962ff81248493 0xca212ac95b001d) (w 0x2d0446943298736 0x81e0918331040e 0x3f444f824d04c1 0xcc412a802f127a)) (q (w 0x81c4508c5b0246 0x81e12289f6805f 0xbe092802f0fc9 0x48c11d8c5b040d) (w 0x1b5c64587ee824b 0xe443ef81150dce 0x4943c9823718e6 0x8ec62d802f127a))) (q (q (w 0x8ec62d83d4824b 0x48c1228125063e 0x139408a41258662 0x494017849b1372) (w 0x26cc24485aa840f 0x2a14374857d09fa 0x227c0f987cf1566 0x81c09283310652)) (q (w 0x93660b881c848b 0x9361268cab1009 0x95662d83d305a9 0xe6e4158a311029) (w 0xe6c4d18c171741 0x199c12a81330172 0x22dc10787cf065e 0xca444f82610bca))))) (q (q (q (q (w 0x92406f81250662 0x8240178245040e 0x9842ff81230436 0x4941988329113e) (w 0x1f3c12687e68413 0x22dc091820f1372 0x91412480df024a 0xbe1038331005e)) (q (w 0x48c0178223001d 0x824103824901f2 0xbe19881251266 0xcc419081210cdd) (w 0xbe091802f04a6 0x8dc0238b8b1245 0x1a2c17440478662 0x48e0248b7a8243))) (q (q (w 0xcc4499823b1535 0x81e1988b98824b 0x27e5b8809f16ed 0x1e9a104c4890141) (w 0x57a122c7bb18e6 0x56c1b887f11196 0x13c3a582450493 0xc9c1d2807d047e)) (q (w 0x43c4a188dd1732 0x1f7c19881011156 0x4944da800e849b 0x93419b8af106aa) (w 0x93619881011156 0x934129c02f0fc1 0x95620485d0849b 0x4c2190c9430fcd)))) (q (q (q (w 0x131a194c04f03e2 0x98c197c1af082e 0x8fc194897700fa 0xcc426c89330476) (w 0x98e19087e70202 0x8ec11f832f00f9 0x4c402a804f1266 0xc843f381010662)) (q (w 0x94c12683c2865f 0xcbc19081b106da 0x93462c432f8fce 0x133c44087f08737) (w 0xcbc26a81570202 0x145c12987e7049a 0xe6c190424d84c6 0x24ca190c2530fce))) (q (q (w 0xe6e3f383310476 0x1f1419081c70f75 0x98c12983310736 0x22ac00787e70202) (w 0x94e3f381010662 0x13543f2824d0f75 0x94c3f38125065e 0x1f940ab87f0824b)) (q (w 0x49420b8890849b 0x1f9c080832f09b6 0xdc446d87c4824b 0x922129c33106aa) (w 0x1f40278001109a 0x237447b83a5001e 0x43c57887bb0fbe 0x29043ef42638662)))))))) (q (q (q (q (q (q (q (w 0x2132190c1250fe2 0x69c03e83b30002 0x3a000c0cf016e 0x2a94094432f981a) (w 0xc8402480d7074a 0x8dc11d8331001e 0x934000832181ba 0x606e823b005e)) (q (w 0x21941cdc68d0fdd 0xcfc34083448767 0x1c8c38883c50566 0x252c1d9855701e2) (w 0x2dc59f81350fc6 0x43c18580a3019e 0x49411f822906da 0x13c03f88dd0fbe))) (q (q (w 0x44d88245038e 0x2de19880dd046e 0x6dc342867d0685 0x63c2da81b681e3) (w 0x1f8c4a580f10272 0x4406b812f09c2 0x43c18580b7001e 0x8fc114836d024a)) (q (w 0x91402788dd0fbe 0x37411b80011362 0xf8447a40b78662 0x10640db87e30946) (w 0x1f9424689b1096a 0x145c11f8229024a 0x26c412280b70fca 0xcc406e82370002)))) (q (q (q (w 0x322c2d687d081e3 0x1f7c05b87e501e2 0x8fc198800111ba 0x124124400181ba) (w 0xd5c1b888dd04c6 0x2de198810f02b6 0x4b4094805509c9 0x2dc3dd8b7918e6)) (q (w 0x8ec09284b50662 0x2de00080dd046e 0x34403e8103001d 0xcc43dd82450f8a) (w 0x98c004832081e3 0x56c1ab837111ba 0x8dc00080b701e2 0x250419880dd0476))) (q (q (w 0x2de5c087f08003 0x376198810f02be 0x10543f189ad11ad 0x233c12f40f1896a) (w 0x10640078223013e 0x1542fe85f1118a 0x49425a833101e2 0x27e07e80f901be)) (q (w 0x27c07e80dd00f9 0x244a06ec0010fca 0x118c08887e30bd2 0x1fac07e84b50662) (w 0x1fc40008125013e 0x23d401988fe81e3 0x10642f389130fc6 0x3f425a83310222))))) (q (q (q (q (w 0x27c0af87f10fd6 0x43c00087e5024a 0x24ec00780dd00f2 0x37600080f90662) (w 0x57c06e831f01e1 0x1f94000810f013e 0x9643018bf4813f 0x313403f804f1432)) (q (w 0x8a456f84c10aae 0x44449189690816 0x37c25a83310fc6 0x1ae43f5800101fa) (w 0x3762ff81250bca 0x10f400782371849 0x13c19884e11242 0x8a417e826081e3))) (q (q (w 0x106407887e312d2 0x407c84b50662 0x13c3f58125013e 0x3f425a8111013f) (w 0x313406e81250002 0xcc4491826081bb 0x32ac44e40f18476 0x12420a87e3001e)) (q (w 0x12d419880f100aa 0x32ac45c40f1824a 0x1f7c1d18103923a 0x3e419880f11482) (w 0x3743f8800101fa 0xdb408140f1824a 0xcc425e867f0d8a 0x1fc42aa800101be)))) (q (q (q (w 0x22a206ec12501ba 0x1f402780dd013e 0x407e833101e2 0x11c3e6800e813f) (w 0x3c6198892301bb 0x313206ec33101b9 0x40e198821b012e 0x3f404f85fb01e1)) (q (w 0x40a000c00101f2 0x16dc606800f07a2 0x1b2204fc3310fe2 0x16dc1e889230c72) (w 0x40c03780a08207 0x56c24489231196 0xc9402781f1048a 0x3c07c88bf189a))) (q (q (w 0xcc43f8809f046e 0x138c513409f8002 0x4840ab410380aa 0xf44081868f0fca) (w 0x224420c85b70002 0x27e04f8125096a 0x3e407e83d101e1 0x5c204fc5b7013e)) (q (w 0x9342e286df075e 0x94c09484df0062 0x3c407e81df16ae 0xcc41e888cb01ba) (w 0x12400485b70002 0x2c4204fc09f0446 0x3765308a5b0f02 0x7c403e823b14cd)))))) (q (q (q (q (q (w 0x426f8b370266 0xa243f740f18662 0x2e6428285370fbe 0x87c25987c906e2) (w 0x1fac00580f1117a 0x79c09780f9013e 0x2cdc09981f100fa 0x3c6198800109be)) (q (w 0x1fc4090c8b50735 0x31343e4837102e3 0x7c4078800f07ee 0x2cdc09980f903ce) (w 0x27c3f58331025e 0x2e02078c00109be 0xdc4090412f8662 0x4bc3f8809f0fd6))) (q (q (w 0x11140ac41218f92 0x315c202817b040e 0x79c29c812d0966 0x12402a84df0662) (w 0x864137820c825f 0x4bc090832f0476 0x404f83310476 0x4b2090c0f10092)) (q (w 0x48403e80fd03be 0x137c19880f1009e 0x1d143bd40f18002 0x19241f182310243) (w 0x28cc2e684270c9a 0x17a42058c150ab6 0x313445d87f10b5a 0x154027811d0fc6)))) (q (q (q (w 0x494198830b006e 0x3c0fc809f0fd6 0x47607880d7019e 0xcc419489770261) (w 0x4b608e800109be 0x3541b88c4d02e1 0x4b407e83f70f92 0x3c406b80cf001e)) (q (w 0x27c3f5811d0662 0x1114365857c825f 0x27ec51b806f0b46 0x122426f82fd0142) (w 0x46c1fb812f1276 0x3c08e812d01fa 0x3c406b80cf01aa 0x409284b50662))) (q (q (w 0x1fc400086de80df 0x27c087806f02be 0x57c62687f0819f 0x35e04f810f00de) (w 0x4cc51b81770b55 0x3c60f8804f0142 0x22ac00782291819 0xcc408f802912d2)) (q (w 0x26240944029824a 0x1f8c20580f10052 0x1064050840711ea 0xcc408889230912) (w 0x1f9424687eb096a 0x1bc0af87f1024a 0x1dc067809f021e 0x406b81f1009e))))) (q (q (q (q (w 0x3c02e8208819f 0xfdc17281f101f2 0x3c6027833100ee 0x44424480290141) (w 0x138c3f180f10252 0x4943f584b50662 0x43c037815f0fe2 0x40f8804f013e)) (q (w 0x35c03b80cf05ca 0xa407883288053 0xcc400080d7019e 0x4c42048c608003) (w 0x1f462481f10cca 0x15a429685a68053 0x27e178898c80df 0x169a067c5ff0205))) (q (q (w 0x69428140d78ad6 0x1ba451a83dc81e3 0x2bc074849881f3 0x12342aa8854815f) (w 0x1c2c47c89dc81fb 0x154434e8a65178e 0x44636f8a248207 0x8c208dc5f31379)) (q (w 0x4762e685d1057e 0x8fa08fc6df1069 0x169a094c229142e 0x4b637085c7146a) (w 0x227a097c6e91395 0x217c099413183c2 0x138c03c80510052 0x4c41eb4029891a)))) (q (q (q (w 0x2a72098c6e907b2 0x15342d14159860a 0x5ee44f89ce82e3 0x63e34a86970ee9) (w 0x10520d2c1d507e1 0x17d436a88290ada 0x1dea0efc6df0cae 0x81e2a586a90c42)) (q (w 0x1bcc5c7803b084d 0x2fc418a84110606 0x1dd415f864d0eda 0x28b41c585510d86) (w 0x57a106c5ed0026 0x2940644245800e 0x31d425184a5003e 0x2a7c37d87190e42))) (q (q (w 0x462052c0070bc6 0x9261f7801f002e 0x3940c985590335 0x2a7c1bc831681cb) (w 0x9663058aa684a7 0x168a12fc6df13a9 0x30ca131c5ab0d96 0x226c517426f8892)) (q (w 0x6e41c680e48513 0x8f611e897a81cb 0x6a159c3930699 0x4c3f3401b8d3e) (w 0x101c47a431f8fba 0x1f72190c487099a 0x120c56b43258026 0x76e0ed8a8c8653))))))) (q (q (q (q (q (q (w 0x19ca197c4d10cc1 0x195c2fa8957113e 0xf9424f433f90ae 0xd16312861d0bda) (w 0xa8c3ce85530f01 0x173415f8a2d0ca2 0x8c21abc5ad1466 0xa441e442bd857a)) (q (w 0x17b42dd85bf0532 0xb0450343718b5a 0x124424788508583 0x1a343d943b38946) (w 0xb041e043f18f72 0xfde0e781bb0e1a 0x128a202c39b0fc9 0x125c20284638a0e))) (q (q (w 0xdc41fb87810de2 0xa64311861d0c4a 0x16ec10982110522 0xa462d685ed0b7e) (w 0x14a41e28b9315e5 0x1e743c68c070ca2 0xa663c086f90ef6 0x20e41e481cf00b1)) (q (w 0x96405684be80b3 0x84402c8927092a 0x1874306891b053a 0xfa41f183e50532) (w 0x173415f89910522 0x17b44b485ad0816 0x12fc0cb8c1c80b3 0x1d0c24a80750533)))) (q (q (q (w 0x173415f811d124e 0x125412c429d8816 0x1c343788ab506e3 0x264414e88390e3e) (w 0xf1620585cd057e 0x153c3c68c070e01 0x246c30e86f90ef6 0x16416d83c503f6)) (q (w 0xa441f483e307ca 0x102c2e682bf1322 0x1662f689690b5a 0xfde149828d1235) (w 0x1944294899f1719 0x1dec3ce878d180e 0x1c3224bc7810df2 0x249c41c83130d76))) (q (q (w 0x307426084950de2 0xdc437943138816 0x14a41e3878b061a 0x1c341188b93039e) (w 0xa72186c2bf0e7e 0x12545c98259060a 0xc343bc86f10a52 0x1641fb83130aae)) (q (w 0x187448d821107d2 0x26444b482bf092e 0xf941f1840b0b9a 0x1662f685ad0522) (w 0x127410887410239 0x188c17083631236 0x17344c882bf00b2 0x16b42f6840b12d2))))) (q (q (q (q (w 0x2a8a02cc29107c6 0x2db41b187a5067a 0xc3614385b70c46 0xc4e0dd81cf0e19) (w 0xde42c6841d0239 0x13c42c6433d8332 0xde65c9847506e3 0x125e3cf8a450ca1)) (q (w 0x107434482031465 0x162c2c684f509e6 0x17b42d68553067a 0x28cc101811c8933) (w 0x1634279841d0d12 0x1afc35e837b0b16 0x125c3a084990546 0x17b41bc84410b5a))) (q (q (w 0xf1c1fb83c28547 0x10121bcc2910546 0xa441f1830d07ca 0x125e2a88adc861b) (w 0x126627c84f50b0d 0x80e1018ab50461 0x127627b84f30b0d 0x161c0dd8c071855)) (q (w 0x1a5434d85290b1e 0x12663bc84990f02 0x246c1458b170809 0x1e04263c61d0c1e) (w 0xfa41018689093a 0x173420e84990b9e 0xf941f18059061a 0x12762f685ad0522)))) (q (q (q (w 0x163a263c5ad098d 0x73c37d437186e2 0x131c3bd83710376 0x126424e87410e8a) (w 0x107402c83e307ca 0xa442d6830d0b9a 0x84411841bb8bda 0x188c1b1892f05c2)) (q (w 0xf245668bf6839f 0xcf438644998626 0xfdc14b83c7011a 0x246c10882310932) (w 0x14a43c686f90c3a 0xc4c2c78371039e 0x107420f81bb0e7e 0x17b418685cd0b9e))) (q (q (w 0xa441f183e50b5a 0x16b41608ae88377 0x73e2f681bb05b2 0xc540568ab51001) (w 0x4943ee822f0636 0x1cc1f481cf07e2 0x16b416083c7039a 0xf9402c81bb05b2)) (q (w 0x173202cc5ed0522 0x43d74073883a 0x6ee23f8058815b 0xde42c686bf0ac9) (w 0x28cc4b485cf083a 0x1e5c02c81c70522 0x6ec16d82d90dfe 0x5920e7c5ad0bda)))))) (q (q (q (q (q (w 0x173412c80a90162 0xdec2b2858d083a 0xa3c11886f3078a 0x221430e891b0422) (w 0x1bfc3cb836107c6 0x1640e381cf0406 0xb6c37d87410e1a 0xa441f481bb05b2)) (q (w 0x1ca058c5ad0bda 0x17b42d683710546 0x2a412c878080e7 0x249c0b2873f014e) (w 0x29e108828f0462 0x18743c0879d1309 0x28cc2e680a71236 0x6640c8858d083a))) (q (q (w 0x1cc0588c87159a 0xa441f483e30b5a 0x1641b081c70bda 0x16465981bb05b2) (w 0x1ce2f68a6280b3 0x29e30e86250f01 0x1012058c37b0fe1 0x13120b2c7f1116a)) (q (w 0x4440b2419189a2 0xf0c3f3836d00b2 0x44442183c88223 0x126c0ab89128223) (w 0x2e1452c87dc82cb 0x24bc42587df0422 0x16b42e686470c46 0x1f941cd840b0bda)))) (q (q (q (w 0x1b7c08885ed02ca 0x2c602c83c30162 0xa7410885490735 0x25a405883c905b6) (w 0x5943f285ad00e6 0x2212039c1110bda 0x3074260849301ce 0x38c25f40b18816)) (q (w 0xfe38286f3007e 0x125437980ef0df5 0x39e2058c1d0982 0x189455d829908f1) (w 0x17342dd842500e2 0x16420585ad0bda 0x16b42e682bf0422 0x24344b4840b0bda))) (q (q (w 0x3114447840b0bda 0x10a4044811680e3 0x1b1c3f74111807a 0x676373819c82cb) (w 0x6ee19682c70fe1 0x2f0c62d839f0f8d 0x2f1c57141cf8666 0xb1436842038e16)) (q (w 0xa461d4834a851f 0x12c1528671001d 0x1a941b28c7f0f76 0xa6606887ba8097) (w 0x5e2025c04b1591 0x242449b429d98e6 0xa8e36983a911e2 0x1eba160c2f50f91))))) (q (q (q (q (w 0xb1e3f282c5800e 0xe5c18b83010fbd 0x2abc22d430d86da 0x292c3e4431b8816) (w 0xdc64f587c8867b 0xde65e3870b0e19 0xf1618083851215 0x25744a9801f0191)) (q (w 0x1a5c28c82e087e3 0x1ac43f886ab0ada 0x31fc5b686230156 0x30721fbc7ef0f92) (w 0x33c3f18a910d06 0x106432380230f5e 0x1b7c3f389750da2 0xc2c14386a50ada))) (q (q (w 0x14641c740238a9a 0xd8c58080ab05c2 0xb8635283f68157 0x141436f809d0ff5) (w 0x1ac43f884d10fbe 0xb8445a86911096 0xa1c35285b70c46 0x3152170c0ab06c6)) (q (w 0x136432d84c90546 0x1b7c3d78a250d9e 0x1f9412680070ada 0xc2c17087eb0d1e) (w 0xa8e3f080ab06c6 0x25b43f1818d1839 0xdb41e083c3019e 0x12344b986d30832)))) (q (q (q (w 0x1b7c1fd86330fce 0x1ebc0558363049a 0xf020c6c7e5000e 0x243c1b680ef12da) (w 0xfec0c6854d0046 0xd8c3f2824d0c66 0x98a077c7e70156 0x12240d887af09be)) (q (w 0xdb447883c312d6 0x63401186d2831b 0x1f7c28286810dbe 0x212c35886ab0fe2) (w 0x1a3c3f58623116a 0xd8c15187e701de 0x1f8a011c7e10156 0x16a2055c7eb0bda))) (q (q (w 0x1b7c2d040ef9212 0x1374163418d8906 0x241c0ed426389c6 0x5c60d881708547) (w 0x1dea044c0890fb1 0x1bfc2888cc11836 0xb6c1b18b171302 0x15c42d442e195d2)) (q (w 0xfde4698242871f 0x122c61280790132 0x1f2204cc67917b6 0x1c40f43fb8442) (w 0x1c3db44058f6a 0x18fc52683d688f3 0xbfc33a42f585ea 0x3a4582821688ff))))))))) (q (q (q (q (q (q (q (q (w 0x64c0c4819a842f 0x6262ac838d153e 0x1f5a0a8c39502a1 0x3a0c9c5fd0442) (w 0x14f40bc8bdd00ca 0x4ac4a2810d0a5e 0x1eec0f382a518e6 0x61c3ef410d8f92)) (q (w 0x3dc473412b8fde 0x1b6c1fc88bd0e6a 0x195c2eb824d04ba 0x10fc06787e10cb2) (w 0x17fc02a809509c6 0x1fc20cdc88705e2 0x66c33c86df10d6 0x1064095810d0386))) (q (q (w 0x17fc2718483019e 0xbc43f0830b00aa 0x4363f780230f92 0x1b7c32b8a8911e1) (w 0x17d443587f103be 0x2a8c548412b8fde 0x16b41f1819b845e 0xf8437587eb12d2)) (q (w 0x114c01f855c83bf 0x542dd871501ce 0x223c2d6822d045e 0x11bc1dd87eb12d2) (w 0x77c213890d084a 0x1fbc17886b90dbe 0xdaa01fc40b0bd6 0x2ac41e18b7308a6)))) (q (q (q (w 0x1fc41bd8693122e 0x17ac2058605007e 0x39e3f781c30a22 0x8c3e482f10255) (w 0x1fc2095c7ef0772 0x4343d78971023e 0x1f24178812b0906 0x1f9c3f783b90046)) (q (w 0xd4c0888a18823f 0x102c2f5897101d2 0x93434b803e8257 0x251428285390d5a) (w 0x4ac3d781e718e6 0x39c3dd82a50c0a 0x1fbc1dc80230f92 0x179c2d68c3c807f))) (q (q (w 0x5bc36f87eb1396 0x1c4b887e50fe2 0x43421a87af07c2 0x1f8c2ff82630906) (w 0xbc408f8419007e 0x1fbc1dc80230f92 0x1b7c151403f8fce 0x14e406887f1128a)) (q (w 0x1ebc00387e512e2 0xa943f38483021a 0x1f2401f83650f76 0x39e3f783b90046) (w 0x251447081eb0f95 0x1fc429c80d10dbe 0xa9400389710fca 0x254c1f287ea81a3))))) (q (q (q (q (w 0x141429c87e505d2 0x1ebc0f38c73128a 0xa9407387e301a2 0x1f2401f83650f76) (w 0x1f9c3f783b90046 0x1f7c5648086807f 0x1f7201fc7ef007e 0x244c3f140878002)) (q (w 0x16ac2b682630fce 0x3462f387f10b4e 0x25cc2b48c33067d 0x30cc33b40e78dca) (w 0x1b3c36885690136 0x344484865b0dca 0x1a2c3f580e70d72 0x34600387af0dca))) (q (q (w 0x244c3f3856d0eb9 0x1ebc06884830fc6 0x179c35c83b9000e 0x39c372868b0fd6) (w 0x39e34687e481a3 0x1c05640d181a2 0x24241c7410d8fca 0x19dc028865d00fa)) (q (w 0x1b641318483086e 0x244c65040518caa 0xf8402887e3023f 0x1f9c20c848d0946) (w 0x14ec619844b04be 0x1ebc06885050a5a 0x47a028c6b9000e 0x277a068c7e50d72)))) (q (q (q (w 0x47e3008a950c56 0x37c08083170fb9 0x1a1c36984cf06da 0x15cc63387ba8257) (w 0x254408f812b1102 0x128c2478ca100b2 0x1a9400387af0a0a 0x328c20d84170db2)) (q (w 0x16466a411f80a2 0x1f9c08f868b0fd6 0x1f9402886d901a2 0x11bc31f891e80b3) (w 0x71c659858f0f92 0x3ba068c36d0db2 0xb3c28640ef8906 0x40462a411f8db2))) (q (q (w 0x1c3d784db0992 0x196c08f868d0fca 0x1b641dc8a950d9e 0xee400083b0823f) (w 0x221435d87c88257 0x1a8c2828513032a 0x1a2418b80a50d42 0xebc3ee8301045e)) (q (w 0x1ebc2e7812b030a 0x12341b6800700a2 0x2820b7c7df0fca 0x23d40298487080e) (w 0x7a417f8a910fc6 0x14e3f3841911aa 0x1f8c4788b790641 0x1c02c816f0f5e)))))) (q (q (q (q (q (w 0x1f9c20c80530fc2 0x1eec2f385ad0fca 0x47c02c87e280a7 0x133c06f830c823f) (w 0x1ad40d4416f882e 0x224c3de81271866 0x1b7464c87dd02de 0x1f842bc81e905fe)) (q (w 0x1b4c3dd8053023e 0x1a2c367865b0c8e 0x1a943e885e70d1a 0x8a4511405392e6) (w 0x17fc4598315041e 0xbfc35287d106da 0x1b743ee830111aa 0x47e36983970fbe))) (q (q (w 0x1ae4489816f0fcd 0x47c3f187dd0bce 0x1a343f286d30dba 0x47e4b986a50fa2) (w 0x1f8c028851701a1 0x14c08f87e100b2 0x1a343e887e50bce 0x1464b986d30d4a)) (q (w 0x112c5d581ff0255 0x2b1a029cc6b0efa 0x112c36d805f0c82 0x31fc63d87e911e2) (w 0x31ac02987af10b6 0x1fbc1b68cb10f76 0x166295844a80a7 0x14c131818d13ce)))) (q (q (q (w 0x196c02886d3152a 0x7c0d240538d9e 0x269c50a869508ae 0x7e31986ad0d62) (w 0x141428a82630319 0x16dc3d7804b003e 0x14c3f28691000e 0x7e20d80510fde)) (q (w 0x1f9c2718cc70f5d 0x18645048a11140a 0x126c34885f90cf6 0x235424382ff06da) (w 0x1f7c34c839d0fba 0x1b4c00f87e1072e 0x25ba025c0510fde 0x1ebc48d85bb0042))) (q (q (w 0x17fc3de875f0c32 0x235403f82ff06da 0x1f7c1ce87dd0602 0x1fac2f385ad072e) (w 0x1f8402587e50d1e 0x7e4b986d3003e 0x16b45488c030fcd 0x240a025c7eb0d22)) (q (w 0x5bc18b87e105d2 0x37c08085150fba 0x1fbc1b684cf09b2 0x21a029c7e5082e) (w 0x27a446a403f807e 0x37405c803f0fc2 0x16cc4d180df032e 0x123418d845b0816))))) (q (q (q (q (w 0x1ae402987e709ca 0x1a3c3f285eb0da6 0x191c02884170096 0x25cc00f87e30d9e) (w 0x14e1e8875e807f 0x1f9401182e90cd1 0x1f8404387ef0fc2 0x13143f3831b00a6)) (q (w 0x16dc34787e5007e 0x1b4c36786470096 0x1f8c2f5841700a2 0x1f7201fc973003e) (w 0x21fa025c39d061a 0x1eec63d824b074e 0x12c3f0895510b6 0x12ac06f81ab00fa))) (q (q (w 0x13142678191095a 0x1a442d68a910fce 0x1ebc3f7836d0fd6 0x5bc2bb87e68097) (w 0x1c3f0839d0fba 0x1ebc025868f0fca 0x7c3f18417007e 0x25cc323865b00a2)) (q (w 0x1f2200fc6cf0da6 0x18ec3e4403f90ea 0x2dcc1be84588097 0x301c1e440518d26) (w 0x14434989970efe 0x346052831680a7 0x3761f589a517f9 0x49a080c9d10f91)))) (q (q (q (w 0x248c4ca411f8816 0x1b44165857100fa 0x18bc32a8617152a 0x120c2f984208257) (w 0x16940f0815482df 0x5562b389f30a06 0x288a0c2c5670b49 0x6362ff88b3041e)) (q (w 0xf9424f83451531 0x30a42c641978bda 0x6a64848a00834b 0x123c63a87250ef5) (w 0x15bc0bd86c48357 0xe620bdc6e90a9a 0x248400741df80ee 0x1cc420985f30236))) (q (q (w 0x7fe15387c883c3 0x229a110c2710f91 0x23ca125c36d14e6 0x261a126cb0b0812) (w 0x14cc46f425f817a 0x86610c87c884c7 0x1f2210fc21f0f91 0x19043e442718c7e)) (q (w 0xa9e31887c88547 0x1f22157c2af0f91 0x18c3e442a98552 0x1a603487c880c7) (w 0x1f22156c2ad0f91 0x21743e442ab8556 0xa0614382808597 0x1b2141c2870505))))))) (q (q (q (q (q (q (w 0x9d43e4406d850e 0x19603287c884eb 0x1f22174c2870c89 0xa7c3e4427984f2) (w 0x9ce13987c8853f 0x1f2202ec05d0f91 0x22643e4405f80be 0xc3646587c885e3)) (q (w 0x1f2218dc9d70f91 0xa1c4cd42e585ca 0xdae4cc87c88643 0x1f2213bc2770f91) (w 0x1ea43e442e385c6 0xe3e43087c8871b 0x1f221cac2871589 0x2df43e442ed85da))) (q (q (w 0xec65a687c8875f 0x2da21e8c2870f41 0x283c3e443e3850e 0x109e4fe87c8884b) (w 0x1f2210ec21d0f91 0x9c3e44437975e 0xa9615287c8804f 0x1f22229cbe90f91)) (q (w 0xa1c1aa445993a6 0x89611287c886ab 0x1f2222dcbc90f91 0x6543e444999746) (w 0x127637587c8832b 0xc22022c0450f91 0xeec3e44309850e 0x127e25087c88777)))) (q (q (q (w 0x1f22250c86d0f91 0x221c3e444ab908a 0x12fe43887c8895b 0x1f2204ac0950f91) (w 0xa1c06d44c79076 0x133648087c881b7 0x1f22179c2f30f91 0x19c43e444d9923e)) (q (w 0x139652387c889c3 0x2dd2279cad10f91 0x11743e44287850e 0x27e04f87c888bb) (w 0x1f22091c1230f91 0x64c3e442f585ea 0x208423c880e8327 0x124405f84a488f3))) (q (q (w 0x12c40188708894b 0x261415e85ce8963 0x13de054870e89eb 0x98227cc4871385) (w 0x1bcc1c1426187ee 0x1ec400388128707 0x1ee4003882487ef 0x14a624085468a1b)) (q (w 0x63e57e8bb3031d 0x14de45381f50fa9 0x20fa2a7c6ff1981 0x28d42628553882e) (w 0x134429585670b4a 0x2e6c07c45578dd2 0x3e617d85fb065a 0x44a177c47d05dd))))) (q (q (q (q (w 0x13a205dc0e30176 0x15762d585a70ace 0x19e45ed807f0915 0xa6014807c8aef) (w 0x1e222bcc8d91395 0x1cc400745b38d42 0xb040c945b58236 0x171e20a88c28327)) (q (w 0x32d42928451187d 0xb9403182ae88a3 0x54c0a7807d071a 0x18e1a5834d0442) (w 0x1bb20a7c4550a49 0x16f42dd82130422 0x1ba429b813082a7 0x14962ff8526871b))) (q (q (w 0x1ba429bca35071d 0x1fc43bb87de8b93 0x180e0f687ba8b9b 0xa2302c5390f75) (w 0xa627180551672 0x1eea305c21b1159 0x146c25980d581aa 0x2e9c2d4462b8a0a)) (q (w 0xb041ef46318b56 0x79e0f387ba8c67 0x143a31dca810fe1 0x18fe28b8345868a) (w 0x99c09d81370a9d 0x1a641a083430d5e 0x4ee50d85ba826f 0x5bc05d85ad02a5)))) (q (q (q (w 0x141429186070362 0x14a05dc6230d5e 0x11d4106405386c6 0x4f43068a8a82a7) (w 0x15843c887270f02 0x8c3f7416f8602 0xa3c49442678fba 0x18f429d86771402)) (q (w 0xfdc404454f8dca 0x4ae372812a87ef 0x29f437288370b4d 0x29f42d345618256) (w 0x39c00387af03e2 0x1f842b086e50256 0x1f40d3847683e3 0x166c36986cf0cb6))) (q (q (w 0x1b940f8847d0912 0x164435b41a78256 0x15a461986e5034e 0x27441b41a7834e) (w 0x15a429681f18b4a 0x69c09586e50896 0x7c22b0c63d08ef 0x19da0f8c1a70dca)) (q (w 0x1012147c65b051e 0x244c40644059522 0x16b435c84051016 0x325c2f2847907ee) (w 0x242403e867b0832 0x24a42b686470cae 0x7c42a7828f0346 0x14ec345847d1402)))))) (q (q (q (q (q (w 0x69c2b0868d08ee 0xbac4f841a78dca 0x16ac2b684e883e3 0x15c44be428f825a) (w 0x122446a86e50da6 0x4ac53d42eb834e 0x69c0f88a3500de 0x4ba037c2eb0dca)) (q (w 0x4b41478571113e 0xbac0f88a3500de 0x1be0d3868d0dca 0x69c03786e5039d) (w 0x4ac296844a80df 0x1b4a095c06f0c7a 0x69c372812d13ca 0x15a4619412b8256))) (q (q (w 0x26a2037c06f0256 0x30c4a3412b83e6 0x28ac37b844a825b 0x73e0618a5e834f) (w 0x7c62d7861d0b79 0x2f32147c2fb1395 0x1f8a175c6e50a7e 0x30c25487eb07ca)) (q (w 0x141434582eb0f76 0x1adc09587af051e 0x1f9417d86e50c5e 0x1f820d3c1a70d1a) (w 0x1a34147c7e5048a 0x69c175c06f0fe2 0xfde109851e834f 0x6a20d3c68b034d)))) (q (q (q (w 0x14b435b41a989be 0xbaa202c6e5034e 0x20b403642eb8d16 0x18743bd447782fe) (w 0x1e0c37e85d30a1e 0xf9425380c7017e 0x1f9c3f1869f091a 0x2fe3f587e50fbe)) (q (w 0xf7c44f866d01ad 0x69c29686e50d6e 0xbac0f9833305d6 0x4242a984ce818f) (w 0x52c4d98609076e 0xf6c280814d028e 0x1574244866d08ee 0x1a3413b844500de))) (q (q (w 0xbac0f686b7018e 0x35e37281a70a5a 0xf6c06d811513b1 0x227c23b817d02fe) (w 0x120c2d3856b0a02 0x11140f686b701ae 0x14b4175868d04ee 0x1bc06381a70dca)) (q (w 0x36e06187e481af 0x44c0d881d30b4d 0x36c3f387dd01d2 0x31c3d780d70f76) (w 0x69c372852d0d1a 0x51e34687e50906 0x51e0a3811505d5 0x120c0a385671491))))) (q (q (q (q (w 0x51e0d3852d0dca 0x52e3f58bd50fc5 0x105c5cd887f099d 0x28d42b385030842) (w 0x14b434680c70aba 0xbac3728147034e 0x44c06f843083a7 0x1eec3d785f501b6)) (q (w 0x15740d8856701ae 0x69c296868d018e 0x74e0e986e5028e 0x1f943f588a50fc5) (w 0xcb42ce41ed8156 0x14b406b86e502aa 0xbac202866d034e 0x556175819d03a6))) (q (q (w 0x21fc267840903d9 0x140c0e9846f02aa 0x14b4346868b0ace 0x5560a380c7034e) (w 0x9dc34584ef017d 0x14b417580d70f76 0x1bc3f88147034e 0x18c205fc1550d1a)) (q (w 0x1b9403b848903ea 0x55427482eb00de 0x1be3468147018e 0x176440b814b0fc9) (w 0x14042d0866b0cc6 0x229c35b8619069a 0x13a420a806f017e 0x1eec06d814702aa)))) (q (q (q (w 0xbac346868b01ae 0x1ebc0d386e50a5a 0x9cc30b406f818e 0x122417f8676817f) (w 0x35e2868810818f 0x2b020a3c2210a6d 0x14c43dd414b865a 0x14e40b189a082ab)) (q (w 0x1a4c55641638a0a 0x69e29987ba833b 0x31720e9c48708fd 0x159c2d441ed890e) (w 0x187413542eb89ae 0xf2c27c86c284d7 0x1eea1e5c36d114e 0x1ba409544058306))) (q (q (w 0x1864063412b85f6 0x1b0c28286470f32 0x28740bd836d0b4e 0x1a4c374848903ea) (w 0x147431386a8818f 0x1086172845a82f7 0x2722218c56d0fe1 0x37c2c6811708de)) (q (w 0x276c20988230a9a 0x1fc222dc4d30be6 0x9e430b44778dbe 0x11fe10f803488f3) (w 0x129e46c85f50245 0xaaa148c2210521 0xad418944d79032 0x2b43ee42b5862a)))))))) (q (q (q (q (q (q (q (w 0xf043c082b5000e 0x1a0434a84570786 0x1ab458087c1134e 0xf9c37f40ad8a2a) (w 0x2b341bb8afb180e 0x1dec056810d0fba 0x2c043e089a708ae 0x1f9428a86ad0d2a)) (q (w 0x1f41108452815b 0xd2086c6ff00fe 0x11840218b63053e 0x1f7414a800f0f2a) (w 0x2de422c807d0fe2 0x434158837d06ee 0x11bc0cc80691922 0xc6c2c7858b0896))) (q (q (w 0x31cc1b683bd1772 0x1f9400387af054a 0x5342948b62821b 0x32440bc807d05ca) (w 0x1f9a14fcb7900ca 0x1eec0518c6f07e2 0xac414f40a38f5e 0x3c3d78c730d4a)) (q (w 0x14543bd871d0146 0x1eec15287e5000e 0x2b4564836306ca 0x1fc4148878e853f) (w 0xf1c4b1846f05ae 0x178c60386ff0b1e 0x2de40c142b580ca 0x324415a82b1053e)))) (q (q (q (w 0x434051800f00ca 0x31cc28a877b0e3a 0x1ebc5648363054a 0xd943dd87e5000e) (w 0x3244112410d815a 0xd8c1528c7300ca 0x1eec00387af1592 0x145406e87eb06ca)) (q (w 0xde214fc0ad0fca 0x1c5c34988f90aaa 0x138405187e70fe2 0x1ebc3dd851518de) (w 0x152c11287ea8147 0x186421042258a2a 0x3244112810d0f4a 0x28c0078065053e))) (q (q (w 0x1eec3d782a518e6 0x2b4564836506c6 0x1082051c7e5000e 0x2de414a8bef04de) (w 0x32440af87f10522 0x1ebc06980650d16 0x1ef2056c7e5000e 0x1f8c36c8c331246)) (q (w 0x83c11187eb01d6 0x4363f280a30fde 0xc5c064880301e5 0x128c343849104a6) (w 0xd41f084a912a6 0xdb44788043021a 0x3244131801102b6 0x1f9400387af01a6))))) (q (q (q (q (w 0x1f7405187ef0a0a 0xc8436c86d08023 0x2c00880358696 0x4605187ef015a) (w 0x1e5419086b31709 0x1fbc056800b0022 0x23c401a40118146 0x2c008818303c6)) (q (w 0x34c05187ef015a 0x463f280070f5e 0x4401ac4010fe1 0x28c3f787e5000e) (w 0xd2c0a2827c8023 0x57c3f888f1069a 0x19c02d844b0d16 0x1fbc06982630022))) (q (q (w 0x1f9400387af0146 0x1b646198bd88023 0x24405187ef0892 0x57c3f8807d0126) (w 0x632021c7e5000e 0x252410587e30db2 0x1f9c05c8c7306a2 0x112c1678263029a)) (q (w 0x57c3f587f10086 0x1c3d780a30fde 0x1f404880610fca 0x28c34587ee8087) (w 0x1fbc345804280b7 0x9ec00740438146 0x23c4030c34b1406 0x1e4345815f0fe2)))) (q (q (q (w 0x1fc2033c7e5000e 0x1a2c1a6815f11e2 0x19c0218077028a 0x1f9400380a30fde) (w 0x225c51540438022 0x44501800f04fe 0x1ebc5bc80430696 0x1f9405187ef000e)) (q (w 0x1fbc36c86b680cf 0x1c0af87f10146 0x2fbc03380798fca 0xd2c501800f04fe) (w 0x19e05187ef0022 0x1fbc2a2863d00f1 0x18bc3f740798146 0x9fc14e40918146))) (q (q (w 0x195430b40938692 0x1f94003815f0fe2 0x1e422580930122 0x1ebc0218b79112e) (w 0x1c03380a30fde 0xea403040438fca 0x1c0af87f10086 0x1fbc34580110fca)) (q (w 0x1b6400f40118146 0x17410f82ae803f 0x1fba021c07705ca 0x220c2a680a3003e) (w 0x57c3f880110f76 0x463f2800700b6 0x1c3d78979010d 0xdbc16c80d080b7)))))) (q (q (q (q (q (w 0x43ee8bfb0602 0x1c3d7805b038e 0x31d202dc3550fbe 0x1dcc18b85b30e42) (w 0x2fec180836f0e3e 0x1a2c3f580010fba 0x1ebc02d85070a26 0xdcc05187ef000e)) (q (w 0x1f9400887df06aa 0x141411780a480b7 0x9c40ca86d9067e 0xc5c2e6885306de) (w 0x1f741b78301062a 0x1f9400387af0002 0x28c3f780110fbe 0x7c01a401180b6))) (q (q (w 0x1c3f780110a9a 0x1322008c0a30fca 0x1fc200fc1070ade 0x14d422540358ad2) (w 0x1860ed87ba80b7 0x49446b84b50829 0x1de0ab87e480cf 0x119203cc2450fc9)) (q (w 0x18bc4b240918446 0x28e2fc81608127 0x1ef2052c02f1735 0x17402240ad85fa) (w 0x17646c83ba808b 0x4ba064c5f51199 0x17ec02340d185f6 0x34e17e8524808f)))) (q (q (q (w 0x118a079c6930d85 0x138c0774107891e 0x43637382f481df 0x372097c6a104d5) (w 0xbc07c40dd8a3a 0x55e223845c81f3 0x20ca0afc36511f5 0x16b43f941618716)) (q (w 0x5ae0b5806e8307 0x4da0c6c8f906f1 0x17a41ab413786ba 0x76e37087f0832b) (w 0x1fc210fc3a70fe1 0x195c3f842258d9a 0x94e32a87f0848b 0x1fc2131c65b0fe1))) (q (q (w 0xe5c3f8426b873a 0x9ee2b987f084df 0x1fc213ec39f0fe1 0xeac3f842918742) (w 0xa761d487f0852b 0x1fc214fc6e30fe1 0x1b543f842a58ae2 0xb3e36887f0856b)) (q (w 0x1fc216bc6d30fe1 0x1ae42be42f58d9e 0xcfe35c865e85fb 0xeda1aac6b90af5) (w 0x1ae42bf43578d72 0x5260a487ba86bb 0x1eea0b6c16d0f75 0x5cc3dd4145828a))))) (q (q (q (q (w 0x5360a687ba82e7 0x1eea1b7c5450f75 0x1a43dd43738a82 0x33606687ba80d3) (w 0x1eea1bcc5430f75 0x78c3dd41e583ca 0x7a60f487ba83c7 0x1eea06cc0d90f75)) (q (w 0x5dc3dd406580ca 0x5d60ba87ba82ef 0x1eea02fc05f0f75 0x75c3dd41d983b2) (w 0xe5e29787ba83af 0x1eea1cec53d0f75 0x5f43dd41eb83d6 0x6060c087ba82fb))) (q (q (w 0x1eea0bfc17f0f75 0x56c035417982f2 0x56e0ad81f680d7 0xd4491897f0db5) (w 0x181c2ff85a10346 0x47c12241f78906 0x98c167411f8c8e 0xe8615384e4873f)) (q (w 0x17621d3c9231631 0xe5c2d343a98bea 0x1a415743ab83d6 0xeee1148bf0876f) (w 0xad21e0c1490931 0x6b41aa43f18c8e 0xd42200c4cb06ab 0x9d613a84cd029a)))) (q (q (q (w 0x108606a86050965 0xc3a229c21f059d 0x37c439430f8be6 0x17c0bf44578a9a) (w 0x134421884c882ff 0x12fc3468b3088b3 0x23b222ec0070fca 0x17cc2934461865a)) (q (w 0x83c16082ae88c7 0x11a41b780eb032e 0x113437386b70a0a 0x112c3f187eb1866) (w 0xdbc35b41978fca 0x65e345819686df 0x65a226c5f5127d 0x7941ef419792c2))) (q (q (w 0x69c35b44658666 0x123e59e89e088d3 0x224c107810d07bd 0x1ebc17d80eb068a) (w 0xee428b80c30fd6 0x31a2086c06f0dce 0x1c1c05e876d0822 0x144c51d8a930eea)) (q (w 0x19f434180fd0946 0x170c54c85bb003a 0x186431b83e50bea 0x13bc373810d08d2) (w 0x65c34580ab00de 0x2f5a05ec7e50fc6 0x1fac4a684690c32 0x1b9c3f281970d16))))))) (q (q (q (q (w 0x2f605e806f0fc6 0x7a41418a5302f9 0x5341e8839906a2 0xbec23240fd8892) (w 0x2f634680bc821b 0x65e496835513b5 0x11ec1a2c63d0899 0xd1422543558896)) (q (w 0xd162f986e7124a 0x19cc16482810581 0x194c317809302d6 0xd14243847b0896) (w 0xd520b5c5f30dce 0x17cc0b5828190b2 0x5ae34680bd0dce 0x2f4373865306a9))) (q (q (w 0xb2605e85f30bb2 0x175c0498c310895 0xb2414085f30416 0x5ac05e86e70be6) (w 0x163c0e087ae8127 0x10d45aa843c82d7 0x1414237816a8417 0x1bc23486b7089a)) (q (w 0x290a0b5c0930dce 0x1b042c68c210d36 0x1f403f80a10362 0x253c267854d0aea) (w 0x10e45b584070012 0x196432384ef0836 0x82c27388c305f6 0x11142ec816b0cc6)))) (q (q (q (w 0x17cc373868b0126 0x286346806f017a 0x93c12388af11fd 0x177c37382fb0142) (w 0x2f42f985d90cb2 0x316c3738bbe8143 0x17cc2ec86590142 0x2860508333017a)) (q (w 0x121c33688af00f9 0x175c4c9807c82d7 0x3240b5420b8cb2 0x17cc1058679085e) (w 0xbec1ef83d70342 0x32605080bd0dce 0x19640d089b306ad 0xbec33983df07ae))) (q (w 0x7b435b84ff0732 0x24c2f986e70192 0xcb418f4093817a 0x2f4050841300de) (w 0xa0c0a840938126 0x3dc44900f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12282175553),(3,5704785945),(8,14227873857),(9,69825498636343),(12,1787947745307435021),(13,1044904939383906359),(15,972895729294237792),(17,105561505325101),(19,574470677118448055489123098668),(20,4077219947583219210121555514941525),(23,12953510041),(26,122610244370528),(31,9445777926757928804396),(33,129752103952428),(34,882786900556947500),(35,125906363637913),(37,15906676780),(40,572025876515356719),(41,572025878662881325),(44,1053963823135424608),(45,1053963823471042656),(46,140752857989164),(47,79724055724060),(48,95668316930076),(49,8707718989535453012012),(50,77524495597596),(51,1031434278112796774),(52,112709404557340),(53,918813498284212253),(54,918813498284212269),(55,2072672),(56,31133566489232894897692717),(57,31133566426178101530959904),(58,222654191878160),(59,116556755902524),(60,125358553686081),(61,8080543201828076249133),(64,237703832053142425012367704084),(67,10268188726),(68,468414498118836241),(72,129757741654149),(73,139101173964902),(74,8560081973354974461996),(75,1044936279761125521),(76,5192886188118604533581723072258145),(77,12819243169),(78,9445732885817342435424),(79,905324691178332204),(81,125907840344228),(82,1044945077666242735),(83,1769974583719051309),(85,15302459497),(86,140753327693969),(87,119989208389033215431745559),(88,2150190462048136690001355865268240),(89,382836206641291283),(91,101167352111230),(93,12856810190696427200103853170258948937207289456937635621871641),(95,1071986469458272300),(99,7932969226146306564192),(102,84122639949852),(103,110514207400032),(104,129755862540384),(105,140753461911697),(106,117108257234972),(107,1135023667216056444),(108,117107988668444),(109,116550178906133),(110,68726255427661),(114,572010482681241625),(115,2072660),(117,454914145604149284),(118,391858252256043027),(119,9445732875369163464800),(120,999920078253449367),(121,69827377872958),(122,84023517546409379762479112),(123,959369535638675603),(124,8449509611800073003104),(126,4462672394620764214885397276499996),(128,1153052360249057324),(129,314466089824223028444051767320),(131,53332421550148),(133,117658147291287),(134,140750441619484),(136,3837251568588969656337),(138,12953509984),(141,118210990202982),(142,88859885128367218314625058),(143,1076429586952806473),(144,162185079373900),(145,8560118009299960111148),(146,12282175574),(147,60480052568134),(148,824250548412547173),(149,12953264224),(150,3726656680789190877209),(151,4058765636908144353325),(152,106115624271968),(155,309512817402858210204609388560),(157,17946728136036408525537908886224830468),(160,4685752250888431706147),(161,905324692453490846),(162,102815008776220),(163,77378373754335464082112556),(164,102814740275228),(165,118210453495952),(166,120409073868828),(167,32040076413534074370039836),(169,172883715272957970601425167249064245780505),(170,121510733455388),(171,77379960313947288163975212),(172,549493036313665555),(173,7084274890716094791709),(174,106115624075417),(175,563009333559304221),(176,69822679752751),(177,8154420217127629488193),(178,68174016364568),(180,29319587342380859885043732),(182,88521089064988),(183,11602029742872475857151246355402650683817700065298),(184,8117540284307367256097),(185,121506437898268),(186,121506840551452),(187,121506035245084),(188,720660612707876892),(189,563017029335490605),(190,990879889287708700),(191,8117288053044708474908),(192,990876590350106652),(193,486445941273698309),(194,77379370009135779463561312),(195,563006032876888119),(196,572010485164466207),(197,571990141984718895),(198,14462819378017684144220),(199,1783494178694242364),(200,999917329072046176),(201,1031434828539699244),(202,2150190464164125894778475111825424),(203,65894390228326215200850017),(205,20937491124075682171474582873693413415),(206,572025879535558743),(210,105785658232683075817701406),(211,139103053766684),(212,77379369982108131633864800),(213,32039670540120756280557591),(217,247715023881969684),(218,71335183583358810579746910),(219,463924643527991334),(221,139101174423678),(225,138542827675677),(231,409874299294556185),(233,8781713156154645291153),(234,178677753790540),(235,88521357598748),(236,106113677910044),(237,17248559230),(238,106114751668377),(239,106115422740634),(240,968391031363149926),(241,88520954880028),(242,106113677860892),(243,88520954478620),(244,106113677795356),(245,88520417607708),(248,481942341511651364),(249,106113677860960),(250,106113677795424),(251,5192883708612338930402480419225696),(255,792727003912568876),(257,2576168109073461088155296690929694),(258,118781463152016709908611076),(259,15053106181177403474010),(260,6493974569610130817120),(262,172883715272957970601425144729415633281040),(267,252566065287064976206617321493),(268,11074297900),(270,1058471818325942316),(271,105015911309438),(272,102816082649132),(274,131406606360702),(275,116561655931021),(282,102816082591907),(284,91819019894886),(286,70125113998057620223762534),(287,12282290278),(288,70124486763715967778242662),(289,819750800901554279),(290,16040050790),(292,97926090784102505085403161),(293,477902588271589569223071047684),(294,70122383470058209267867673),(296,29319144566479895058849804),(297,16040943742),(298,896273507364388902),(300,61030076661810),(303,382836206574133256),(304,70124486759219518130684007),(305,16040452222),(307,138551351492653),(308,257522056869060610790890029060),(309,106115691372670),(311,106115691405438),(312,16980484140),(313,129204361715756),(314,102815276302364),(315,139102986444844),(316,129205167022124),(317,122610245099646),(318,106115691307134),(321,1053937981793255469),(322,128655344099495),(323,138542559223853),(324,9445804952206466089004),(327,125358554218623),(328,106115691176062),(330,105015911112830),(332,117108861214748),(334,105015911243902),(335,141300197212256),(336,47834259251231),(337,15906480172),(338,122606217838688),(339,15906725932),(340,1062946280492531756),(341,8707655929794820931628),(342,1062946280492335148),(343,1062946280089681964),(345,106115422871706),(346,1153052361390276734),(349,30226724546072329909936153),(350,1324092928687398946),(352,12953460780),(353,68725584339012),(354,10201243713),(355,14228324417),(357,71335257271255916770066476),(359,140753461821566),(363,140752388079742),(367,68726255214637),(368,309514026439371797875900268568),(369,106114751643692),(370,11879563308),(372,9298226494919463764013),(373,77379333097628834548940896),(374,1153027620231118892),(375,9445777926760680521824),(376,8449514106052240539692),(377,9445602263284059414572),(378,140753462083710),(379,414379000178384921),(382,1004422578033639551),(387,563005484933161020),(388,1135012671696379949),(390,125906430525484),(391,9445804952206466400352),(392,3837386676579804274711),(393,1765464384605634593),(397,129205368479788),(399,117659959025761),(400,131403116462125),(402,100064081748055),(404,954878033189175392),(407,7933059288241168408631),(412,563005484933062701),(414,9445602261634724921388),(415,1076488965479981159),(419,6309484598225279606834),(425,292766964819157017),(428,68723839295543),(430,1157563655585259617),(437,842269898281418796),(439,1153060608667131932),(440,1044961020786016300),(441,121510330736668),(444,139103053717532),(449,19042758622447779639853060),(452,69825498406943),(454,106115422945376),(455,1153027620230922284),(458,128654337433645),(459,121510732496924),(460,106115422699664),(461,1745020),(462,121509792972828),(463,140750240473214),(464,9445804951657180807212),(467,1153052360450842782),(468,15973531750),(469,77379443796107671557111836),(470,563003284097572889),(471,1044936278351585324),(472,1058442680462499884),(473,32039928803544990019239940),(474,38387896264766051968630826),(475,8707786537482548772892),(477,91812912111635),(479,3984965149814424313933),(480,1058448726634627100),(482,571990141984759850),(485,5192871323468699784115963019911290),(488,120409073803309),(497,8633945524039564083245),(499,436899744678412305),(504,1153043563149246575),(507,4021845121112090124306),(509,15369281580),(512,67405658196827444154982497),(514,990879888884989980),(521,118210990497894),(523,13423403111),(524,14362927207),(528,7969952814325564178460),(529,129205368479907),(530,828753600633151532),(531,53199008586589874149933100),(536,122609975935072),(539,15906586668),(541,574473094970082794893888233608),(543,972888033585070176),(545,222658218901580),(551,4686035991408851476525),(552,2150192938532899581043749792825372),(553,1153052359041409150),(555,968384427649130519),(556,968391027940376672),(557,64987622022541325113753625),(558,56523296277565177778937881),(559,3579060210200169652249),(560,106115624263782),(561,9445804932963335544934),(562,1153027619291340828),(564,1153060608667246620),(569,7859218300091178885268),(571,17248010336),(572,1071986469458370604),(574,14027432032),(575,7231790286613936906284),(577,14027399264),(578,114912455172192),(580,14026940512),(581,941364485729419361),(583,633901773379536958726848716836),(587,69826371133531),(588,129205166882860),(590,15369535532),(591,106115422871596),(592,125907503988780),(594,50583239368723),(595,828746453002010668),(597,1153052362329079852),(598,129205166456876),(600,125359158239381),(604,7969862739586519867540),(605,7416419867933875011680),(607,102815276777516),(609,572025878998425659),(611,1062975419294990380),(616,119311441764448),(619,584362711161498060632718368812),(620,1153051260939214892),(622,119311307448416),(623,119311307055200),(625,119310501748832),(626,9445804952206936621100),(629,977398780306587745),(630,977397680794959969),(633,1153052361859317804),(634,60818144147576305047976122420916830242),(635,14757800630218742456341),(637,106115624075360),(645,572010485097168925),(646,1135023664531472449),(648,68725584134173),(661,121510733455456),(666,121510330736736),(675,9298154428528259072097),(676,563006585048506404),(677,68726658211932),(683,8080642295316079976544),(689,563009333223596061),(691,122610245099616),(699,77380034150460429452451857),(700,1153051260468592684),(713,122610379268192),(714,122610378874976),(715,122609573568608),(716,141302210764896),(719,141301808111712),(720,9445732885817342951520),(721,8191345279406278180960),(722,9445732885817342558304),(723,9445732885816805687392),(724,9445732883617782431840),(725,9445723876418527690848),(730,968384431071985766),(739,117661167444070),(740,869299193364873260),(746,414377899861417989),(748,130857454583910),(749,130857454321766),(750,9445723876418057928800),(752,1071974922304405606),(753,436899745752399889),(759,1031442525658071142),(760,1031424930250555494),(761,15638012006),(762,1908838),(763,968384433957838950),(769,106113677393948),(770,121510329843740),(771,9445723874768790487136),(772,633892403614634591978979000416),(773,8560320671284668424328),(777,436889297707253777),(788,100064081485887),(789,65289853454955023696666717),(793,1153027619828269100),(794,563003834994483255),(797,1153041909586640992),(799,3726679198787327860765),(801,69826370822199),(807,1648378493828644910),(812,16040452198),(877,1053962173867958469),(884,17248559200),(887,130306959990909),(888,216056316706820),(889,218255339962372),(890,1697253593662491852804),(892,220459195646028),(893,217706389553168),(895,224853215133712),(899,3350793),(901,53332622934033),(902,215507366297616),(903,14757800630218742456338),(904,220455168622608),(905,15052948535398095282194),(908,3252501),(912,3252503),(916,14610226646838981910546),(918,3350811),(919,3837359656632313913361),(920,968384431072108646),(921,3350817),(922,986391133604241540),(923,3252517),(924,3285285),(925,198178726851264516),(926,3350821),(928,3252519),(930,3350823),(931,3350827),(932,572025878663045180),(934,4612172464368527310884),(935,3350833),(936,3187015),(937,3219773),(940,69825498669118),(941,3350845),(945,3252549),(946,3285317),(948,2576175538225186152380106398875673),(950,3252551),(951,121504424362044),(952,968378385838825619),(954,217710416576588),(955,69825297080375),(957,224307486343244),(960,216061149134924),(962,172883715272957970601425180759861584084996),(963,4612154448318535573549),(969,140750441865376),(972,69827377856604),(973,130299040931876),(978,68726725288027),(981,65289927187899670227787924),(982,563017029804990493),(991,7010591510956984156304),(993,563003285439995949),(998,8560320675682781962373),(1001,139101174456473),(1003,8560194579841018003609),(1005,436899746758729745),(1014,7969961822626277163154),(1020,436900842579345425),(1022,7969898772230957154440),(1023,1153051262348558529),(1027,828762948562387046),(1035,125357748199527),(1036,100067035111527),(1041,972895730502123622),(1054,855780697969082470),(1055,1433702),(1056,220701673461628944),(1059,68726725025851),(1060,572004985391734809),(1061,68726724976685),(1063,9445602261634255102097),(1064,3911115109376611991556),(1073,129207046316134),(1074,563003286043754525),(1075,130306959974460),(1076,1071984269093052518),(1077,4686036000755103006775),(1079,68725181472797),(1083,3579051173862111911956),(1084,131406605836410),(1085,292766964349378585),(1086,572010485164728352),(1090,3911115109377417396240),(1092,8449437544858575323238),(1093,1153052362061512897),(1094,1071986469257093216),(1095,56631627382820),(1097,12416393280),(1098,436895897662758932),(1101,11878793260),(1103,12953460894),(1107,106115691405456),(1112,68725651243067),(1120,572025879535296567),(1121,13289054310),(1123,105014837387408),(1124,12550619199),(1128,869297544769233046),(1129,1044936280432205960),(1132,1450028),(1137,572024229395619902),(1138,1044931881714614281),(1140,743153319124181090),(1141,563003285440069652),(1142,104465954168934),(1143,104465886789734),(1145,574464024742419781414476505113),(1148,572024229395660831),(1150,8560149538896942063752),(1154,69822948237334),(1156,95668317397088),(1158,468414498119122961),(1159,51682885672982),(1160,572025878662881309),(1162,35738288791561),(1163,69827377856572),(1165,59380540940324),(1173,38083487868852574695440400),(1174,968391031363125350),(1176,11678236689),(1178,83015275585556),(1180,752158319288533062),(1187,454914145604149268),(1192,486445391383535689),(1193,50583374045252),(1194,562985691710201881),(1198,50583374045204),(1199,436884902009765917),(1200,139103993077862),(1203,130855172620390),(1204,463926292795432998),(1205,391847256133091353),(1217,68725986779165),(1218,1648386740300103743),(1221,110513872101478),(1222,905324691983728793),(1223,69827377741886),(1230,29319845709387882234544132),(1232,69827377725500),(1233,47834460635158),(1237,7674638256168789745804),(1239,1153027619828269201),(1241,106115691372688),(1243,995415928669397190),(1244,110513871962265),(1245,131407546130650),(1247,104465954169007),(1248,1044961022464073892),(1250,633895425929192633554361434208),(1251,860274950338150547),(1253,1153051260469248096),(1254,8449509606851800621158),(1261,999917329072070758),(1265,38387305910397901178519568),(1267,9445732883618118344800),(1270,869299193969508512),(1273,999917878961954963),(1274,7932969247590541803664),(1276,118761685827679),(1279,968391031362732128),(1280,9445723876418326364256),(1284,563017030879158357),(1285,1076417492459208742),(1286,572025879401341013),(1289,423386199433338905),(1293,32039855012065095822385156),(1296,1153052362061512862),(1297,8560194570494498078865),(1300,50583239335955),(1302,38387305919409498479771664),(1306,106114550341728),(1308,38387305919409498815537198),(1310,571992890830970912),(1311,436895898602283033),(1313,3911115112128210075664),(1319,1157531219388579990),(1320,53332421550100),(1321,954852741401976978),(1322,69825297129531),(1323,572010484828872721),(1326,292766965087592473),(1330,572010485097603104),(1332,572025878931152925),(1333,1765480877145907216),(1334,65134747899657533583067453200170876932),(1335,139104127500332),(1336,436884902009765913),(1337,43827361269562908573114372),(1338,9445602261634725052560),(1339,122604070322238),(1340,32439284260889),(1343,2576128494387741050672339195822126),(1345,328780366661976081),(1351,4686022466316049661978),(1352,495452590436966473),(1356,486447590608248900),(1360,563017030140862524),(1364,102262970490925),(1365,3984965149814021595204),(1368,572024229194113079),(1371,15772082278),(1372,1071986469256953937),(1374,562996687229132820),(1375,563009333559140381),(1377,38387305919409498479984711),(1380,102262970523709),(1381,71335183583371458252169318),(1382,436884902009823263),(1383,869297544097849488),(1386,572010485164728400),(1391,4058752127208035762198),(1393,2576128492271936313337056757792784),(1397,887268507200036962),(1399,563003286043729945),(1401,38387305887873854989656080),(1402,4612172464368527310916),(1408,68725987041340),(1411,391843406298685448),(1413,391851654649405465),(1419,68726657876013),(1426,999917329072070854),(1427,869297544769233062),(1428,70125372288515545213755557),(1433,468430992672432175),(1434,162181052350480),(1435,7969822189595405746312),(1438,140754468831325),(1444,68726658211900),(1445,563009333223923732),(1447,684600474036846640),(1448,15369281682),(1462,572025878931316781),(1465,572024229798092847),(1471,1044936280432230533),(1475,69827377872990),(1479,32040260867454665727688722),(1481,436899746289295377),(1482,71939794175205103886893088),(1483,3726679198787327729689),(1484,102816686727343),(1487,8560194579841554874513),(1490,463926292661215268),(1496,314474552637028732027707572240),(1497,563005485268705340),(1502,9445804952205393264805),(1504,129205569806511),(1507,69827176415279),(1519,869297544165146778),(1520,572025878663061566),(1521,69822948237350),(1523,17946687566265440769844575520957063214),(1528,30239120105491),(1529,7084410011900531949695),(1537,999917329072046233),(1538,4612140932572992053308),(1544,572025878327173149),(1545,572025878662717469),(1548,14757773576730912636932),(1550,463922444504809545),(1561,16980484314),(1563,83015275585544),(1572,905319193217540233),(1579,125357748953229),(1581,106114550341785),(1585,954875284611965091),(1586,589330793883374830065117896774),(1588,79792941346134117385961476),(1592,499933647189983279),(1595,38387896255756103330775116),(1597,138550947881021),(1598,968374536876777616),(1601,12752216091),(1603,572010483352567839),(1605,563003285440004155),(1623,562985691710226461),(1624,563003284097843229),(1628,38387232159456451948437542),(1629,68916889258320926084333709),(1631,91813382119446),(1632,1837537374759501869),(1635,391847256401567769),(1636,130307900006554),(1637,3837283095438648614929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19da050c1ad01e1 0x112a05ec63d0902 0x9f403e80bd12c2 0x9141678291113e) (w 0xea205ec6e70126 0xbd405e827b082a 0x227c13e807d08c6 0x24c12282cf0522)) (q (w 0x98c15a40bd8dce 0x17d411f825a8193 0x164c0d78a2081e3 0x5462fa82f5059e) (w 0x15425d84b1087d 0x1ba4445416b89c6 0x1f20d0c5ff0906 0x13c0d6c29104fa))) (q (q (w 0x6be169833f04c2 0x186428283650d61 0x16540648a3483db 0x10c40c840c98dd2) (w 0x8c424a80ec8417 0x84c3cf87410de6 0x246c0fd82bf0ca2 0x20bc4b4840b1522)) (q (w 0x54420b85ad0416 0x11dc30c806f1036 0x3b41b3886681db 0x119c17486010c22) (w 0x20c2076c60500de 0x186428280ed0ac6 0x542076c60500de 0x3b421b4231848a)))) (q (q (q (w 0x10c417a40ed8a56 0x141455587e4848f 0xf943f2424f8c32 0xbd2076c0ed049e) (w 0x3b43f1424f89fa 0x3b440b823081db 0xe5a076c7eb08ee 0x186422585050ac6)) (q (w 0x3b4316804b08ce 0x112a076c06f0fde 0x9f4064423188ce 0x17fc07640c9946a) (w 0x137435880d68503 0x26c14a85a90612 0x11dc1d382a5056a 0x1064067806f0906))) (q (q (w 0x11dc33c86190a0a 0x11dc0a880ed0906 0xa9415a409b854e 0x26c17f889f035a) (w 0x11dc11882810cf2 0x11dc12780ed0906 0x26ec04dc477048e 0x1f9c17b87ae81af)) (q (w 0x32417587e50a0a 0xe5c29584830fc2 0x3b406b84fd01de 0x32623b809b04c6) (w 0x3bc06481ed0a19 0x35c27e852b072e 0x11dc076809b04c6 0x1bc3f7409b80de))))) (q (q (q (q (w 0x186428287990193 0xd9403b40d78136 0x3be377809a81db 0x19dc27e82fd0449) (w 0x10120a8c0d70b52 0x1a3403c41ed98ae 0xd342f0810a8463 0x1f74000823f11de)) (q (w 0x1f72085c36d06f6 0x93e1b6837b11de 0x1fba0f6c1ed0841 0x32ec20242318462) (w 0x8f611e8c5a8503 0xb3a164c2210695 0x1052169c24503b6 0x49a174c5d9048e))) (q (q (w 0xd8443d42eb881a 0x9ee13d84ea85eb 0xb4a17ec43105ad 0x9ac16742ff835a) (w 0x106c20b864e8613 0x1c2c03a8ae30f46 0x13242a686c1178e 0x6d203ac8f90996)) (q (w 0x80a0dac46f0b0a 0x238c067420391f2 0x81a1a2c4b50832 0x278c37f8621077e) (w 0x1ba1aac55f0ab6 0x12c632435791c6 0x1f84170849d11b2 0xb8608785fb0256)))) (q (q (q (w 0x32bc1b0c12b0fc1 0xf943f284df0842 0xd54486808907c2 0x157c17087eb0b5a) (w 0x1b1432386490c9a 0x17ac2058be101e6 0xd5c3f783450fc6 0x1fbc29086028113)) (q (w 0x1f94282806f0c12 0x1f7442487de85c3 0x1f9c3d789b3114e 0x169c26884df0912) (w 0xdb44c7854d0b4a 0x1f9c4b587ae868b 0x16ac180843109be 0x12243ef87dd0b4e))) (q (q (w 0xdb40d6826f04d6 0x1ebc07484c086af 0xac03543a98fba 0x1f72015c2ad0552) (w 0x3a43f5836d01f2 0x102c56f812701e6 0x1f8c03787ef0bd6 0xefe02f807c81f3)) (q (w 0xb22203c1450699 0xa5420342c9853a 0x101e17c81ac852b 0x1f2210c1f5135d) (w 0xb8c53a442f83d2 0xcf619e81d903d2 0x2b7c1f8c54d07e1 0xbfa21ec36d0982)))))) (q (q (q (q (q (w 0x113612286790912 0x1f2233c0e90631 0x32a0a2c399028a 0x1012065c003000a) (w 0x19da1ccc37300d2 0x80a240c3db0b2e 0x121e34985090aa2 0x12462d380ef0ced)) (q (w 0x213a0a8c1510b55 0x271c00744b1913e 0x17c032807d07b6 0x9cc0ba817702e6) (w 0xb041d882a9055e 0x9ce13782d682ef 0x421d8c14d0699 0x3540f644bb8d1a))) (q (q (w 0x27b20f6c60509be 0xb2403e44cd8582 0x139e10f831a89c3 0x75e0f181d709c1) (w 0x11320f1c26f0695 0xbec2fa834b853e 0x102c4c28ade889b 0xf52270c0e912d6)) (q (w 0x2e640a281e905f2 0x3bc0fb843e87ab 0x16820fbc57900aa 0x26fc51a40ef81de) (w 0xa7c3c9826b065a 0x13e630c80d089d7 0x118e0ed846305fd 0x101214ec29d073d)))) (q (q (q (w 0xefe14a82c9077e 0x1406164829500f9 0x143613a8149001d 0x79c23b860703d9) (w 0x2e4202450f8c0a 0x101406c850c8a3b 0x17c0f5817f01b3 0x1f7c164829500fa)) (q (w 0x138e27185dc8a3f 0x94c15285930741 0x149e151844a8a4b 0x4061d081010895) (w 0x56a123c253048d 0x14ac05085a5013a 0x13444f382470896 0x11b204ec43108b2))) (q (q (w 0x94c22586db0546 0x56c01a808f0202 0x28630384830346 0xa7422585350351) (w 0xc1a0adc63b095a 0x16c05041a98a46 0x1642d0405b806a 0x1374241805b13ce)) (q (w 0x16e12284aa80b3 0x26aa0f6c1e703d9 0xb9403e805f090a 0xa560f382950592) (w 0x79c02f804f0411 0x14043ef404f91b2 0x13e02787dd06b2 0x1ac43f186191395))))) (q (q (q (q (w 0xd9429088d9180a 0xa2027c7ef009e 0xa648481250662 0xb1c3f28001009d) (w 0xe74225404f88ee 0x272a183c3970413 0x1f82077c48301de 0x1e1a027c7eb009e)) (q (w 0x138a1cbc5ed07ca 0x242423b87e302d6 0x99c1988397016e 0x230a0b5c7e10fd6) (w 0x106c1f2841500e2 0x1c4014881a80e3 0x20bc1338331016e 0xa63f587e102d6))) (q (q (w 0xa425a812504cd 0x1f84163804f0fca 0x13e01a85a68053 0xa2021c043001d) (w 0xa9c2bc402980de 0x143c014407180b2 0x49626f81f6816f 0x6dc5a485110335)) (q (w 0x16b420b820b0fce 0x1f7c3f1815b0352 0x1fac0148359024a 0x11dc3f080b706ca) (w 0x21c18582670fde 0x8fc2ed40b78fc2 0x2dc3d74125848a 0x18141ac851e816f)))) (q (q (q (w 0xf458387e682b7 0x1f8c4208477013a 0xddc0ad81bf021e 0x6fc4aa83530792) (w 0x2820b5c15b06ca 0x11dc07780590a4a 0x5ac26e815b11b2 0x53c3c34059821e)) (q (w 0x1aac34b8339162e 0x1682050c3630c46 0xc3c1d380d7054a 0x53e2418477048a) (w 0x2dc014802300b1 0x36202cc7ef0fc2 0x14041a6805f03d6 0x1f7442387df043e))) (q (q (w 0x22c43ef40d98c0a 0x47c228845318f6 0x105c10587e70816 0x15e402d87e30156) (w 0x36430c861b08ee 0x1fac014849b0fba 0x53a06cc7e100b2 0x2842f380ab09ba)) (q (w 0x1f843f580290936 0x47c16740a181b2 0x27403887e70fc6 0x43c4aa836d08ee) (w 0x24ac33f82a080e3 0x255416f86ab0fce 0xb6416d8477013a 0x188c1b2810f05ea))))))) (q (q (q (q (q (q (w 0x1fac3f0805900e2 0x1fbc05080b70052 0x14d4500402980de 0x1c630183da80b3) (w 0x2762f285e70695 0xd5a050c2630341 0x19dc0a884e90136 0xa7c19984890342)) (q (w 0x6b40fa8291113e 0x10840148431044a 0x26e01481ad053e 0x169c1d582530411) (w 0x227c14f84890922 0xa40d681f50522 0xc043ee40b78136 0xd7c15482650682))) (q (q (w 0xdb43ef82570d32 0x35c33d842101ae 0x9bc14f84890b4e 0x7d4148889f04d6) (w 0x2dc04d8029035a 0x12243b785a681b3 0x2dc06c862306ce 0xa7c0d681f50136)) (q (w 0x1f8a04dc7eb0052 0x1f94205867f0176 0x3a448783a9097a 0xa7c2a684310fce) (w 0xad43d787dd06ce 0xa7c1c740b784c6 0xd421b40bb8052 0x28d413182b50902)))) (q (q (q (w 0xa417d829f0176 0x180c05b8a348177 0xa7c19980bb09f6 0xbec04e844d0136) (w 0xa409887eb0052 0xa601484eb0136 0x1c204dc2c100e1 0x1fba04ec2fb053e)) (q (w 0x112a014c06f0052 0x75412440b7829a 0x170c2de85190b5e 0xefa05dc7a50e9a) (w 0x87c1d840d983ae 0x4c606a80d8823f 0x53e2c786191571 0x1264007817308fd))) (q (q (w 0x55422584af0782 0x1f7c098827506e6 0x21c3f1835900aa 0x14340bc413181aa) (w 0x14040eb805f008a 0x2bd435883e11592 0x35406c87de82a3 0x3540a8850501b3)) (q (w 0x5463d7815f108e 0x554225825308f1 0xd643ef80d906e6 0x5440adc619010e) (w 0xadc0cc884082a3 0x257c65888651726 0x54428d81c706ca 0x57c09841518f5e))))) (q (q (q (q (w 0x2102098c15b0f5e 0xadc28d8acd07ce 0xd940e383c91962 0x1ebc0a88131010e) (w 0x12b422541318022 0x1f7c1b9815502a3 0x179c043835901b2 0x23640a7815e81b3)) (q (w 0x3640e3851b048a 0x4c43d785e70bca 0x1f8401487eb0022 0x55422540d98fde) (w 0x14340c0813186e6 0x17d425683af029f 0x9e40a7415580be 0x179c1218427084a))) (q (q (w 0xb2402f81550b5a 0x1f7c13a85010532 0x23641858359066a 0x53e00387e5021e) (w 0x112092c5f50249 0xd34225850d07fa 0x87c08f829909ce 0x462022c2750a02)) (q (w 0x1e7404184f50196 0x1d045d98781110a 0x63c52e8b330e32 0x29c41e18b491602) (w 0x179c0228c7b0fbe 0x53c3ee81250b5a 0xa40e687eb075a 0x1f8406c80070fca)))) (q (q (q (w 0xfac55540458fde 0x47e01e888481b3 0xa402284bb0fc1 0x53e0008266808b) (w 0x4920aac7e1008a 0x73413387e300e6 0x4ea039c3630f5e 0x84c34b86950a32)) (q (w 0x179c2a486ab0d62 0x106c3ee81250b5a 0x4424d802300e6 0x5543f783630c46) (w 0x11401487eb0fc2 0x8c25d80288047 0x23f413040238fc2 0x1ce3118abe808b))) (q (q (w 0x1042b280850b11 0x1192020c7030f22 0xccc37383d9080e 0x354239412583ca) (w 0x98c3cd86728277 0x17fc4c68261041e 0xccc01782fb03b6 0x5563f5802300aa)) (q (w 0x56e14884b10359 0x4943f1863f01cd 0x8c3f581550052 0x1fbc039810c824b) (w 0xa43f5812503b6 0x7741ec41258046 0x294a0aac15b07ae 0x9f41cf400d801a)))))) (q (q (q (q (q (w 0x68c217415b8dce 0x9bc14e83db05ae 0x94c225415f83b6 0x1b9c1b784690ce6) (w 0x10e401b825e82d7 0x49c097840910a2 0x4be2d686470cc6 0x4bc16780d30359)) (q (w 0x17fc0b58c3309de 0x84c1f083eb0fc6 0x246c2dd89510422 0x179c0dd87dd0b5a) (w 0x1b9c34687e505f6 0xf9408383f681a7 0x28a42ff87e3174a 0xbec30c8b3d02d6))) (q (q (w 0x4be373868d0fca 0x4bc0af80d30fbd 0x102069c7af05f6 0x294408c81b30de2) (w 0x145c5cb845f094a 0x84c34687e501b6 0x1ebc0e0891b0422 0x8c09280d30fba)) (q (w 0x102097c7eb0052 0x73c08c83ed014e 0x2e5c22f80c3112a 0x29e407381c10a2e) (w 0x59c14d8168814f 0x4d43f280db0a0a 0x9bc1a6868d0d6e 0x4bc30c80a70fbe)))) (q (q (q (w 0x1ebc0e086e70fba 0x4943f5802301a6 0x4a419140a78052 0x9ac19683090c8e) (w 0x1fac37385e7014e 0xbec0af40a78046 0x49619683d481a7 0x1cc16f80d30fbd)) (q (w 0xa43f580a70fde 0x7a40d640a78046 0x8f2094c3d707be 0x1fda097cb37113e) (w 0xbec2314135805e 0x7a417f4167848a 0x29c05e802282d3 0x5ae42587de814f))) (q (q (w 0x1fac311802301a6 0x10ba0b9c0a70fde 0x24b43f3418183b2 0x1fba0ccc0df01d2) (w 0xa43f580a700e6 0x4bc099407382e6 0x2ef2053c0550be6 0xb04094817704a6)) (q (w 0x5d40d6838e825f 0x57c09782cb00be 0x1b9c138827702b6 0x4be01180730582) (w 0x4ce537836f0895 0x118a0adc2c108c9 0x1f20b9c2450582 0x29cc0d6417583b2))))) (q (q (q (q (w 0x4bc3f7419b86da 0xbb40f781ac825f 0x8c19986e70c66 0x8b450541a380e6) (w 0x1040cd86f1059e 0x225452880170d0e 0x4645cb8a3f0366 0x1f7406d81c105ee)) (q (w 0x16b42f384a50f5e 0x1fac05e85170dce 0x8c0dd80290046 0x1fbc09781a30fca) (w 0x17cc3eb40178736 0x76c16081288083 0x1ebc19980228253 0x1cc0118129025f))) (q (q (w 0xbcc4c187de8347 0xa4011807303b6 0x68c09787af002e 0x122c12b83b6825f) (w 0xd3a0d1c6770ce6 0x12dc206416d82da 0x1c3409387f90c26 0xc6418b822f130a)) (q (w 0x1e742d68689015e 0x18643b6878100b6 0x1aac0c78b491766 0x1c3a0c7caa11602) (w 0x854002822d08ce 0xfbc3b387650e7a 0x246c0c185bb0d12 0x1f8c0b985ad0bce)))) (q (q (q (w 0x2e3c1dd85da8367 0x17d412285af0b62 0x17b448d85bd0b86 0x5fc1a381fe836f) (w 0xe3c1b681ad00be 0x1c3a0ddc2c103b6 0xf407480e10e22 0x12ca0e3c1190226)) (q (w 0xa9c05c844b04f6 0xad41f081c70546 0x98c2dd86890346 0x5a403e85ad0562) (w 0x6c40ec81e9079a 0x17b40db820f0376 0x141428c81b30836 0x28243d286a90fca))) (q (q (w 0x29e4180869903b6 0xcb40af87df0fba 0x5a608782c10252 0x11bc1ed81b10b1d) (w 0x76c05684d9035a 0x10740ca40ad8582 0x6c42c7858b08ea 0x6561f4819b07b6)) (q (w 0x68c1ed826302e9 0x83c157805f035a 0x2b43f18195111e 0x1a9c30d862100b6) (w 0x29e40c781690c32 0x57c3ef86990602 0xb040ed832d0fba 0x1fac03980230252)))))))) (q (q (q (q (q (q (q (w 0x16e0148017025e 0x9bc577854d05ad 0x5c039c9830fbe 0x76c014812f00b6) (w 0x76c0aa40178046 0xa605787748047 0x1fb202dc83f0f55 0x104c269819707a2)) (q (w 0x161c5618126815b 0x19ec339846f0c8e 0x18943f18b3d0bfe 0x246c5d281f10c32) (w 0x2f42f3806f0dce 0x4a617d80170fd6 0x1f7c059824b1905 0x1a0434d869f10a2))) (q (q (w 0x4be34687e5017a 0x21443b5864905d5 0x16b409781590de2 0x1f8405e868d0fca) (w 0x1bc00987eb0462 0x80a097c0170fde 0x110434e85510a0e 0x1bc34687e5025e)) (q (w 0x362097c0170fde 0xeca06cc5130c4a 0x254430c861d167a 0x556109821107ca) (w 0x1e4c19681d90285 0x5543f1812f0fba 0x4a410782110426 0x179c34687e501b2)))) (q (q (q (w 0x1ebc3f5806f017a 0x1f843f786e7021a 0x1f8206cc0170462 0x572029c01700a6) (w 0x1f7c3f384d50972 0xbc3ee884b0026 0x28243f280d503ca 0x5c3f586230d26)) (q (w 0x17da086c0d900a6 0x2ac2da80410066 0x2aa019c7eb0bce 0x1f9c3f585e7015a) (w 0x10600b87dd0026 0x4fc117861314d9 0x21443958bf101c2 0xed437c87811436))) (q (q (w 0x60c2dd82110516 0x1a4c50485ad0a92 0x1e6428c85091096 0x1fac3118017122e) (w 0x8340708612825f 0x16c463b8b8f0287 0x1fac2de81f10b86 0x50c4284155802e)) (q (w 0x50e00b87eb18ee 0x38411986131669 0x72c128415f97e2 0x192c0af86f482d3) (w 0x50c0b485af0c1e 0x84c14682970516 0x2b43f181550422 0x3943f38041025e))))) (q (q (q (q (w 0x28243f287dd0026 0x1e6428c85090d26 0x1ebc48b884b0fbe 0x3643118017021a) (w 0x2e640c040418fd6 0x4361c88124815b 0x188c42587df0082 0x10606c80530fd6)) (q (w 0x1fac2f3898b0155 0x245c1b1836080a7 0x4963f58623002e 0x263c063854d05c1) (w 0x14141b68345114e 0x1f8430184fb0dd2 0x1e6442587df16da 0x3643f58623024a))) (q (q (w 0x29fa020c041002e 0x4e44dc87e3171e 0x50430682290b96 0x1ddc32187590686) (w 0xc041e2818b17c6 0x59434f835b070a 0x1fbc05e85e70082 0x43c3f582310fc2)) (q (w 0xbc3ee40d9802e 0x5c11887e101b2 0x145c061899c81b3 0x1ebc10980e70382) (w 0x1fac3f7804101b2 0x36409480e681b3 0x5c11887e10fde 0x10400b87eb14d2)))) (q (q (q (w 0x1bc53487ee81b3 0x5c3f5804101b2 0x1cac09f80b28083 0x2412059c6f910a2) (w 0x21da06cc77708ae 0x4ea073c0c30382 0x29ac4c7412583ca 0x16d401880a68253)) (q (w 0xc644985f709b6 0x492053c14f0fc1 0x231c01541258666 0x56c176863303de) (w 0x9dc37387d302ae 0x4be166833e8057 0x1f843f782710055 0x8bc3ee402b9126))) (q (q (w 0x6e43b687930df6 0x163c20681b10396 0x11bc09385cf15aa 0x1f8c14484d90c8e) (w 0x14142d685e70f5e 0x9c413b86e70126 0x1fbc00b80410fd6 0x10444d802b0fc2)) (q (w 0xae020802a8127 0x30c0d381770265 0x141410784a90f5e 0x9c413b86e7091e) (w 0x1fac1f285ed0082 0x24c01587e10fde 0x5c03c80411136 0x26dc20084c48057)))))) (q (q (q (q (q (w 0xae01587e48127 0x5a099c75b06d1 0x95421d4139851e 0x1cc426d80330b5a) (w 0x8a4009800f0fce 0x27c3ee812311a6 0x1fac2ff80551372 0xccc02082c1002e)) (q (w 0x32e42084033805e 0x6340fd8c69063a 0x1e0439d87070ed6 0x7434381ab040e) (w 0x251c251810702b2 0x18843ee88f912a6 0x3ac50485b90c36 0xcc3f185ed07ca))) (q (q (w 0x1fac020810f005e 0xac28a80170d26 0x9b454740338272 0x4f41b4864d045a) (w 0x1d1c3ad81270ba2 0x80c1038ac30e5a 0x1042d685e7090e 0x145400b80dd0d26)) (q (w 0x4cc103409f8fd6 0x1043f3848701b2 0x3743a480130d26 0x145400b87990c36) (w 0x186c514809f0fd6 0x1d243cc80e701ca 0x145400b87eb0f5e 0x11bc3ed409f8fc6)))) (q (q (q (w 0x191c3268675145a 0x18841018ac3024e 0x1fac50486190c36 0x4ce28a80170d26) (w 0x1ebc099898b0fb9 0x1f8c02082c10bfe 0xac09c8033013e 0x1f7204fc01700f2)) (q (w 0x1324547800f020a 0x153409e836900ca 0x8540c68b9703f2 0x1cf43ad87af0fce) (w 0x7410387810e5a 0x41c4a982650152 0xaa447c89470946 0x186430d8621055e))) (q (q (w 0x30142768a09041e 0x27c20d83e501d6 0x1a4c3f580790066 0xb040158515002e) (w 0x1f94019c0410272 0x2a624f85c8813f 0x1ba429a847d1389 0x1f7c2ab815081d7)) (q (w 0x5c268832f01d6 0x20f2075c5f50082 0x1f7c1b685c9028e 0x1f9c20a884911e6) (w 0x236400b85f501d6 0x2a2075c6e90082 0xcbc3ef80c7114e 0x2c2a054c0170082))))) (q (q (q (q (w 0x102c07c84c10d7e 0x3ac05487e701d2 0x4543ee80170fc6 0x3ba054c0c90f5e) (w 0x2a426e81a110f2 0x236400b80c90d26 0x2a609586e90082 0x191c33b83a10a4d)) (q (w 0x15342cb85670d82 0x5c268801f098a 0x31ec51e40eb8082 0x5c077c7e10fbe) (w 0x22c66541078362 0x6a428883c915e6 0x1fac2f381c3195e 0x88416a408b802e))) (q (q (w 0x192404580610267 0x25a454882290c8e 0x1043f087e30816 0x6c400b87eb0b5a) (w 0x4e608387af0fce 0x35c2818349084d 0x122404784e50202 0x1b1403e86470a9a)) (q (w 0xdb41d283a301e6 0x1bc07581070272 0x16b402088d90d26 0x5c3f585e7082e) (w 0x122405f8c7c811f 0x112c32382a70742 0x13142a685670d82 0x134402c801f0996)))) (q (q (q (w 0x22a00fc0170082 0xd54058408b837e 0x19dc2378429007a 0x11443cc86190c42) (w 0x2a4432386490116 0x1f843f18b730816 0x16b4349806f0fce 0x7c3f585e7002e)) (q (w 0x1a4c24d8417011e 0x5c3d7804111b2 0x27cc1278a76803f 0x58c013800f020a) (w 0x1f84077845d011f 0x236434987eb00de 0x1042fa80170f5e 0x13440d8801f047e))) (q (q (w 0x3ae1d18132817f 0x21ec0cf89311081 0xdf4127837f0386 0x191c32c80f300c2) (w 0x1f8405f841512ce 0x8fc02087af00de 0x3240548017003e 0x112c2958184817f)) (q (w 0x2fc2e384d100b2 0x2a4064801f156e 0x192403f8354803f 0x3cc362807d0c9a) (w 0xdb41d283a30fce 0x166426281070272 0x16b420b86930b3e 0x1663f585e7002e))))))) (q (q (q (q (q (q (w 0x5c3ef83750fc1 0x45c288811e817f 0x4060df81c30352 0x1a41cc836b0531) (w 0xdfc080831b0896 0x1043f587e10fc6 0x2fc1b680170f5e 0x1b044c78bc70c92)) (q (w 0x131406f854d0ace 0x105c34984d10996 0x306202cc059002e 0x243437c811907d2) (w 0xef424a8493007a 0x2dcc4c78c1d0162 0x192420586930bce 0x5c3f585ad1522))) (q (q (w 0x38c0658b8e807b 0x444486871b0232 0xd5437c81c9122a 0x188401e86bf0ab6) (w 0x22c22887990d5a 0x2dcc2058a910c92 0x16b434987e10fc6 0x1f9c3f585e7002e)) (q (w 0x1ebc24d8059007b 0x1f7c25f808e80b3 0x1a4c02087e10986 0x2364268823f002e) (w 0x1642e380410bea 0x10446c806f003e 0x23ca00fc0a90192 0x1f9c3f087dd06f6)))) (q (q (q (w 0x17d420a80170f5e 0x1f744fc8ab080b3 0x105c26886930fc2 0x32fc2ed4069802e) (w 0x3cc264864701be 0x1f74558837b0a9a 0x134400b86930fc2 0xf2034c0690bea)) (q (w 0x1a402c87af0936 0x2a4064806f003e 0x10d42b386da803f 0x3aa01ec4dd164a) (w 0x15342d180610476 0x10407986c50c8e 0x3a02cc0170d26 0xcac013810504ea))) (q (q (w 0xf420485d10452 0xf602c836d0636 0x1f7c077817114a9 0x1db432382ea80c3) (w 0x6a430c87750cea 0x70c48b85111692 0x18401e80170fd6 0x236403787e102c6)) (q (w 0x120c20d80170082 0x16b425a85ff09ba 0xf63f589ff0bce 0x7ec2ad81210579) (w 0x191c07985cf0d82 0x186430d86210cea 0x10d41f0888f0b76 0x1fac2d685e70832))))) (q (q (q (q (w 0x1f82030c0170d26 0x20c08b40698152 0x93c1bf884101be 0x6fc4aa887b00a2) (w 0x14600b80410386 0x14402c81491191 0x58c25f8027001e 0x18411f84c30fbe)) (q (w 0xc2c01e80690fce 0x10446c80c900de 0x120c00b80a90f5e 0x9e00f85ff09ba) (w 0x60c27884551435 0x19d430c86a90b76 0xdec07986470c92 0x16b434987dd1562))) (q (q (w 0xf600b87eb0bce 0x236424d89ff0fc2 0x17fc241841b0082 0xf624d803c80a3) (w 0x1f9c3ee837b0499 0x1f8401e80598f5e 0x120c2ff802700a2 0x10446c801f0836)) (q (w 0x7e06480170152 0xc2c05480870fc1 0x18a44c74027803e 0x5c20b8c030a9a) (w 0x1461b281ec807b 0x18600b886b010d 0x22201ec051007a 0x22604387e706f6)))) (q (q (q (w 0xf403080170d26 0x7c064806900a2 0x24e412e403d804e 0x16b42f3888f041e) (w 0x20fc5f9834c80a3 0x12b407b844b0e6a 0xfcc04383590fbe 0x1f840288095001e)) (q (w 0x33c20483e1004e 0x1fac06480170152 0xfe402088d90bfe 0xf426f8055087e) (w 0x194007401f803e 0x9e0be84050292 0xe3a01ec6e70c65 0x1643f04051914e))) (q (q (w 0x18632680f280b3 0x7c1474065870e 0x224c01e4069802e 0x1e402081f30fde) (w 0xf60348017003e 0x1ba4179886f0fbd 0xf403480410666 0x1ebc09687e2807b)) (q (w 0x1e62045c5210fd6 0x148400b808b09f2 0xf6034803d0192 0xf4034c01f0fc9) (w 0x190c070816e807b 0x212453c89050eee 0xf9402882c30fbe 0x68424887e30912)))))) (q (q (q (q (q (w 0x3cc4c786470a9a 0xccc1b687af01ba 0xb0437483df07b6 0x180c02087eb0fba) (w 0x5c0648693007a 0x7c03c87e1022a 0x31c453401f802e 0x7e00f8068807b)) (q (w 0x7a028c49f0289 0x632019c49b0066 0xc43f140698aa2 0x1a437c40318fce) (w 0xda431087570ea6 0x1fac35687990a96 0x5c349801f0082 0x1e604f801e80d3))) (q (q (w 0xccc3f384d500b5 0x4c03c80d503ca 0x1ebc3ee801f002e 0xcc09a87b280b7) (w 0x5fa045c05b0616 0xf4c0078327016a 0x9410c81311366 0x201c0788ab708c2)) (q (w 0xb04196823f067a 0x9602d80410116 0x135420b80930501 0x7c00b87e7024a) (w 0x1f7400980d503ca 0x9403c8017003e 0x963d7802f0f5e 0x1f4110816d0559)))) (q (q (q (w 0x7640f482e3114e 0x1ddc15f876880b7 0x5c00f864317c6 0x1fac2a5806900fb) (w 0x16f401083ee8117 0x1d8c37c85af1532 0xcc3f587550eae 0x2a3c05787288043)) (q (w 0x1f4306825901c2 0xcc1808643120a 0x5c00f80e50d26 0x29ac32580f280fb) (w 0x1be4208872f0e22 0x1d5c3a980210eda 0x10448b83690eaa 0x5c00f80e50026))) (q (q (w 0x8cc1c583168043 0x1a142d880e117e2 0x5c3f585bf04d2 0x140fe8784811f) (w 0xcc020808f042a 0x5c00f87eb0d26 0x23400c8118811f 0x8cc16e80390632)) (q (w 0x1fac07280411762 0xe0018017003e 0xc1c58c7101e5 0x7408c4003802e) (w 0x16fc00ec0150033 0x31dc04780030d0a 0x1dd400b86930fd6 0x1dec3a787450e7a))))) (q (q (q (q (w 0x924397820c8007 0x1d8c3b684110006 0x31dc3ba85810b06 0xcc010861b0d4e) (w 0x5c3f580130d26 0x22c284807d0a32 0x1c4c3444003803e 0x170410a800503fa)) (q (w 0x1fac019804107de 0x72c2c18128800b 0x1702010c01f002e 0x140108249003a) (w 0x1d8c39b86f90b5e 0x1d543ab87530eb6 0xcc020891706d2 0x146400b80130d26))) (q (q (w 0x7c045850900fa 0x163f580030bda 0x7605784f70225 0x16c1cc80b702f9) (w 0x1f8a01cc7df095a 0xe405c81130332 0x186430d8c770b06 0x1f400185ed000a)) (q (w 0x22c28285090a32 0x7c3f586930082 0xe1dc8025002e 0xc444478015022d) (w 0x4c019840d0492 0x1fac2f38017003e 0xec00c888e802b 0xc14379801507d2)))) (q (q (q (w 0x8400e86890606 0x1dd43c087630eda 0x4c34980330df2 0x14243f585ad002e) (w 0x1d5a00ac01f0a32 0x80410a83690e72 0x246c0c185cf0c86 0x186c5a48649076a)) (q (w 0x16b400b86930082 0xa200cc7eb0bce 0xe1448286350eb2 0x543cc80690c42) (w 0xcc00185ad0032 0x7c3f580250772 0x1e43f787dd002e 0x5e405a8a4e8007))) (q (q (w 0xf4c14c800f00be 0x17d41208b7f1366 0xb0400b823f11da 0x66020832d067a) (w 0xcb41c880ad0999 0x32c561811c803b 0x37c08986130ff2 0x26cc26681d90f7e)) (q (w 0x1fc0e5871b0e86 0xcc44286f90886 0x7c196830b0082 0x1fac2d68017004a) (w 0xed419d80f28043 0x1a4c30d8b490c92 0x963f585ad002e 0xe2428485190041))))))))) (q (q (q (q (q (q (q (w 0x743ef802500ca 0x5c00f80530082 0xdb40d884cc8053 0x5c2a887590b16) (w 0x1884010801f0082 0x19401280290f32 0x6400e87df0712 0x1a4c00f87eb00a6)) (q (w 0xe0018041002e 0x663f389db0fc5 0x1fbc01980030fc9 0x8649a88d08007) (w 0x104015837904ed 0xe00186a5003e 0x2e1c00cc54d0031 0x1042558647033a))) (q (q (w 0x5c01987e5003e 0x5c1188810804b 0x1f8446087dc8053 0xd7402084ab0c8e) (w 0xc0148017003e 0x143fa402b8c32 0x15dc42040058006 0x23642fa805908b6)) (q (w 0x1f9400f8041002e 0x584323810f0066 0xdec0728b4f01e6 0x43c00281cd0fba) (w 0xa400b801f06ba 0xf1a002c02b0006 0x160c0798be70572 0x14643158ab107c2)))) (q (q (q (w 0x78405587990a12 0xdec00987e709aa 0xcc3f287e10fba 0xa4349801f0fd6) (w 0x143d780170006 0xc3f040058056 0xf0c35385e28057 0x2dcc51687810626)) (q (w 0x1f741bd898f0eb2 0x14349801f0056 0xa43f586210c36 0x3ca01cc0170006) (w 0x1f741bd80150c92 0xc01480170f32 0x5600280390056 0x13543cc8aeb0c55))) (q (q (w 0xac00a87af0112 0x1a4c00f80330fca 0x16b400b80030052 0xe43f580050bce) (w 0x1601987e50d1a 0x93c00ac0df0c25 0x191c079849715e6 0xd7402084ab004a)) (q (w 0xa4310861b0c32 0x5c3d787eb0006 0xc2c043801f0056 0x3d2012c02b000a) (w 0x2ec4390808314ae 0x1a9c3ba8a71190e 0x734310861b0a12 0xe63f5801f002e))))) (q (q (q (q (w 0x11bc51c84d90fc5 0x2dcc01c858b0b1e 0xc2c02087af039a 0x1a4c00f835d000a) (w 0xac30d8619002e 0xc01487eb004a 0xac002830b010e 0x238c323810a804b)) (q (w 0x2ac22d87e7033a 0xa434980330fca 0x1ebc00f81cd0006 0x263a01cc0170056) (w 0x1a4c00f88e30032 0xb94472403b802e 0x93c06f819f022e 0x1f8c10785f30076))) (q (q (w 0x73401980410176 0x5c3d787eb003e 0x2104204872e8077 0x191c00f804112ce) (w 0x263c07982b90ab2 0x5c3d78029169e 0x23a412e4053803e 0x221401b85f50b5e)) (q (w 0x67c309811705ca 0xdfc1be824f01be 0xa64013803b00a6 0x8fc3ef8039097e) (w 0x130c01987e50082 0x1e6428c85090a0a 0x1401587af039a 0xc0148017003e)))) (q (q (q (w 0xac00080250fd6 0x1d442064027800a 0x19243b08127033a 0x7c0198a1b0492) (w 0x210201cc7eb002e 0x15342ac84cf002a 0x238c5a7898f0fce 0xa4349801f0082)) (q (w 0x30da00ac0170f5e 0x1f9c09384cf083e 0x7c2a685550d7e 0x106c20b87eb002e) (w 0x192423a8af28077 0x5401d86c10b1a 0x106c20b869316e6 0x60c2d685bb0072))) (q (q (w 0x142428c87eb0bce 0x7c0e680250f32 0xa400b802b0f5e 0xac00080270006) (w 0xcc3f2868d000a 0x2bbc43e80188003 0x7c28d80170382 0x54c3ee40038002)) (q (w 0x1e64238861b15de 0x1ebc0e080030b1e 0x146c00b86930fd6 0x852001c001003e) (w 0x16fc0fd81190182 0x290c12485d1010a 0xcc02080171586 0x40e087eb0b5a)))))) (q (q (q (q (q (w 0x1cf43ba8763003e 0x21942858153040e 0x146c34981c10b1e 0x179c00b801f0002) (w 0x18843ee87af0fd6 0x1fac00187990c36 0x400f851b002e 0x1a343f780330fca)) (q (w 0x10a001c0330fca 0xe4411b814b0ee2 0x1f7c59386190fce 0x260c196879910fa) (w 0x70402087ef0a36 0xc00b801f0002 0x1f943f0868d0f5e 0xc9401840038066))) (q (q (w 0x17b42f3801f002e 0x3ec03a40058fd6 0x10425384bf001e 0x5626a801f002e) (w 0x80c4dc8ac31271 0x16b400f80170fc6 0x29ac03040198fd6 0x163c3c084751472)) (q (w 0x18842a5850b10ca 0x7c28d80170f32 0x2212012c7eb0002 0xdb43ac80f30c9a) (w 0x940d881c502ba 0x4c3f380150032 0x260c3ef81890a96 0x1e6431086930666)))) (q (q (q (w 0x400f851b002e 0x1f743f780050fd6 0x163f0868d0006 0x1f84002802f0005) (w 0x2444118400380f2 0xc00f80170002 0x2001c5b70003 0x9bc04e40058d1e)) (q (w 0x17f400040138fbe 0x5e1fa8000802b 0x200cc68b0001 0x17ec000401f807e) (w 0x9e0258000804b 0x2014c5c50001 0x18e4000402b87fe 0xce11180008063))) (q (q (w 0x201cc21b0001 0xbc4000403b8c5a 0x1061868000807f 0x2021c3710001) (w 0x874000404b96a2 0x166444800080a7 0x202dc49d0001 0x244000405d80ba)) (q (w 0x196250800080c3 0xaea034c5ef0001 0x270400040038006 0x1e64e6800080eb) (w 0x203ec7cd0001 0x13cc00040838be2 0x11e0238000810b 0x2043c4c70001))))) (q (q (q (q (w 0xfec00040898326 0x23630580008117 0x2047c2ef0001 0x19c00040918ffe) (w 0x6051800080cf 0xb4a049c1b50b0d 0xccc011409584de 0x7c1e78b9e8047)) (q (w 0x3c0458063159e 0x1a408d82cd050a 0xaa4113802d10d2 0x22c1608087055e) (w 0x7e22480050bea 0x10c031c227055d 0x7e00f831e8087 0x1fbc3ee844f0fbd))) (q (q (w 0x534159409d8fca 0x143f78c1301fa 0x27e002801f013a 0x28e3f28a0d0fdd) (w 0x1404f80a98c32 0x18408d800e813f 0x13240ef810880c3 0xc7c030800509da)) (q (w 0x27c27f84fd07a2 0x1400f809d003e 0x6a00fc0050152 0x100a00dc7dd0bea) (w 0x1f7a030c08700fa 0x31243fe401b8036 0x1a441182d101fe 0x136c2f988690826)))) (q (q (q (w 0xb041998060813f 0x111404480050bea 0x318c1414061803e 0xf8c1a883930052) (w 0x304c0a685f5069a 0x112422280050fde 0x1f411c80588153 0x27c05440598bea)) (q (w 0x7c030831f0036 0xbec02c4061804e 0x18400d83d10666 0x18c043401f803e) (w 0x166002808b0582 0xaa400b86150895 0x21a404582c1010e 0x10dc02c801f0be6))) (q (q (w 0x2030c31f003e 0x112c00b847b1652 0x17d4209806910c6 0xc0c115831480c7) (w 0x1e0444280b314d6 0x15440498a6480d3 0x175417d806980d2 0x17d403187e302d2)) (q (w 0x187c14d87af0fba 0x1d2450488f90526 0x304c3f2851502f6 0x1fbc19b80050d26) (w 0x1404e8061003e 0x7445ca401f80c2 0x229c079807f0c8e 0xee40ae82fb06da))))))) (q (q (q (q (q (q (w 0x1a4c47c81e5021e 0x17d4031ccc10e66 0x14545048c130206 0x43c1dc80050fca) (w 0x7c03087ef0d26 0x40c031401f8036 0x1a4c08783b91412 0x1405140618a2a)) (q (w 0x7e18f801f0c32 0x18e00280110fc1 0x19200fc019003e 0x143f2407d82e6) (w 0x1f0c04a87de80ff 0x7c03f807d0fde 0x1f600b8028803f 0x7a043c45f0005))) (q (q (w 0x151a00fc063017a 0x1ba41e5407580ea 0x24e349838d09f6 0x1dac0628205042d) (w 0x157c1c5840f0102 0x3a4509824d1346 0x24c3f74081891a 0x24e00f86030bea)) (q (w 0x1ebc04080d90fcd 0x1a4c00287e50836 0x20404e80888103 0x1fbc00283b90bea) (w 0x7c04987dd0fbe 0x2364565825c8103 0x9c02a8483019e 0x99c00387af0116)))) (q (q (q (w 0x143f285f50fc2 0x59c040c01f0102 0x61c14a87de8127 0x1f743f780070f5e) (w 0x143f287e104ce 0x1e00f80810126 0x229c12680c70fcd 0x1ebc2fa84fb06da)) (q (w 0x7c30187dd0fde 0x6e00d801f0256 0x19203bcc7b00ed 0x6e003801b04ce) (w 0x212032c2c50fc1 0xba2040c24508ee 0x1c00d824508ee 0x19ea003c01f0bea))) (q (q (w 0x1ba424182c1004e 0x1e6430c80588037 0x1f94290801f0036 0x17d400280ed0fc2) (w 0x143f285211822 0x1132003c0070fde 0x99c0404059803e 0x1e003801f00b2)) (q (w 0x1a021c0270085 0x262c003c01f00de 0x1e40258096803f 0x294196841513ea) (w 0x7c11f85f51186 0x1416387e1000e 0x19c02a8082803f 0x1fbc07687e080b3))))) (q (q (q (q (w 0x1c02c801e80cf 0x9d41218a22800f 0xb04045849f00a2 0x1f200fc007002a) (w 0x14604580150546 0xd4200ec01d003d 0x51417c8a23072a 0x5342248015046a)) (q (w 0x90c1ca8bde803f 0x3c44f804d04ba 0x112400a801f00f6 0x12c003814d07a2) (w 0x288c0a2401f87a2 0x542258bc10486 0x14745a5404b800e 0x5c014861908d6))) (q (q (w 0xb9c17c8144802f 0x600f80010096 0x78c1e786930795 0x112c5cf827f0846) (w 0x604202801700da 0x40058235001a 0x7c00a849b0a2a 0x5424d80750fde)) (q (w 0xc840e94001803e 0x2f04664814506a2 0x54007814907c6 0x1fc00080330072) (w 0xe0a000c10d003a 0xc6418b870b045a 0x132c26280df0a9a 0x10cc21687e7018a)))) (q (q (q (w 0xf8401f895311d6 0x186415480291032 0xc0451486991412 0x543ee87af0fbe) (w 0xb0400385150116 0x36000807f0fde 0x2aa455086990fbd 0x403f800d0fde)) (q (w 0x26cc0c084cc801b 0xcb412d8b9f0476 0x3400a82c10116 0x1f7c1438c8a801b) (w 0x1fbc03f800d0002 0x57417d80448003 0x1c00a833300aa 0x6000802f03ca))) (q (q (w 0x272006c0150035 0x169c2258035003e 0x1ba406b803b0062 0x1430180d10906) (w 0x408a8001001a 0x23c01d844a8003 0xc3ee40179396 0x12d400287af0fca)) (q (w 0x843ef40038002 0x1ebc0e080c31306 0xc00087e5065a 0x1f72001c7ef000a) (w 0x6e3f287af010e 0x146c06d895d0fcd 0xc00287e50f5e 0x39c41240038002)))))) (q (q (q (q (q (w 0xc3dc8001000a 0xd9c3a487e48007 0x1400080230112 0x1f92001c7ef0006) (w 0x7600280010a42 0x1a4c00087ad0019 0x5a000c003003a 0xbec51a80d7009e)) (q (w 0x120c14f80a101a2 0x1fbc00080150006 0x15c12e40018032 0xac154805f1032) (w 0x9c02d808b055e 0xe00382fb0002 0x3604580250085 0x1a200ac0010582))) (q (q (w 0xa4c30f829b02d2 0xbec006817b050e 0x3942ea8619004a 0x1a4c28a87490036) (w 0x1f743f187af0146 0x1fc24d80010fde 0x5e24d8014801b 0x4343ef401b80fe)) (q (w 0x268400d83670f86 0x3403f87ef0a2a 0x1f7c0128060801b 0x186400b87c306ce) (w 0x1fbc28a89a10f32 0x96c11384d6802f 0xbec045805b004e 0x1c0008333004a)))) (q (q (q (w 0x3400b807e803b 0xc00a400d8032 0x1ca00ac0250007 0x5e3f787af03b6) (w 0x22141c0822f0629 0x11bc27081a50396 0x1e0404887910f3a 0x2c0458b86190c4e)) (q (w 0x2aa40b5830114f2 0x17ac3d780d30fbe 0x1c0ed80010fc6 0x6c00687ef0fba) (w 0x60200dc00d002e 0x9417d83dd014a 0x9ac0ed8001065a 0x3400b801b001a))) (q (q (w 0x26412981ae802f 0xccc01282fb07ba 0x6e00381db0002 0x6c04c826318b5) (w 0x4199802505f6 0x5c006800703b6 0x3600c8017005e 0x56c04d89b30005)) (q (w 0x1ba402e8489004a 0x1f9406d8abc8007 0x1ebc360854d0322 0x7200bc7ef0d26) (w 0xc00b802f000a 0x16c44683e10c8e 0x940008417004e 0x1c2001c00700de))))) (q (q (q (q (w 0x1ba422787df007a 0x1f7200bc06f0fde 0x1f9417d80170f26 0x5e3748603000a) (w 0xd9c356852100fd 0x1fbc3498003002e 0xe00687e700de 0x90c155800b00d5)) (q (w 0x974196881905a2 0x122421580370082 0x19cc04783e108de 0x9402d805d0116) (w 0x1c16080270dd2 0x5e0de8a828017 0x2c2c1d486bf01f1 0x1f8c3d787dd0816))) (q (q (w 0x3408a80070002 0xe006812b0006 0x2e006800b0029 0x6b422584890755) (w 0xa7c21882fd048e 0x3a421e8cc6802b 0x4c00a87e70816 0x43f185eb053e)) (q (w 0x4e00384eb0fba 0x5c3ef8301026d 0x36c139836d0a42 0x82c21882fd0fca) (w 0x43f1829f082e 0xdb41f84015800e 0x3a458583a915be 0x4c00a87e70816)))) (q (q (q (w 0x23c27587dd0016 0x1ebc2f5802505f6 0xc14f80010fc6 0x1fba000c007001a) (w 0x3409580010032 0x1f92001c7e10003 0x2e000800500ca 0x18a006c001014e)) (q (w 0x135c12e40138002 0x1c0458049005a 0x15404640158016 0x11142248403067e) (w 0x5e00280070016 0x100c1558447025d 0x1e0028007044e 0x1c02880530895))) (q (q (w 0x17433a8477002e 0x4c00a800f0652 0x9404588d900b6 0x3a003c005004e) (w 0x236419880470246 0x34003800b004a 0xc1c0be40078032 0x5241e081e7019a)) (q (w 0x14005807700ce 0xca402e40018002 0x423b800500b6 0xc00880070012) (w 0xc800d000a 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h26 h28 h44 h56 h58 h59 h60 h64 h84 h90 h94 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u120 := (R (R (R Z4030 u26 26) u56 56) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4057,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z823 1),(R Z1759 u97 97),Z2700⟩,⟨(R u7 Z339 7),(R Z1070 u69 69),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨Z529,(R u57 Z1248 57),(R u101 Z2317 101),Z3351⟩,⟨(R Z703 u94 94),Z1564,Z2437,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z903 84),Z1831,Z2770⟩,⟨Z386,Z1106,Z2135,(R u57 Z3123 57)⟩,⟨Z577,(R Z1388 u89 89),Z2348,Z3425⟩,⟨(R u71 Z739 71),Z1589,Z2482,Z3823⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z958,(R u37 Z1885 37),(R u120 Z2795 120)⟩,⟨Z451,(R u7 Z1149 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z625 u5 5),(R Z1469 u157 157),Z2373,Z3501⟩,⟨Z771,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3972⟩⟩,⟨⟨Z288,(R u84 Z1021 84),(R u101 Z1936 101),(R u120 Z2887 120)⟩,⟨Z496,(R u84 Z1209 84),Z2264,(R u120 Z3299 120)⟩,⟨Z665,Z1514,(R Z2404 u39 39),Z3632⟩,⟨Z794,Z1712,(R Z2645 u123 123),(R (R Z4019 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1765,(R u37 Z2712 37)⟩,⟨(R u7 Z343 7),Z1080,(R u120 Z2057 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z540 u67 67),(R Z1256 u26 26),Z2332,Z3372⟩,⟨(R u7 Z710 7),Z1569,(R (R Z2457 u44 44) u176 176),Z3743⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,(R (R Z1843 u44 44) u164 164),(R Z2776 u56 56)⟩,⟨(R u1 Z396 1),(R Z1124 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z593,(R Z1392 u123 123),Z2354,Z3445⟩,⟨(R u71 Z746 71),Z1594,Z2486,Z3866⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1000 84),(R u101 Z1901 101),Z2817⟩,⟨(R Z461 u26 26),(R u71 Z1167 71),(R (R Z2219 u105 105) u123 123),Z3246⟩,⟨Z631,Z1487,Z2377,Z3545⟩,⟨Z775,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2606,(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨Z293,Z1028,(R u101 Z1940 101),(R u120 Z2894 120)⟩,⟨Z503,(R u120 (R u84 Z1215 84) 120),(R Z2273 u124 124),(R u120 Z3310 120)⟩,⟨(R Z675 u142 142),(R Z1521 u26 26),Z2411,Z3642⟩,⟨Z798,Z1728,Z2650,(R (R Z4027 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,Z871,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2729 101)⟩,⟨(R u71 Z363 71),Z1089,(R u57 Z2074 57),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨Z547,Z1355,Z2339,Z3386⟩,⟨(R u7 Z719 7),Z1580,Z2462,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z938 u3 3) u20 20),Z1852,(R u120 Z2783 120)⟩,⟨(R u1 Z405 1),Z1129,Z2161,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z597,(R u84 Z1428 84),Z2362,Z3472⟩,⟨Z758,Z1600,(R u57 Z2497 57),Z3948⟩⟩,⟨⟨Z185,(R u84 Z1005 84),(R u37 Z1907 37),(R (R Z2830 u39 39) u56 56)⟩,⟨Z473,(R u71 Z1174 71),Z2250,(R (R Z3259 u123 123) u125 125)⟩,⟨Z641,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2385,Z3560⟩,⟨Z779,Z1641,(R (R Z2618 u59 59) u179 179),Z4005⟩⟩,⟨⟨(R u7 Z304 7),Z1051,Z2022,(R u120 Z2906 120)⟩,⟨(R Z514 u3 3),(R u120 (R u84 Z1221 84) 120),(R u37 Z2278 37),Z3319⟩,⟨Z683,Z1555,Z2418,Z3661⟩,⟨Z802,(R Z1735 u33 33),(R u84 Z2677 84),(R (R Z4033 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4109,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z891 84),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2753⟩,⟨(R u71 Z367 71),Z1094,(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3415⟩,⟨(R u7 Z725 7),Z1584,Z2471,Z3810⟩⟩,⟨⟨Z152,(R u84 Z947 84),Z1867,(R u120 Z2791 120)⟩,⟨Z440,(R u7 Z1139 7),Z2185,Z3211⟩,⟨Z605,Z1448,Z2368,Z3493⟩,⟨Z765,Z1606,Z2548,Z3958⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1017 84),(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨Z484,Z1184,Z2256,(R u120 Z3292 120)⟩,⟨(R Z651 u69 69),Z1504,Z2392,Z3603⟩,⟨Z787,(R Z1655 u94 94),(R (R Z2641 u113 113) u123 123),Z4012⟩⟩,⟨⟨(R u71 Z321 71),Z1058,(R (R Z2035 u39 39) u56 56),(R u120 Z2910 120)⟩,⟨Z522,(R u84 Z1225 84),(R u37 Z2290 37),Z3324⟩,⟨(R Z699 u94 94),Z1559,Z2427,Z3668⟩,⟨Z811,Z1753,(R u120 Z2685 120),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4059,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z825 1),(R Z1760 u97 97),(R u37 Z2703 37)⟩,⟨(R u7 Z340 7),(R Z1072 u69 69),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨Z531,(R u57 Z1250 57),(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨(R Z704 u94 94),Z1565,Z2439,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z906 84),Z1837,Z2771⟩,⟨Z387,Z1109,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨Z579,(R (R Z1389 u89 89) u123 123),Z2349,Z3427⟩,⟨(R u71 Z740 71),Z1590,Z2483,Z3824⟩⟩,⟨⟨Z178,(R Z969 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2799⟩,⟨Z453,(R u71 Z1161 71),Z2201,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z626,(R Z1470 u157 157),Z2374,Z3505⟩,⟨Z772,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3973⟩⟩,⟨⟨Z289,(R u84 Z1022 84),(R u101 Z1937 101),(R u120 Z2888 120)⟩,⟨Z497,Z1210,Z2267,Z3300⟩,⟨Z668,Z1515,(R Z2406 u39 39),Z3635⟩,⟨Z795,Z1724,(R (R Z2646 u113 113) u123 123),(R (R Z4022 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1773,(R u37 Z2714 37)⟩,⟨(R u7 Z344 7),Z1081,(R Z2059 u103 103),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z541 u67 67),Z1341,Z2333,Z3382⟩,⟨(R u7 Z713 7),Z1571,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,(R (R Z1844 u44 44) u164 164),(R Z2777 u56 56)⟩,⟨(R u1 Z398 1),Z1125,(R u122 Z2155 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z594,(R (R Z1393 u89 89) u123 123),Z2356,Z3446⟩,⟨(R u71 Z748 71),Z1595,Z2487,Z3868⟩⟩,⟨⟨Z182,(R u84 Z1001 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2821⟩,⟨(R Z465 u26 26),(R u71 Z1169 71),(R (R Z2220 u105 105) u123 123),Z3247⟩,⟨Z632,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2380,Z3546⟩,⟨Z776,Z1637,Z2613,Z4000⟩⟩,⟨⟨(R Z295 u69 69),Z1032,(R u101 Z1941 101),(R u120 Z2897 120)⟩,⟨Z505,(R u120 Z1217 120),(R Z2274 u124 124),(R Z3313 u124 124)⟩,⟨Z679,(R Z1525 u26 26),Z2412,Z3644⟩,⟨Z799,Z1729,(R u60 Z2655 60),(R (R Z4028 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4105,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1799,(R u101 Z2736 101)⟩,⟨(R u71 Z364 71),Z1091,(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1358,Z2340,Z3388⟩,⟨(R u7 Z720 7),Z1581,Z2463,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4157,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z940 u3 3) u20 20),Z1859,Z2786⟩,⟨(R Z410 u137 137),(R u7 Z1132 7),(R Z2165 u105 105),(R u122 Z3196 122)⟩,⟨Z598,(R u84 Z1437 84),Z2365,Z3475⟩,⟨Z759,Z1603,(R u57 Z2499 57),Z3951⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1008 84),(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨Z477,(R u71 Z1175 71),Z2251,(R (R Z3260 u123 123) u125 125)⟩,⟨Z644,(R (R Z1499 u89 89) u125 125),Z2386,Z3599⟩,⟨Z780,Z1642,(R (R Z2619 u59 59) u179 179),Z4009⟩⟩,⟨⟨(R u7 Z314 7),Z1053,Z2026,(R u120 Z2907 120)⟩,⟨(R Z515 u3 3),Z1222,(R u37 Z2281 37),Z3321⟩,⟨Z687,Z1556,Z2420,Z3663⟩,⟨Z803,Z1749,(R u120 Z2679 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4112,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z894 84),Z1818,Z2758⟩,⟨(R u71 Z368 71),Z1096,Z2117,(R u57 Z3116 57)⟩,⟨Z573,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2345,Z3417⟩,⟨(R Z728 u143 143),Z1585,Z2472,Z3816⟩⟩,⟨⟨Z156,(R u84 Z948 84),Z1868,(R u120 Z2792 120)⟩,⟨Z441,(R u7 Z1145 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3225⟩,⟨Z609,Z1449,Z2369,Z3495⟩,⟨Z768,Z1608,(R (R Z2562 u58 58) u178 178),(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨Z284,(R u84 Z1018 84),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨(R Z490 u90 90),Z1196,Z2258,Z3293⟩,⟨Z652,Z1508,Z2394,Z3604⟩,⟨Z788,(R Z1656 u94 94),(R (R Z2642 u113 113) u123 123),Z4015⟩⟩,⟨⟨(R u71 Z330 71),Z1060,(R u120 Z2049 120),(R u120 Z2911 120)⟩,⟨Z523,(R u120 (R u84 Z1226 84) 120),(R Z2299 u173 173),Z3325⟩,⟨Z700,Z1560,(R Z2432 u103 103),Z3670⟩,⟨(R u1 Z814 1),Z1754,(R u120 (R u84 Z2686 84) 120),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),(R Z1761 u97 97),(R u37 Z2706 37)⟩,⟨(R u7 Z341 7),(R Z1075 u69 69),Z2055,(R u57 Z2927 57)⟩,⟨Z535,(R u57 Z1251 57),Z2329,Z3353⟩,⟨Z705,Z1566,Z2444,Z3706⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,(R (R Z1839 u44 44) u164 164),Z2772⟩,⟨(R u1 Z389 1),Z1121,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨Z581,(R (R Z1390 u89 89) u123 123),Z2351,Z3430⟩,⟨(R u71 Z742 71),Z1591,Z2484,Z3825⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z997 84),(R u101 Z1891 101),Z2804⟩,⟨Z455,(R u71 Z1163 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z628,(R Z1471 u157 157),Z2375,Z3506⟩,⟨Z773,(R (R Z1630 u64 64) u160 160),(R Z2590 u113 113),Z3974⟩⟩,⟨⟨Z290,Z1023,(R u101 Z1938 101),(R u120 Z2889 120)⟩,⟨Z499,(R u120 Z1212 120),(R Z2270 u124 124),(R u120 Z3304 120)⟩,⟨(R Z673 u142 142),Z1516,(R Z2408 u39 39),Z3637⟩,⟨Z796,Z1726,Z2647,(R (R Z4025 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z859 u89 89) u113 113),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨(R Z360 u136 136),Z1087,(R u57 Z2067 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R Z545 u67 67),Z1352,Z2335,Z3384⟩,⟨(R u7 Z714 7),Z1572,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z1848,(R u120 Z2780 120)⟩,⟨(R u1 Z401 1),(R Z1126 u94 94),(R u122 Z2159 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z595,(R u84 Z1425 84),Z2358,Z3449⟩,⟨(R u71 Z749 71),Z1597,(R u57 Z2490 57),Z3941⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1002 84),Z1905,Z2824⟩,⟨Z467,(R u71 Z1171 71),(R Z2221 u123 123),Z3257⟩,⟨Z635,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2382,Z3548⟩,⟨Z777,Z1638,(R (R Z2615 u59 59) u179 179),Z4001⟩⟩,⟨⟨(R Z296 u69 69),(R Z1046 u5 5),Z1957,(R u120 Z2901 120)⟩,⟨Z509,(R u84 Z1219 84),(R Z2275 u124 124),Z3317⟩,⟨Z680,Z1553,Z2414,Z3645⟩,⟨Z800,Z1732,(R u60 Z2661 60),(R (R Z4029 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z885 u20 20) u26 26),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2742 101)⟩,⟨(R u71 Z365 71),Z1092,(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,Z3390⟩,⟨(R u7 Z722 7),Z1582,Z2465,Z3756⟩⟩,⟨⟨⟨Z87,Z4160,Z87,Z87⟩,(R u84 Z944 84),Z1865,Z2788⟩,⟨(R u65 Z424 65),(R u7 Z1135 7),Z2170,(R u122 Z3201 122)⟩,⟨Z599,(R (R Z1443 u90 90) u124 124),Z2366,Z3488⟩,⟨Z761,Z1604,(R u57 Z2503 57),Z3952⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1009 84),(R u37 Z1910 37),(R u120 Z2834 120)⟩,⟨Z479,Z1177,Z2253,(R Z3262 u123 123)⟩,⟨(R Z646 u69 69),Z1502,Z2388,Z3601⟩,⟨Z782,(R Z1653 u94 94),(R (R Z2620 u59 59) u179 179),Z4010⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1054,Z2029,(R u120 Z2908 120)⟩,⟨(R Z519 u3 3),(R u120 Z1223 120),(R u37 Z2284 37),Z3322⟩,⟨Z693,Z1557,Z2421,Z3665⟩,⟨Z804,Z1750,(R u120 (R u84 Z2680 84) 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1819,Z2760⟩,⟨(R u71 Z369 71),(R Z1100 u150 150),Z2124,(R u57 Z3117 57)⟩,⟨Z574,(R (R Z1367 u59 59) u155 155),Z2346,Z3420⟩,⟨(R u71 Z733 71),Z1586,Z2479,Z3820⟩⟩,⟨⟨Z159,(R u84 Z950 84),Z1869,(R u120 Z2793 120)⟩,⟨Z444,(R u7 Z1146 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3226⟩,⟨(R Z621 u5 5),Z1451,Z2370,Z3496⟩,⟨Z769,Z1609,(R (R Z2563 u58 58) u178 178),Z3963⟩⟩,⟨⟨Z285,(R u84 Z1019 84),(R u101 Z1933 101),Z2847⟩,⟨(R Z491 u90 90),(R (R Z1204 u20 20) u56 56),Z2260,Z3294⟩,⟨Z655,Z1509,Z2395,Z3610⟩,⟨Z790,Z1657,(R Z2643 u113 113),(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1064,(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨Z525,(R u120 (R u84 Z1227 84) 120),(R u101 Z2304 101),Z3327⟩,⟨(R Z701 u94 94),Z1562,(R Z2434 u103 103),Z3689⟩,⟨(R u1 Z819 1),Z1756,(R u84 Z2689 84),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4063,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),(R Z1763 u97 97),(R u37 Z2710 37)⟩,⟨(R u7 Z342 7),Z1076,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨Z538,(R u57 Z1253 57),Z2330,Z3359⟩,⟨(R u7 Z707 7),Z1568,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z915 u90 90),(R (R Z1842 u44 44) u164 164),Z2773⟩,⟨(R u1 Z395 1),(R Z1123 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178⟩,⟨Z591,(R (R Z1391 u89 89) u123 123),Z2353,Z3443⟩,⟨(R u71 Z745 71),Z1592,Z2485,Z3854⟩⟩,⟨⟨Z180,(R u84 Z999 84),(R u101 Z1892 101),Z2806⟩,⟨Z458,(R u71 Z1165 71),(R Z2218 u105 105),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z629,(R Z1473 u157 157),Z2376,Z3525⟩,⟨Z774,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3978⟩⟩,⟨⟨Z291,Z1025,(R u101 Z1939 101),(R u120 Z2890 120)⟩,⟨Z500,(R u84 Z1213 84),(R Z2272 u124 124),(R u120 Z3305 120)⟩,⟨(R Z674 u142 142),Z1520,Z2409,Z3641⟩,⟨Z797,Z1727,(R u60 Z2649 60),(R (R Z4026 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4073,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2722 u181 181)⟩,⟨(R u71 Z362 71),Z1088,(R u57 Z2070 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z546,Z1353,Z2336,Z3385⟩,⟨(R u7 Z716 7),Z1579,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4145,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,Z1851,(R u120 Z2781 120)⟩,⟨(R u1 Z402 1),(R Z1128 u94 94),(R u122 Z2160 122),(R (R Z3183 u58 58) u190 190)⟩,⟨Z596,Z1426,Z2359,Z3469⟩,⟨(R u71 Z751 71),Z1598,(R u57 Z2493 57),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1004 84),(R u37 Z1906 37),(R (R Z2829 u39 39) u56 56)⟩,⟨Z470,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z637,(R (R Z1497 u94 94) u125 125),Z2383,Z3551⟩,⟨Z778,Z1639,(R (R Z2616 u59 59) u179 179),Z4002⟩⟩,⟨⟨(R Z298 u69 69),Z1050,Z2011,(R u120 Z2902 120)⟩,⟨Z512,(R u84 Z1220 84),Z2276,Z3318⟩,⟨Z682,Z1554,Z2415,Z3651⟩,⟨Z801,(R Z1734 u33 33),Z2676,(R (R Z4032 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u20 20),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2748 u113 113) u125 125)⟩,⟨(R u71 Z366 71),Z1093,(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2342,Z3413⟩,⟨(R u7 Z723 7),Z1583,Z2470,Z3757⟩⟩,⟨⟨Z141,(R u84 Z945 84),Z1866,(R u120 Z2790 120)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1137 7),Z2181,(R (R Z3208 u94 94) u125 125)⟩,⟨Z602,Z1447,Z2367,Z3491⟩,⟨Z764,Z1605,Z2541,Z3954⟩⟩,⟨⟨(R Z189 u67 67),(R u84 Z1011 84),(R u37 Z1911 37),(R u120 Z2837 120)⟩,⟨Z481,Z1182,Z2254,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z647 u69 69),Z1503,Z2389,Z3602⟩,⟨Z785,(R Z1654 u94 94),Z2639,Z4011⟩⟩,⟨⟨(R u71 Z320 71),Z1056,(R (R Z2034 u39 39) u56 56),(R u120 Z2909 120)⟩,⟨Z520,(R u120 Z1224 120),(R u37 Z2287 37),Z3323⟩,⟨Z696,Z1558,Z2424,Z3666⟩,⟨Z805,Z1752,(R u84 Z2683 84),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z902 84),Z1822,Z2762⟩,⟨(R u71 Z370 71),Z1103,Z2126,(R u57 Z3118 57)⟩,⟨Z576,Z1384,Z2347,Z3424⟩,⟨(R u71 Z736 71),Z1588,Z2480,Z3821⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u84 Z952 84),Z1870,(R u120 Z2794 120)⟩,⟨Z447,(R u7 Z1148 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨(R Z623 u5 5),(R Z1468 u157 157),Z2371,Z3500⟩,⟨Z770,(R (R Z1627 u28 28) u160 160),(R (R Z2565 u58 58) u178 178),Z3964⟩⟩,⟨⟨Z287,(R u84 Z1020 84),(R u101 Z1934 101),(R Z2858 u103 103)⟩,⟨Z493,(R (R Z1205 u20 20) u56 56),Z2262,(R u120 Z3298 120)⟩,⟨Z664,Z1510,Z2401,Z3613⟩,⟨Z791,(R Z1658 u94 94),(R (R Z2644 u113 113) u123 123),(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨Z334,Z1067,Z2052,(R u57 Z2924 57)⟩,⟨Z526,(R u120 Z1228 120),(R u101 Z2311 101),Z3328⟩,⟨(R Z702 u94 94),Z1563,Z2435,Z3696⟩,⟨(R u1 Z821 1),Z1758,(R u120 (R u84 Z2692 84) 120),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
