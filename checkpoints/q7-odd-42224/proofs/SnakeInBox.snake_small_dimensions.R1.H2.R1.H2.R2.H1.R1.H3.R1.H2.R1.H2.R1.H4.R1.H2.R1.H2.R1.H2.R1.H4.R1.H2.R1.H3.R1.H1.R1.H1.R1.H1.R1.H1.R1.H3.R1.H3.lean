import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 119311441764553) (lf 16712016089)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 1405189058061467672) (lf 1585320401457348688) (lf 3252619)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 108807751488355205487591464) (lf 3293515)) (node (lf 15369281669) (lf 14027432133) (lf 62129856929895) (lf 3391869))) (node (node (node (lf 1351813) (lf 15302099044) (lf 1351813) (lf 1351813)) (lf 91882494649641645491159056) (lf 8265118743802991411352) (lf 17114816731)) (node (node (lf 1253523) (lf 125356808634426) (lf 1253523) (lf 1253523)) (lf 68723839311917) (lf 15369789603) (lf 3326223)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 125908377182341) (lf 136905372803273) (lf 3277151)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 9372026984762365821102) (lf 1278087))) (node (node (node (lf 110510650499205) (lf 117659019165736) (lf 110510650499205) (lf 110510650499205)) (lf 1466515) (lf 123709890977949) (lf 1139548160517701820)) (node (node (lf 47832446984211) (lf 16107044928) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956087) (lf 108203214782563847118798918) (lf 3457325)) (node (node (lf 1335331) (lf 136353804124246) (lf 1335331) (lf 1335331)) (lf 12101532526851584983048) (lf 1941613) (lf 3359079)) (node (lf 32438613270563) (lf 6107619411) (lf 16175177961) (lf 14362001415))) (node (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 104465887019174) (lf 69825364451415) (lf 17114833137)) (node (node (lf 10268893321) (lf 16107044931) (lf 10268893321) (lf 10268893321)) (lf 1144019321196232862) (lf 57731273498665) (lf 3440961)) (node (node (lf 55528357437477) (lf 138553901154406) (lf 55528357437477) (lf 55528357437477)) (lf 1695949) (lf 139104127639781) (lf 3457393)) (node (lf 130304812916909) (lf 990910679573217476) (lf 1859795) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 11544002604) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 123709622509721) (lf 8389615723)) (node (node (lf 11879587985) (lf 136351656640566) (lf 11879587985) (lf 11879587985)) (lf 94905178115550791936065562) (lf 1585320401323032608) (lf 3350935)) (node (node (lf 6375612447) (lf 14362001487) (lf 6375612447) (lf 6375612447)) (lf 55530505183301) (lf 128108608659625) (lf 3391829)) (node (lf 56628540137507) (lf 663631) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 188423) (lf 16912711804) (lf 188423) (lf 188423)) (lf 132503030833321) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 1286297) (lf 138550948364346) (lf 1286297) (lf 1286297)) (lf 103916399599773) (lf 1876069) (lf 3408153)) (node (node (lf 35736342700049) (lf 117661971955796) (lf 35736342700049) (lf 35736342700049)) (lf 1630279) (lf 9150666052579048063176) (lf 3408225)) (node (lf 57727649128487) (lf 101553901283135817486237712) (lf 62129856913489) (lf 12214919222))) (node (node (node (lf 110511187435657) (lf 131952670539816) (lf 110511187435657) (lf 110511187435657)) (lf 12550824099) (lf 139103322218653) (lf 14093884496544902529118)) (node (node (lf 100615582834835) (lf 13423370312) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705583) (lf 108203214782563297027211302) (lf 3424567)) (node (node (lf 87650737709102135901454371) (lf 126458870415456) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 128106595147913) (lf 59930565189677) (lf 3506535)) (node (lf 102816082665643) (lf 14698602707) (lf 974947) (lf 15301640199))) (node (node (node (lf 1433745) (lf 131952938975276) (lf 1433745) (lf 1433745)) (lf 855784546461073558) (lf 105785658223678075989245982) (lf 17114734817)) (node (node (lf 972865490711134344) (lf 16912449603) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362592305) (lf 66527500755017) (lf 3227975)) (node (node (lf 11342749859) (lf 139654083887216) (lf 11342749859) (lf 11342749859)) (lf 1794255) (lf 132507057823917) (lf 3424627)) (node (lf 3288719399) (lf 12618104419007622332438) (lf 8523817079) (lf 10201071640)))) (node (node (node (node (lf 1597587) (lf 1278019) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 136904298930389) (lf 8523833435)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 9224227824150620029082) (lf 1859683) (lf 3547567)) (node (node (lf 6375858207) (lf 15301640271) (lf 6375858207) (lf 6375858207)) (lf 55531042021381) (lf 136904835915977) (lf 3359063)) (node (lf 127004935774371) (lf 1712335) (lf 110621361578709332567638062) (lf 3408255))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 1080961228892078224) (lf 14698569883) (lf 1711436586065559612)) (node (node (lf 1745049) (lf 13422362688) (lf 1745049) (lf 1745049)) (lf 16980091053) (lf 13134568224772871192612) (lf 3178785)) (node (node (lf 10625756950164884619280) (lf 131955623329876) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 127008023060679) (lf 7449960491) (lf 3514795)) (node (lf 128104447402121) (lf 132506252353737) (lf 13577312605488510992432) (lf 1105984))) (node (node (node (lf 7379382255801213173892) (lf 100067101294636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1499191) (lf 9298154428528259072156) (lf 14093884494345342271550)) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (lf 105015911309487) (lf 1071984270166999206) (lf 3277113)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (lf 8560226109437932765320) (lf 68727060930637) (lf 3211631)) (node (lf 1053944579064422562) (lf 1531274456545771588) (lf 1007699) (lf 16107233392))) (node (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 3691323417) (lf 140202699579551) (lf 16712081633)) (node (node (lf 102814874558611) (lf 13893173320) (lf 102814874558611) (lf 102814874558611)) (lf 4362477601) (lf 62129454227497) (lf 3424585)) (node (lf 11611218085) (lf 1925339) (lf 139104127590605) (lf 3424633)) (node (lf 7449468967) (lf 122610110881943) (lf 8523800679) (lf 10201194520)))) (node (node (node (node (lf 1122437) (lf 1695900) (lf 1122437) (lf 1122437)) (lf 62126769446957) (lf 136904298930377) (lf 16980599019)) (node (node (lf 1728659) (lf 13893058618) (lf 1728659) (lf 1728659)) (lf 1548349) (lf 7181492323) (lf 3211535)) (node (node (lf 14966579355) (lf 16107044943) (lf 14966579355) (lf 14966579355)) (lf 117111478853765) (lf 132506789388457) (lf 3490135)) (node (lf 100617059360931) (lf 1712209) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 3959840803) (lf 53332555767885) (lf 16980598973)) (node (node (lf 954848893111255172) (lf 14362001472) (lf 954848893111255172) (lf 954848893111255172)) (lf 35738356244535) (lf 1044961022799544484) (lf 3522857)) (node (node (lf 123705863905425) (lf 123159664394326) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 16040943843) (lf 3424613)) (node (lf 1044931881915957384) (lf 1728595) (lf 16175194349) (lf 1695751))) (node (node (node (lf 95118293082253) (lf 109962706092076) (lf 95118293082253) (lf 95118293082253)) (lf 93696104730988573316399126) (lf 53332690034719) (lf 17114587327)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551866527) (lf 1908841) (lf 3277119)) (node (node (lf 8338730055520019054755) (lf 138553766936676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 647245) (lf 59930162339885) (lf 3342703)) (node (lf 59927477755949) (lf 186923151433796) (lf 13651140118577370775602) (lf 16912539772))) (node (node (node (lf 1187857) (lf 12214460470) (lf 1187857) (lf 1187857)) (lf 8120705065) (lf 53332690051153) (lf 139654621692128)) (node (node (lf 981886983952621714) (lf 125357748158536) (lf 981886983952621714) (lf 981886983952621714)) (lf 680003) (lf 66528037642313) (lf 3162443)) (node (lf 15369314469) (lf 6241787981) (lf 8855504637150434525356) (lf 3539321)) (node (lf 12819243183) (lf 999917878962176150) (lf 7986798647) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 136903762043093) (lf 16712007896)) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (lf 1531963) (lf 1585320401457348640) (lf 3285391)) (node (node (lf 2214846491) (lf 139651399532616) (lf 2214846491) (lf 2214846491)) (lf 1859779) (lf 132506789404901) (lf 3342667)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 69826572574827) (lf 3416479))) (node (node (node (lf 1613957) (lf 15436316774) (lf 1613957) (lf 1613957)) (lf 97318524526761) (lf 6376104027) (lf 17114816699)) (node (node (lf 1286291) (lf 126456320278586) (lf 1286291) (lf 1286291)) (lf 12685107373) (lf 15772475619) (lf 3211543)) (node (node (lf 35736342749209) (lf 16913129596) (lf 35736342749209) (lf 35736342749209)) (lf 7822338331541218279556) (lf 136905372803241) (lf 3318163)) (node (lf 8486322024707295297670) (lf 62127843385361) (lf 9372022478413690945710) (lf 11274616839))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 12550856883) (lf 139103053766869) (lf 2089087)) (node (node (lf 47832447049751) (lf 16643981376) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956079) (lf 108203214782563847118798886) (lf 3522861)) (node (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (lf 12101532530700077023240) (lf 62129722712165) (lf 3408231)) (node (lf 58827831877675) (lf 14430150867) (lf 16175177905) (lf 14362402902))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 104465887019158) (lf 69825364418591) (lf 17114833121)) (node (node (lf 14563877015) (lf 16107724912) (lf 14563877015) (lf 14563877015)) (lf 1144019320927797406) (lf 66528037642343) (lf 3473729)) (node (node (lf 55528088969221) (lf 139653412798566) (lf 55528088969221) (lf 55528088969221)) (lf 1679555) (lf 139104127639725) (lf 3482023)) (node (lf 6936768500368374268044) (lf 1761367) (lf 1859763) (lf 94568200896536)))) (node (node (node (node (lf 1204359) (lf 12215091254) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 136903762043081) (lf 8389615707)) (node (node (lf 14027071633) (lf 138550679928886) (lf 14027071633) (lf 14027071633)) (lf 105016045559979) (lf 15101321437) (lf 3416479)) (node (node (lf 6375596059) (lf 14362992726) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 136905372803303) (lf 3424597)) (node (lf 56628540203047) (lf 647239) (lf 69826438324327) (lf 3539325))) (node (node (node (lf 319495) (lf 17046929534) (lf 319495) (lf 319495)) (lf 132503030800529) (lf 14832853203) (lf 2072701)) (node (node (lf 14295474329) (lf 139650460008506) (lf 14295474329) (lf 14295474329)) (lf 139100906021037) (lf 13134568226422340206660) (lf 3522841)) (node (node (lf 53328528744465) (lf 123159530176596) (lf 53328528744465) (lf 53328528744465)) (lf 56630687899719) (lf 8855486620552901755048) (lf 3440993)) (node (lf 89464347790445215167578120) (lf 123709085556937) (lf 62129856716849) (lf 12482723847))) (node (node (node (lf 110512261177481) (lf 136350717116456) (lf 110512261177481) (lf 110512261177481)) (lf 12550824083) (lf 139103053717709) (lf 14093884496544902529086)) (node (node (lf 118207768879251) (lf 1695811) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705567) (lf 128108608413863) (lf 3506487)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (lf 119310502109321) (lf 68727060930661) (lf 3228009)) (node (lf 102815948431523) (lf 14430134419) (lf 974931) (lf 15301927012))) (node (node (node (lf 1695889) (lf 136350985551916) (lf 1695889) (lf 1695889)) (lf 4362526761) (lf 123710025195735) (lf 16980582641)) (node (node (lf 50031738707987) (lf 16913031292) (lf 50031738707987) (lf 50031738707987)) (lf 4362592289) (lf 66527500754985) (lf 3342663)) (node (node (lf 125905424130211) (lf 138555109113976) (lf 125905424130211) (lf 125905424130211)) (lf 1925327) (lf 139104396091597) (lf 3252619)) (node (lf 4228259887) (lf 12618104422856248573974) (lf 8121147495) (lf 10201096216)))) (node (node (node (node (lf 1597603) (lf 1597596) (lf 1597603) (lf 1597603)) (lf 35737416605737) (lf 123709622493337) (lf 8523833403)) (node (node (lf 5570256915) (lf 13087752250) (lf 5570256915) (lf 5570256915)) (lf 9224227824150619963546) (lf 6913040483) (lf 3178761)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 117111747322053) (lf 136904835915945) (lf 3408215)) (node (lf 100617059377319) (lf 1695943) (lf 110621361574202983892762670) (lf 3441023))) (node (node (node (lf 1368199) (lf 11274813480) (lf 1368199) (lf 1368199)) (lf 1466419) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 1286277) (lf 647232) (lf 1286277) (lf 1286277)) (lf 16980091037) (lf 13134568226422339960868) (lf 3359011)) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (lf 7896134315035445444742) (lf 109412288176133265261609002) (lf 3539297)) (node (lf 792726454291169416) (lf 123709085524113) (lf 13577312605488510795824) (lf 1597575))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (lf 3691405351) (lf 1826911) (lf 17114816751)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 105015911309471) (lf 1044962122311188646) (lf 3326265)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 8560262138234951729288) (lf 68727060930605) (lf 3244399)) (node (lf 1417261) (lf 186923151433810) (lf 811091) (lf 16643981319))) (node (node (node (lf 1695903) (lf 12214337590) (lf 1695903) (lf 1695903)) (lf 8120623145) (lf 8265145767599913156766) (lf 139654890193136)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (lf 11806208975238779502624) (lf 66527500738633) (lf 3457353)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 139104127590573) (lf 3449251)) (node (lf 7449600047) (lf 119311441649815) (lf 8523800663) (lf 13892780056)))) (node (node (node (node (lf 11074084997) (lf 14228357204) (lf 11074084997) (lf 11074084997)) (lf 62125695672337) (lf 123709622395033) (lf 16980599003)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 35738222026797) (lf 6913024035) (lf 3244303)) (node (node (lf 12819095703) (lf 16107823216) (lf 12819095703) (lf 12819095703)) (lf 125907571875973) (lf 136904835899593) (lf 3490139)) (node (lf 127005875298467) (lf 62127843418185) (lf 140203773485287) (lf 10200743943))) (node (node (node (lf 40134926082057) (lf 11274936360) (lf 40134926082057) (lf 40134926082057)) (lf 1499315) (lf 68725987057749) (lf 139105067180221)) (node (node (lf 1237015) (lf 15033172032) (lf 1237015) (lf 1237015)) (lf 35738356244527) (lf 1062975421309026468) (lf 3195179)) (node (node (lf 1008894837821505688) (lf 125358687682646) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 44535120453701) (lf 16846282987) (lf 3457381)) (node (lf 1044931881915941000) (lf 5839167571) (lf 132507192107185) (lf 1105999))) (node (node (node (lf 253969) (lf 11543371820) (lf 253969) (lf 253969)) (lf 105015642841255) (lf 69825498701911) (lf 140204578824383)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 140200551833775) (lf 62129454243941) (lf 3350935)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 745551) (lf 68726792233005) (lf 3375473)) (node (lf 90673421238059478307651620) (lf 119311307530437) (lf 2056419) (lf 17046683655))) (node (node (node (lf 5435957261) (lf 13893025846) (lf 5435957261) (lf 5435957261)) (lf 8120705049) (lf 53332690051105) (lf 138555110064352)) (node (node (lf 14832345243) (lf 126457259802696) (lf 14832345243) (lf 14832345243)) (lf 811075) (lf 66528037642281) (lf 3195211)) (node (lf 125905424130181) (lf 7315529805) (lf 9298240007368015970476) (lf 3187075)) (node (lf 16040468655) (lf 972895731106496662) (lf 7986667575) (lf 125354526933016))))) (node (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 123709622509769) (lf 2056315)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 94905178124558541550665770) (lf 12986944728738600452128) (lf 3293443)) (node (node (lf 2214846487) (lf 14227767375) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 136904835916005) (lf 3178833)) (node (lf 1368103) (lf 15906480325) (lf 69826572574823) (lf 3441021))) (node (node (node (lf 13221798021) (lf 16107405424) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 8255152219) (lf 16846250171)) (node (node (lf 1745043) (lf 131953878499386) (lf 1745043) (lf 1745043)) (lf 12685107357) (lf 15504007331) (lf 3227927)) (node (node (lf 53328528793625) (lf 17046683727) (lf 53328528793625) (lf 53328528793625)) (lf 8412634141899923931268) (lf 132506789159081) (lf 3342687)) (node (lf 1384489) (lf 62128917192721) (lf 1974385) (lf 11275395112))) (node (node (node (lf 110512261111941) (lf 125355600674856) (lf 110512261111941) (lf 110512261111941)) (lf 12282388643) (lf 139103322218709) (lf 69827243663455)) (node (node (lf 84022336846697872777953286) (lf 16912449600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823350956063) (lf 108203214755541699262988326) (lf 3260721)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 12101532530700077006856) (lf 68727060930667) (lf 3424615)) (node (lf 10994736874783114616866) (lf 14698586323) (lf 8892402629997261095088) (lf 15033171975))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617260679318) (lf 105784551419033653416149022) (lf 17114800369)) (node (node (lf 119307280507017) (lf 16643981379) (lf 119307280507017) (lf 119307280507017)) (lf 4362592317) (lf 62129454243913) (lf 3522881)) (node (node (lf 55528357404677) (lf 136355548954736) (lf 55528357404677) (lf 55528357404677)) (lf 1794253) (lf 139104396091621) (lf 3506545)) (node (lf 8707655931444491223180) (lf 12618104422856248672326) (lf 1728691) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 12483526714) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 119311441666201) (lf 8389615675)) (node (node (lf 14027202705) (lf 139650191573046) (lf 14027202705) (lf 14027202705)) (lf 7010609527555859234970) (lf 15101321377) (lf 3449251)) (node (node (lf 4228112407) (lf 15033172047) (lf 4228112407) (lf 4228112407)) (lf 46734143692805) (lf 132506789404873) (lf 3473749)) (node (lf 88858040197222780681601030) (lf 778319) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 581639) (lf 94569274638376) (lf 581639) (lf 581639)) (lf 1080961229026328744) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 1253509) (lf 548928) (lf 1253509) (lf 1253509)) (lf 139100906021021) (lf 13134568226422340206628) (lf 3195163)) (node (node (lf 53330676293657) (lf 125358553464916) (lf 53330676293657) (lf 53330676293657)) (lf 98530627489893313900199942) (lf 1925227) (lf 3473761)) (node (lf 92919941079177) (lf 114912724066449) (lf 62129454063665) (lf 12483354682))) (node (node (node (lf 110512261243017) (lf 138549740404776) (lf 110512261243017) (lf 110512261243017)) (lf 1548453) (lf 139103053717661) (lf 14093884496544902398014)) (node (node (lf 100615985504407) (lf 1597519) (lf 100615985504407) (lf 100615985504407)) (lf 69823216672815) (lf 131407143526599) (lf 3211577)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443769540) (lf 62129722662989) (lf 3359083)) (node (lf 1053937981860438178) (lf 8043744303020015894674) (lf 974899) (lf 15436144742))) (node (node (node (lf 1302663) (lf 138550008840236) (lf 1302663) (lf 1302663)) (lf 4362526745) (lf 140202833862871) (lf 16980582625)) (node (node (lf 1270064574955216914) (lf 17047249022) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 4362575921) (lf 66528037642341) (lf 3375433)) (node (node (lf 11611185315) (lf 139654620758136) (lf 11611185315) (lf 11611185315)) (lf 1794243) (lf 139104396091565) (lf 3375481)) (node (lf 7449485359) (lf 119311441748119) (lf 8121147479) (lf 13087473688)))) (node (node (node (node (lf 873787397950718084) (lf 13423050824) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672361) (lf 136903762026697) (lf 8255266875)) (node (node (lf 1237139) (lf 109963645616186) (lf 1237139) (lf 1237139)) (lf 9224218816401005428890) (lf 7181475939) (lf 3178765)) (node (node (lf 10671579287) (lf 15435874383) (lf 10671579287) (lf 10671579287)) (lf 125907840344261) (lf 128108608430249) (lf 3424599)) (node (lf 127005338443943) (lf 1827023) (lf 132507192090855) (lf 3473791))) (node (node (node (lf 1630343) (lf 11274838056) (lf 1630343) (lf 1630343)) (lf 3959873587) (lf 53332555817045) (lf 1711436585126035516)) (node (node (lf 1745053) (lf 1695808) (lf 1745053) (lf 1745053)) (lf 1135011022429847708) (lf 1062977070778040516) (lf 3309861)) (node (node (lf 123705863938201) (lf 138552693194836) (lf 123705863938201) (lf 123705863938201)) (lf 8486430125394151096454) (lf 16040960235) (lf 3375461)) (node (lf 1044931881915957412) (lf 132505178546321) (lf 13577312605488242360368) (lf 13422362631))) (node (node (node (lf 1207006482650996740) (lf 11543248940) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228309031) (lf 53332690034775) (lf 17114816703)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866551) (lf 1071984270166769830) (lf 3359035)) (node (node (lf 12013854883) (lf 131956697071716) (lf 12013854883) (lf 12013854883)) (lf 8560262142083443769480) (lf 68726792429645) (lf 3285391)) (node (lf 33538124898341) (lf 186922681647172) (lf 811059) (lf 16644104312))) (node (node (node (lf 1695919) (lf 13087719478) (lf 1695919) (lf 1695919)) (lf 8120623129) (lf 9371954918371161129118) (lf 139654890193120)) (node (node (lf 120409073868947) (lf 117661166649416) (lf 120409073868947) (lf 120409073868947)) (lf 565315) (lf 66527500738601) (lf 3490121)) (node (lf 125905692598437) (lf 1679437) (lf 139104127393965) (lf 3473785)) (node (lf 11879702699) (lf 118211661586583) (lf 8523800631) (lf 116558433779736)))) (node (node (node (node (lf 13221568645) (lf 14362574934) (lf 13221568645) (lf 13221568645)) (lf 62126769446953) (lf 136904298930329) (lf 16980598971)) (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 68723839311931) (lf 15504023779) (lf 3260687)) (node (node (lf 14966579351) (lf 16643981391) (lf 14966579351) (lf 14966579351)) (lf 125908377247941) (lf 136904835899561) (lf 3277149)) (node (lf 127005875364007) (lf 62128917192781) (lf 140203773452463) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 13892911144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532083) (lf 68725718556749) (lf 16980484285)) (node (node (lf 47830836387863) (lf 15301640256) (lf 47830836387863) (lf 47830836387863)) (lf 35738356244511) (lf 1062977070777794724) (lf 3309867)) (node (node (lf 1008894837821505680) (lf 126458199326806) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 44535120437257) (lf 16040943787) (lf 3506533)) (node (lf 1400875) (lf 6107603027) (lf 16175194321) (lf 1695879))) (node (node (node (lf 647185) (lf 13892943916) (lf 647185) (lf 647185)) (lf 105015642742935) (lf 53332690001951) (lf 1148555359906676926)) (node (node (lf 2214797335) (lf 15302418532) (lf 2214797335) (lf 2214797335)) (lf 140200551833759) (lf 66527500755045) (lf 3375425)) (node (node (lf 55528088969251) (lf 131956831289446) (lf 55528088969251) (lf 55528088969251)) (lf 876623) (lf 132507057873125) (lf 3408241)) (node (lf 90673421184014633310388236) (lf 14295916741) (lf 2056403) (lf 17046757502))) (node (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 8120508441) (lf 53332689952801) (lf 3187075)) (node (node (lf 14832607389) (lf 131954818023496) (lf 14832607389) (lf 14832607389)) (lf 1614019) (lf 62129453998121) (lf 3244363)) (node (lf 11611185285) (lf 5436448781) (lf 9298226494919463764140) (lf 3219847)) (node (lf 11745452199) (lf 999917878962077846) (lf 2039929) (lf 126454038577176))))) (node (node (node (node (node (lf 1335429) (lf 11275567144) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 136904298930391) (lf 8523849851)) (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (lf 94905178124558541550665754) (lf 1585320401457250336) (lf 3326211)) (node (node (lf 4228128799) (lf 14228774996) (lf 4228128799) (lf 4228128799)) (lf 46734412161093) (lf 128108608659657) (lf 3375445)) (node (lf 56628003282983) (lf 1695823) (lf 62129856897071) (lf 3473789))) (node (node (node (lf 73735) (lf 16644276344) (lf 73735) (lf 73735)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 10537345157) (lf 136351925076026) (lf 10537345157) (lf 10537345157)) (lf 16980091067) (lf 8634112179769926238370) (lf 3277079)) (node (node (lf 53330676293663) (lf 17047347326) (lf 53330676293663) (lf 53330676293663)) (lf 8412670172895966150788) (lf 136904835670185) (lf 3375457)) (node (lf 22542605918217) (lf 101553310987325458780586000) (lf 62129856946257) (lf 11543830572))) (node (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 12282388627) (lf 123709890863261) (lf 69826975227967)) (node (node (lf 84023517546408279781031942) (lf 17046683712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216705591) (lf 108203214782563847118569510) (lf 3359031)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (lf 119310502125705) (lf 68726792478821) (lf 3457383)) (node (lf 10994736881380318601250) (lf 14295916691) (lf 1007735) (lf 15033491552))) (node (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (lf 104465886920854) (lf 105785658228184424664121374) (lf 17114800353)) (node (node (lf 14563877001) (lf 16644595832) (lf 14563877001) (lf 14563877001)) (lf 35738356260897) (lf 62129454243881) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 138554572243056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1925325) (lf 132507057823949) (lf 3359091)) (node (lf 8707709976289488437388) (lf 12618104422856248672278) (lf 137454121795762) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 1278016) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 136903762043033) (lf 8523833451)) (node (node (lf 7674638256168252833928) (lf 12482773050) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227824150620029098) (lf 8302034753247350751392) (lf 3514795)) (node (node (lf 6375596055) (lf 15034081376) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 132506789404841) (lf 3490133)) (node (lf 100616656707747) (lf 909391) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 1080961229026328720) (lf 14967070875) (lf 1711436586065690684)) (node (node (lf 14295441541) (lf 1597504) (lf 14295441541) (lf 14295441541)) (lf 12684992669) (lf 13134550210374361710628) (lf 3277083)) (node (node (lf 53330676293649) (lf 126458065109076) (lf 53330676293649) (lf 53330676293649)) (lf 98531217785703672605851654) (lf 7449976939) (lf 3490145)) (node (lf 128104447402149) (lf 132505178579089) (lf 13577312605488510992464) (lf 524295))) (node (node (node (lf 6198790635083801870468) (lf 139649252048936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12617924772) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 118209782161559) (lf 1695939) (lf 118209782161559) (lf 118209782161559)) (lf 96111964126363120197550110) (lf 1071984270166999238) (lf 3227961)) (node (node (lf 12013838499) (lf 138553498501216) (lf 12013838499) (lf 12013838499)) (lf 7969930299079227113608) (lf 62129722662957) (lf 3391851)) (node (lf 1053944579064430763) (lf 1744981) (lf 1007715) (lf 16107044871))) (node (node (node (lf 1433735) (lf 139649520484396) (lf 1433735) (lf 1433735)) (lf 8120705079) (lf 123710025162911) (lf 16980517089)) (node (node (lf 102815008792731) (lf 13422420040) (lf 102815008792731) (lf 102815008792731)) (lf 4362575905) (lf 62129454227529) (lf 3408201)) (node (node (lf 15369281699) (lf 139654889193596) (lf 15369281699) (lf 15369281699)) (lf 1925315) (lf 132507057627309) (lf 3408249)) (node (lf 7449468971) (lf 122610110881991) (lf 8121147447) (lf 109961363914776)))) (node (node (node (node (lf 4630814725) (lf 1278031) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 136903762026649) (lf 17114833147)) (node (node (lf 1269907) (lf 12482895930) (lf 1269907) (lf 1269907)) (lf 9224227823600260169882) (lf 6778806307) (lf 3162383)) (node (node (lf 12819095707) (lf 15436734566) (lf 12819095707) (lf 12819095707)) (lf 112713432342661) (lf 136905372803301) (lf 3473751)) (node (lf 127005875314855) (lf 1958095) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 68725718605909) (lf 16980599005)) (node (node (lf 1745029) (lf 14227767360) (lf 1745029) (lf 1745029)) (lf 1564735) (lf 1062977070778040484) (lf 3227943)) (node (node (lf 123705863938193) (lf 139652204838996) (lf 123705863938193) (lf 123705863938193)) (lf 8486466157489704943750) (lf 15906726059) (lf 3391845)) (node (lf 1044928033423917192) (lf 8855446076609906966728) (lf 13577312604388730732592) (lf 13422878792))) (node (node (node (lf 112709673787525) (lf 13087637548) (lf 112709673787525) (lf 112709673787525)) (lf 3691307031) (lf 69825498701915) (lf 17114718399)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551866543) (lf 1071983720075411622) (lf 3522875)) (node (node (lf 15235080355) (lf 136354743648356) (lf 15235080355) (lf 15235080355)) (lf 8560262142083443753096) (lf 68726792429613) (lf 3309935)) (node (lf 33538393350181) (lf 1531274456545771588) (lf 679987) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 109963377180726) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362412057) (lf 1843297) (lf 139654890127584)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 581699) (lf 57731139051561) (lf 3539273)) (node (lf 11342749829) (lf 5436448837) (lf 9298240007368016167116) (lf 3506553)) (node (lf 11879702695) (lf 999917878962176198) (lf 7986798679) (lf 117657945423896)))) (node (node (node (node (lf 1155205) (lf 15033663584) (lf 1155205) (lf 1155205)) (lf 62126769446929) (lf 136903761928345) (lf 17114816747)) (node (node (lf 10537345171) (lf 123157785346106) (lf 10537345171) (lf 10537345171)) (lf 68723570860077) (lf 15772459235) (lf 3293455)) (node (node (lf 14966841503) (lf 16644694136) (lf 14966841503) (lf 14966841503)) (lf 125907840311429) (lf 128108474212521) (lf 3211615)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 8855513644349823500462) (lf 1277959))) (node (node (node (lf 92918464454789) (lf 116559507521576) (lf 92918464454789) (lf 92918464454789)) (lf 1466531) (lf 12839492374438441861196) (lf 16980353213)) (node (node (lf 47832447000599) (lf 15435874368) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956091) (lf 1892455) (lf 3326251)) (node (node (lf 1008894837687255184) (lf 131955757547606) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 12101532530700077023300) (lf 15772442795) (lf 3539301)) (node (lf 32438747504683) (lf 5704933395) (lf 16175194289) (lf 14228185172))) (node (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (lf 855784546461073558) (lf 69825498701855) (lf 17114833145)) (node (node (lf 1261025489527685128) (lf 15436636262) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 860289795624386718) (lf 57731273498697) (lf 3408193)) (node (node (lf 55528357404707) (lf 136354877866086) (lf 55528357404707) (lf 55528357404707)) (lf 12175328519692063703106) (lf 132507057873069) (lf 3441009)) (node (lf 90673421238059478307602444) (lf 14564368581) (lf 2056371) (lf 10470227992))) (node (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 1405189058732671016) (lf 53332555735073) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 136352864600136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1630403) (lf 66527500509225) (lf 3260747)) (node (lf 15369347237) (lf 6241755205) (lf 1957999) (lf 3375485)) (node (lf 12819226795) (lf 999917328870719638) (lf 206716307161192) (lf 131951596797976))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c3c04a2f84c609840668a2e9613146425e442b885610a41fb4b0785b60b7403b4b058e221db257bc7fd15ee1fba581c631160317441e84aff87760fa257ec5570aa6255257dc39f0b6d16760ca859d09a12be624e84ce94db01145364af7832e29e2571c49d15c52bd629e81cc95e708ac02581b895e30f0422a83e495df181c3264aed8bda17fa575c5ed15d313b42ff4ae78cae09823b8c7710ee61d7a572c41f0a4e01341ab4ae38b2e133a4fbc4830e2b27dc38a4ae187f60ff41e4847495bf258c2fc888c95bb25142fd888c95b726443bf47038e060d7a4d6c7dd11da0a6415089ad10dd2b6630185210ced280e13282630406280a56bcad1149e18c256ac29d13092b4e1dd830b07aa2824255449b8932126c4c34ad188760f4a567c5d107a52b360c2826495370c2c54d4acb860a150425d4ac9949e0f4a563c62f158b27042db4ac3831e273a560c51d09712afe19584c4957b1cec2554a118c5a1cee508873a8d57152c31746918d221aaa34cc69900c92aee1958ab98926130255bc937156b02d44154979956a185c4bc884f118e02a413b8804956b185c4154ab387522ac603287050ef61a5a557c6e505e52ab60fa81ce9557065c1304aa98bfe1cdc52d498f8bbe003c04a898f04ca080c1314aa782f2093a552c39f09112a8e2578a0907a92a86069826492f3185c47687dd0bbe25e441546fd8dfa0d7a54fc0a910552a76159882a9537124c2554a838c32185c2ed84cf09a619ac5414a99819e0fea54bc527152b107c3014a93861613bc2594a91881e180a547c4930a9e12b2546c5d307a92a2e18589f495130c2c1ec4a87856e0982542c0cf04c52a0e10285a09503142425b4a7d8ae212da37fc18f04c11a0e1af86830dfd0c4e2ee831308020f82534ca6902f629f253fc23b04c929f60db84b709720e1400e832294f7033c1324a79893a0cc428384d294ef0a2c15a43dd87ba0c8a37cc5f30c0e116c21d864d146618c234ac4ad0b9e18ba02ac39d074a0d7c02a86f90ef61a5253ac5f70b0a116c2da83e50eb61c463c78710885b025c21680f694e708f412746d98d3a1d5436c4a7189da152c2ff89830c5d29be28e8a6d82f606da535c0b10fbd29a60bd8321097111ae23583c907ed299e058881a94cb14ec2f34a63844a01da530c597032e134233ec67d0df20d7a52fc0cf143129762c2845b0c9d296e24984ac94b3087c52bc3a50b6d04fe19b8515066504ee303862e80cf04ec033813e94ab0eec1f34651868201fc19f464f8ca2171c3274a538c260a12528c63113320bca527c7850e171dcc3854a4d8152201a1ebc3bd086e0f5a525c5850b5d26b60b889ad049d29263fa8a47816a1f7a522c4a1096d290e4ff85b694831bec1af4979856625e251fc2a3052128f614d88a89477253c15088628d131a243814a3988b6193251bc2d504c528d640380a90fc125e612780a312f128ce4dd877e946306e40a581ba93ab10ec244474193aa1d02517c19300ed04d620d813501d128b60b581b69457127425a4a2982da2872513c565096d28960b882290375288e3af868d8d1a1dc42ff4a2185ba098a50fc197036d2876158824e8d171a2c3b785fe9437188c14b4a1986620fea50bc6070aae18ba50ac60d0c61284e2e886308d83077c360862e94231d8c3c34a0f831e09141324a0d802a282e17e82ff06a5282639d87630e19281e0c7824504bd28160fc8a03822601da4c0c39107260d52384c7090f061d72360c7870ec61b0239bc9810e6d28062db84b313ff1d744fec7830e6d27ee0b4824e93f308fc127438186aa0d4c1c0832693ef1a3439549f587760f52356c77d0d5927164e2870893e7215411488c093e3146c30146bb8efa1aea4f7c98b0edd2346468801493db0ec41aa49eb82f223e24f4c8c90f6e25e239cc7730e71224e44987ad0029279e33188ba93cb20e447c851911f9278e20f840d1281278628f8179036d277e3c682f293bb19244edc9bb0e4d276625084b893af046407b49d58f1e1d6a4e9c5870b022746032835f0d321df437d49cf84c2099408d80d8939b17841ed84b88e5f1cc439749cb882e180a4e4c483138f1e044e2c7830e51270e1e183fa9383265c3ae49bf8b6219244d1c9bb0eb51e364d1878c8e8b1dcc3a249bd8a3a12da4ddc78f0f1926e63a287730f2526de11d8262936b18742f349b38ee61dc24d8c49d0a1213424d7c4c313221db24d6c241047e0052364c7730d9126ae11d819704c2134c26a84a3040e16824d4c3e7134f1e4c4d2c7730e290f161e285e693471e3c36e49a187860fda3b3c7b7119202c405680a1002a128425c84b7070a0c8a349c7670bb100f6032803d0d2e1dec349499f8dd61a8603286890d41267618283d4933715a40bf84b68e1f103c47a468f8d1e1c3a4ccc6df132f1e0c3c04995815220524c9c0b5102926463c787408d8f1e3c363498f802a0684340c09504c9129e0a884a68cff0004340867e931b1d8c39d46e58d221b924c5c7830e112626033806905bd261e000835f0cfe1dac37e49858c1a18ba343c0010d121a1a4c1c78113031e0c3b7497f91e602ac40a497d82e2093a4bdc137026601da4bcc16902ee00524bbc50f032e06e24bac8951142226c4b9c30b07a10dbe1b780148317062c2c384c292e325c44a984e312a925c627684dd12b9) (q (ReplayFast.packedGroup 6 0x1c7618083030bcd1a0e1ce843909010dfe1e9837f07a910fe341871d087d2ee617c82f507a92ede4638661118104261de842307a5041e08381090c992ed61c7838d0c910b2e309845f05952d262db85b1073a2d22164c613059216243254bb3973612cc18786e697631e5435984c0975f17643c94bad81661d1a5d5c66b10912ea615f8b54974f16145a54b6596ca16d25d2c77d014620a25a0c41916812e8e14c829b169e21b44148a1b82fa05b450d4ba1856e26da5abc23b16ad2e7e04a89ce973b16142f886489737150c5ccc49509592e5e1de843507a50b2e165864c937f139c2c289be972b17cc4a04b93934616c25c8c2b3104d2e3e57988268f6700243d94b8d8566206a5c5c3f304c92bd645a8af49713135c48b4b879176101c45c48e38012238a5b3cb6707f52e1616182c50d092e0e4fe86ee970302f452a4b7f8c260afc51c4b7d82c212b25bdc26104ca046c5bcc09501b12dde096881e96eb0acc4124b73856620325b8c9fd09592dbe0a581a096db00844494b6b82c2153c2568b6993fe16c25b3c0d508ea0fda5b2c72f0ec92d7e11d816f03021da40698b5e96c7028c3b44b618566203a5afc26304ca2d7610181a096b7184c51c4b59893a141425b4b578d02273a5aac613167d2d4e28d8b518816180a5a7c23b049d2d3626784d3040a16825a5c649134e0f92500c2150a9e0e7c500478d8f1a2cfa5a4c5830dcd28e62f98a38968f093c5a2c2b30fbd2d0e2058b418a22180a59fc5f10b0a192a59ec6850dd20cba59dc6f10ebd2ce624984c491cf002447348df8012237a59bc45708be274223ec47d0b6d2cd6008874c96670efc1e94b2b8cbe231a57ac013002200243b44af38166028c3b94a8f8a9e2a4a534c0650eae163a520c23f02da093a50dc0a30ef9282e2f084ce931f028c3c748ed81460052475c9bb0c95239e00980111125238e00980110e9d1ece00987b291bf004c008877291bb19b445d48d9842a16da46ac161151d234610c85b6919f09ac13687e0919b14c44e848c98a0a1274457c4b9096e21d61c2832290af166c2674837842215144e84813819a2bca3f6c49f0bcd1f3612182d514351f2e01f808e8f7721142a5884881eb03d41b647b380221e3a3d3c1c903961c6c03b47a58016263a3d0c5fb165500563e880148f071f1c3c1477d8fb21df23bdc79d0ef51dce3ea87728ed71ea43b547698f621da23c7c7bf11a11d8e3e187628ec31f343b0474f8f421d3a3a6c7cb0e991d2e3ee874a8e8f1e943a347318f4e1cc2391c7b70e450f7601183dc827f0e4c09f43738f7a0dca36dc7bb0db50bfe01a82fe866f0e4c19b433387260cca19ac39306691c6e3de871a865f0e2c197432d87160cb2197c2f7065d0cb617b832c86e71ecc1b9401380260dca004c00906e500460088372802b238c00a478391b200523bec8eb00291dee3f680148ee7239c00a476b90ea00523b4c8af00291d8e46a80148ec3237c00a474f902600523a6c8dd00291d2e47680148e8f20dc00a473190ae0052391c8c900291c6e46780148db7233400a436d86da005217fc2ff00290c06180801486c70d8c00a42fd85fa0052181c30300291b4e36d86d286bf1c8c1af40658e460192000c72300011c663b5874a8d9f1dac36746b78ed61ada352c76b0d491ba63b586e88dcf1df452046978ef61a5a35cc6e70d711b0e37386c28bb31dcc2ec46f18ee61bc234dc7830d35109e39884268e031cc438c46f58e621bd2379c7630ec11ace3b187468d3f1d8c37945338f1e14ca0a4c78f029117663b485d88a671d34299469b8e9e14ca213c71b084d0d7e380835e82931acc0a440658d3e019234bc69700c91a1634d806480031a14000498f8022263a02ac38900a91a260048a6889370e3c344438185f6126a01eca0b0701009e013803c95e7090c131418b8bf2062a52dc52515e50f7617e83dc9453137452d413f85fe04fa4f0c04d13c10636015818c818b00a40624591871e16421d4c3890751163e1c7858e8b270e3c2c94469871a11a2232c38d08c9119e1c68466865f00b4197432d805a0cb21d3c389074d031e01480c68d3b0b5434e45a3847e28a2191c2fd0645013e017804e80a300bc02843b787220eda06cc03101b1035e01880d6834300cc0d0459f872e167a0cfc033033d068e01981a288eb0e5423a43cd86020f32192c2fd064916861cb85a0894f0c0c2534473872a11ca19bc2ff066d0cce17f8332885b0e5c2d1433585fe0cd2100c20115e903ee07d842c96530e541c88b2896631614597c49309852cb6567863096570eec05f83e685270a4c032469d8c461972167c69d059d2ca6247890e940b1dd44c684b28daf1b9c36b46d58f1e1b52044c08914092c9e2508158964b034c1314b2389d217fa349c78f0d250a2607682888df7072c14746bf8766123a344c35f0b1e1bec3be8750838b07141af86890d7d2c8622983f6963f03541314ac9959218c258ec0cf07f9097e018803304bd2c6e4c1862c963317ac58bc4e30bfd2c56231846113a11ac635880648eab120419d83e48d8b1d5436246b18d2e1dec3584b138c0e18c236cc33107f911461b0836908a11a7636c806485271d5434e428d8526177c1464b11913e22ac22d889c864f0bf41934b0f860a12f2586c0cb07f12c2e1dd83d28f030e5c1c984d48d17) (ReplayFast.packedGroup 6 0x228c2bf8101113a17cc51c85d10185040620787e704ee09b4418819710e1030e08087ad113a0ccc1f384cf0176030c2f18871033a0b8413145a9914622ac44a8511133e180a119c65f111e19ac452866d0b5208cc44f81271156117c16286031702228c2c285f10c9e1e643ca86e50d661bcc5ab851b0a4e22844188493043a09dc13584c305e616c43f38871030a0a642a7823b04ca2d3c42980c902da2db25c0c51116af2254566c39f090d08ce2d4888f0cda227c093865f1156117c02d805f0cd622943d68487073e0e745668895083e102c20a87e7113a226c13b826d046620c443888a3032e2d5a2d4c88f0cda227c093865f1156117c162805b00be19ac45284d90b52193c3cb87010c06121c1cf8895133e107c20584150be21f9c44e8b81113516a62d48486959b115c1cf8cc3112a1c9c20f84150fce226c0968bc0938b0fcc26949a38586162410889a30c9d1a0e21c83070d0627141e8499f912a102c44e85f3082a226c20f87e70f56225c65f8a55065e02f44cf4233877617cc3d58891112e161466287970f2a1e4c38086b30f42295443880bb017a274430784990bb2130c1198acc998b161452e8c47058a183c4e84cc3873e2254205889d0be6105444d841f0fce0e741d287ab1122225c38889bb197e295405e8cc3065e161452e8c47058632ce3078cb299871bac37486a1170a16243274cc18f5a134426a849d0652228465f889506660cfc201830b113532fe2058415113a226c2f98cbd87760f92376c9910dd932ee0ba8b5896cb0e945b24cb9817603a25b2c12f043e2d942434cb787860f8265ac585167e193c3078b36996718444e84cb181522032257c7910f2e1e544fe86f50de612bc1a285b502b600dc10581b2995f22ac2c2889f113a2c4452e832b0f2e1e5438086b307ca32b62e984c09957174c2584ca987ce174451c4ca7804a0c8a0d3c4df0926069a652c7410b69328e1cf84fd0b6932862a785b0993f1f9c64ec0ab1019326e135888e8e831d042604c9993162c2a645c8530b46322a0d3c7130e2e27f434f86b3095e0d040d384c4992f13043a487450e021e4c1f28c958ba2311a649c98b0e25324613b87e6991f0eec1e78974991b09ac4384c8b815a3226050889297972f2c4064c879136029405b8892990b0cac44e4b7396e6093a641c0b111352b0e11f8ac2990312f41ef860298ff1c043a44c7d82ee05a44494c7b893a134a513c519144d31e6438860d11152f2614e8bc898ef226c418889f114a228410e843b04ee152c3f3863501d21e2c0908aae98eb149c3014c738432154c638c2f30dc716dc37986e2933308642a982f3133218ba637c80f182a2152636c179097131ae20189a098d307f463446fb84921bea078c24b01e20a42634c1530399298e1158a6298cf17c4195845b0982121c397874898cb0c2c24985f706562b4c4fa87070e1a264434f84c10b4e0cfa631c171047a0a8c1274c61804202e262fc23b04c131760c28a8698b70cb437486fc98b3130c2608187133e0cb2192c02306492fde2a48bf698af091412382fc93ef27dc3d04c558bba0fda629c13b189f27042d84bc985320a84429880d189e2f22628cb4f189f05b45e54c4d855e2d3c0b6898e989730e42ab8c49931a1e1c3174c478be6116c3244c458c5e27042d74c4382fe0abc5a74c4187b22e5c18389d0987f10ec61ec6310f0a30ee3858a889873155c5be4c378f0a30d63858c169867134c2678205840a067a618c4ab0ba60f42617c3bd086e2ffc3184c2d8aa608545634c2b8a3630a620c8602984f2d6443a84b89347268c2da49dd93ba1202612c823184702cc5fd4c21901602cc3b54c1f902a02cc3914c1d81a60f2c50c4c078876301c3164c15855e305260dc27104ee21ca095c3a50256275260cc5b70b620e941ce89d2982f0eec5684c13887618b43c2870b0e72304a60acb4f004205b45b14c13969e056c25685d315a123b65a7817d02da23b2608c54b181f0c2c3178c0d8f0a302e3858739151b2a342554c09932e18c2603c7850e160f62602c82b1807028c3a54c018ede262c4fa4bff8f0a1c2c1e84bc584fa2f125f6c90d17d92ff62e58ad097f7208c051876097f304b421d848907a20ddc1d44bf7892a2df2082c105021e120a4c7c0b3131d2ece2e984c4922b0e3c1c58491093a2ecc48a4bf58f3e20444e842898bae0efc1444bf3959e18b25f8c85317df0abc406450d8a1a12940cd84d09793093c120823f17912fb63e288d713a12fae157882a97d32094157886897cf207c157886297cb160c3254be3903e028c059878297c310f42a8862c97bf06040bf816f17bb1cc4051880897b70e241c6848097b309043b542f985f20bd41e843a78e0a0e9a5ebc389071e16ba0aec49702b91f2648888db0f9227425eac58109812f4e25084ba97a302cc3be4bb38bd613025cdcb9b176615343734b358ea2164a3d9c92300260024008877c8aeb241c3d9456b97a215aa2b6c56d0aea2cd25e8c5650ae22cd648d80130012004400a456b92aa244c2b5801300122cd25e7c5ed14a92f3610a821d10a905760ae84ac9797028c5e4c0b311252d262db8b49074a1a625e3c10907a610fe1bf843e978b09e43f44bc3814602cc3bd4bc1886a120a4f3c9e7118d2efe1c4838f0b692ef61bc837707b12eee15882b31011))) (q (ReplayFast.packedGroup 6 0x181c5e487ab1122225c2828513114220c42a5821d0276314c563877f0b12160c1d1839b0e2226ec58a8aef056e0b144e883c107ca0f9c19d80bb185e09a46434425911e016c454889f084a105c44d843b081e22743d6841f0666225430087ab1122225c5e48b730cca22941cf8bcb0b8e173c304860b186a1e14395875f0c6a120424485410a9615442a9845d025e228438188530d4220dc5f788a3093a2d6426781750afe328c4184bef89ca0cac2c38ca497970eec56bc43b15ad2e863c28b818e162b421a1c4e506560d0a5b9c89d0776227c21d88ab1622181c2f986310efe1e143c487110e162b86397875507a1109644f88990f5a180c21280cf16ca223c4cf8ae1114a199429083350d052b8644f8603084a2d94447899f019e016c3d685a50cee2b845b683350a360d24293805b115216945d08c7696db033c54c83fd0bca1964131499f89b2016c454850b0a22141428988a5112a2284418839f0a9608744cf8ac696cb016c37888a8884b180c26c889f00b622a421288a30a1614442828513114a22544508831073e152c4cf86f116c92dae31689c709012d9644f839f00b622a4563821d111d267e02d88a90a96173c447821d16d616da212c89d00b622a45b284250de32f244474425914a180c26c889f00b622a437885cf0ba21824305888f133e225428d8527114220c42a5842516d71d744fe8c3910a620341578c50933f223c2fb860309b2016c45487ab1122225c1cf832b193a226c4cf843b067e0d0c185830711421474418821d007232942c389d1024e117424287158e2a0f92378c8a50bee180c26c889f00b622a45b58895073e0cac641843b07761bc24d4c43b19051bc6318877f0f0a1e2438886f10e5e0fa41a18489017600dc4d44b6b89b2016c454888f0a36149c45088310a9618bc4e0842496cb180c44f805b115219942908517111e22ac44a88a11792181c61f8c829573136c2f8858515712cc626d8b3096af22740678b1b96360fec1fe85e508de098c132820305c12c6e3d68335099629fa55dc5f30b0a2aea23fc05b11522d0428d852711462284418854b08fd2b8606783c307f202bc32c8263048e09144494a838a96228253ac5c90b9e277658d85fe9353048407449a38a2e2762370c26d193d11fe10e84d91792199c45584798b0a314a212c21d092611e439a87390e22109223ccc39095a214c0ad8bef169d10962db85f70f56224444b86e10f0a2f2431a862f08f2109423f85d107ce306408682f2933f016c454889b07761bbc365c98b15a109a6122819b04d11b2663f83ea8a5b0fec1fb811d012a035a21acb3f0b9e130202fc6cb0d921c043c98ca880b7197c455866b114a223c336889f0f5a016c451843509b2017c44a8335073e14b44cf887104d609b416088310fce14744508c8b0b0a08642a785b50eb61d744dd89fd0c9e2a6c2298c6b1135267e336888f0cbe19ac452805b114610d426c805f112a14b43d683350c02226434180cf01a61f9c13b883118fa08ec5b9468387fa0fec57085e5023e2c7a02fc43509b219ac452865f1156016c4518585111e149c28d88311142087413b826b09261f9c438823b00be2dac429452d915617c42968cae886b197c02d88a30cd62294447866d0c0610d444a899f0d0621c2296c2eb0a59267e27288ab0be209b416087e7081e32ba341c05b114619ac452865f0cda180c21a889509ca22ac2f8888f04761a0c1308265056e046c65782e1081e034c0fc87e704ee20c463e81b48d0719ac45284e50cbe22ac2f88585111e19b444f818507b620c410e827719461f9c3ad840f1322227419584c68b5305c450e452d89ca227c1cf88ab0be2161444e8caf0656319c17485d314e910d632f88ab00b6228c2f8866b114a1614447866d083e102c20a87e7113a2c4444d827704da0eec4188871047604041edc18f179504061308265056e02ec4d4864e81870cdc205833480b7197c335888f00b622542888603083e1f9c13b826d133e20c443883470476065c0dc826104ca07e408d82e080b7016c32f88ab0cd62294447866d113e22643d58891112e0ce41cf80c30c021d9454183db114213bc4cf87e7081e105c44e8b11113617cc1dd89a30d0604042678b4d0afe14b45b289d10c2210d44ee4101911e19ac32f80c30c020ce43b2899f0fce226454183db1142040442985e300bd0f6e24e86010cbe19ac44784d3099e2d3429a85a916b212d420b832102960f6c3f388930bce09b41238870820319ac45284ef0201267e44c827704da20c44d588708ecb1eb419983f3081e1f9c13b826d106221c4399c19714fd16a624e83670ac208ce5ac8ca70969040633588a5111e0864336889f073e197c2a785b70ebe1d94397810111360c2c6054101913e105c20187e7162204b424340c38cd62294447866d113e180c26c85050a262284418827704d61f9c438823b00be214c0b08a010616320a02fca1d02fa168c644405b8cbe22ac33588a5111e19b444f805f00b60b1422f812704661c9c399872b0e5a1c444dd86e50de21bcc3278585114616a41cf80c30c0613642828513114220c410e827704d60bcc2db87e710e20a642a78b4f10a605b40108c8881870e7c455845f111e0b143278585114615fc30080c319821344277849d1141030e19c88ab08be223c162864f0b0a) (q (ReplayFast.packedGroup 6 0x176c2f184a504ca098438e811b040e00fc03b40e58a26180c0cb878104760994130803102361a0407283f3106e134c32b82070bb612944d580770e3a298c01f897681cb065c11d82650062144c30189cf152a03941998a1f09a605dc0b485db0e392ac632f82d505691a0611d81970d0128fe11e8a3e91c7206447145838c0e17cc2a584ef090a160c2c4862f06861dfc1cd83a313762c543264a838e8a1e4c3a487010be60f942e8864894d30cac2f9845b192e173c2e98b4a9427145419884d493f3187431387b293b705bc4fc49a98e6e12b24bac0cd01d116562ca84a309a1140e2818ae280b72cec3174039807221c402d826d111d2276201860291370064028489789b60c323d6c73b02751c7e4cb898b0876284c56844678e3e119a06bc11d01ad11a65cb84688f5704b438bc43b09051bc65fc845d15611bb632689db090517ee1e184030a5914be2fc80bf06562bfa242cb930c950c3659f8585172504162888a948183146c54a405b911e016c2fd883080b7016c44a8a970fcd016e3f3805b11520c3441880c1113e107430184d90a26148c29788a3114a199c455860718a22d943178c53111e1dfc17489bb167d030602d88a90182228c2898485113a1bb41c0849d082e041444d866508760eec452888f179205e453484b90c6a0c145ff46ed96e6180a242c0c1114610962898a908183121428e8a9119062274195803910e217e423b805b11521eac44b843b07761bc445284e50f5a223c5e4871715fe095c06086310b9e131437684248e2f1c4c38b89970d3e30d23d6c89d11562c443038ba68de311dc5784485807221c42fc833900b622a445084df090a2a4444e832b193a226c21d8c8f17621c1c12b86e18e222bfa242c4df092600e443885230a5e22941cf8485113a0cac541830b11361b84447448580b622a4378839f00b622a426f83390f5a12fc19a8975113631ac4d484530c6a2b143c4872f090a0bc44474a8389562e0c19f497589de152c185843b12ea18d42e98abc94d315042a9854b10a622840b884b68a5f016c45485230a3a2a0c45242cd8a3a180a082cc67081e227420b889b0776016c454841d113e10ec4558c39007221c42fa86070f56225c383870b0e2226ec3c2872b14aa0f9457786490c5a3064082832b059a169c29783a114d1319e207889d082e226c1dd805b11521074568889e98a3144c29188a30b0a229261cc40f083a2c4261ac05b11522f24212c05b1152199c332889f114a0e7c21289a90c69109602d88a90a82152c45081790a3a109425e8b590c060c14451840f190a0cfa617c5130c05306644f805b1152103c20b8b11113610ec2404c0b8a16180a5b9c8a107c6016c454841d082e227c44d83bb12ea2294578c05b115219943788b728bf700e464643818a0a180a186c039193621c2060c3bb065617ec3bf87850e22264438583e915e213141e880c1061a0c1c1c043c18b0a0f0238ac71509012fbe22e845513a12ec62548493191e13145cfc6b30e192d5e05d82649677173c2554b1b86560fa2587cbc9025a31ca562cac50c6925d618584ef0672152c25483cf087625d4386870b131a1e1425585cf0c592b6e29389c894971514304862e9393105430149c78b12160c4e849b9939218c21edc019004206da0bac39f09ca292a01cc88f00721f9c13b8831047605d41ed826482eb00e43f3827710620f6c01c817507c608ec3d68b9e906f144c26a47658cae081c170417580721f9c02d88a9113a05d445286710cca223c44f88ab179204b43038837112a09dc41885230c06100c44d843b0c621e2c3c287890d221c2c39784890906114c4cf876513720ffc1dc83d2937302ec06f47658f5a1d94061499f867a0f62448c185098d20de0ba88a5113a102c290860282eb22740ba888e88ff152c1858c06884b016c454855310a6150427e84e5106232ec45143438a9613bc5634269881631d20bac26902ea0cec44f417586862284134805b11522f2401c87e70c0604b402d88a90816100c44a889b073e10ec13b89d510621ca44c589970c6a18c42a085530ba2214c1e88175161d0d0e134805b11522f2401c87e70a960d0c44f812d0c06102c201889511360e7c21d89d5138e18d21a1c2690677101c301426980b622a45e480390fce180413488ab0cce227c096899f0676228c26c805b11521eb4293851d112a0cd4450854b09260d0c44d89a10786114c566872913fa265c2558635060a10cc1f043438a960e7c54d89d50e5e1cf2134c05b11522f243038269056e109441885130a3a228c4508b3f0a960d0a212c039192109a62d2805b0c8619dc23f87ad04d20cd42658c5e84d309a462f4343946604ea134c0390fce1804321805b1152169433b847f1636034c44a8bc904d2226c4d083c309160f840118893031e0cee13b883084d3136402d88a904ee20c4289851d114622842a5813b0e762a6a01cc4250cce19c420e888f114a180c23f8b57084a223c33888a5083a180c23f889509b2016c45486671156181c5e487ab1122225c2f9826911460cac2c2833b11421474418821d18a6151441b855100722c545a586490ba62ec201cc03907460d0c59d85b4906f1614161818707832cfc4dc84c68677152c55d82c595b604ea134c4250cce22ac2f9888f0ce2229420e860308fe225426c805b1152) (ReplayFast.packedGroup 6 0xce40ad8adb083214042c784bf018605dc0b48251034a17f41bc8719056e07ac17489b704c209fc3b488b501a2064c36880770d8a01e4110437988b617cc293823b02e205e40bb816915b6082c6478339199a2e6449187d712421df443682e905e2083410b8bed035a064c1da87970e021cbc52a8487090602f41bc8ab2876b116c5ad864f007215fc66783b500ee0b4c06889b6999f17141a88385064d2fb622d85f304ca098452d80bb01a2295403b89a505a21e4c5ad80388b1f116c2f98adb0416149c2c7871917320eec5f6866b12c2065c4bb8101068e30e62bf84d497db333c4ae4b99926a19ac498471988b617cc64d8aef116e217c3c882ed1871163e15b82e904c2065c45f4501834a17f448687c5125622ec4a5886305d20bb43358665041a085c4a789510aae285c30385f30efe1e144dd87390c96193423084630d0a019438c875717da14045cc858e97db124c2c584b1061e2fb246ec5270a7e180c20c8269047615cc0b8817915b6082c2d28ccf19aa334c66b8cd919be190c33b8ce1186a237410c886299c322e410c8860986b0eec61a4cdf99b6086466ecb2b1189336e436865f10dd30d62fb845b186a16140c2810099b322dc10c885e99ab082c29f85a5199e149c301841904d215cc0b8817915b6056c6698cd519af22fc10c886699ab31dc39e87390d1e1e1466a88b71172305c45d4cd58a960bb410c863510c610ec42f4cd3917a08644324cd18a9631dc39e87390d1e1e145f947ad8a961eb463b4c358b0a17cc5fc8c350e8a02ec3c98263056e2972667c5270c06065c0dc834709aa29943404ccd918219ac4624ccb918e19944604cc98ce22302649cc9314a901f63c587850d221c2c06f83d900fa0c440134cc795b621f229fc53f0ae6330e0bb81690a4e330a662c73b18ed330e3018415192132fe1638b5499530f8405282fc8a7f149c301857302e2149c1058c8f0b5a1064205853f0d5e09b45d3866b11151abe357880e8a7f05c40bb81690a7e32a465f8cc1910209b445d4cbf853205c45e5860d0c0e00e41528cbb0cca203c5d3c26d174d32ee463826d111932a643f826d117114fe64b8be3195214fc1208caf8ed209b43b5453f97961814306871d0072025c04c8291052a179c29f81ff039932a61768ca78ed23296051880e993f2f2c3b14c8f805e00cc0dc4c378c0e155c61b46af82d205dc5b145ad8b5a201435786650ffd1abe2b986af0fd1322656d87f498ef152c50ec49309b612b212ac255167d1abe10c81710fc516b62b98adb0fea31d40b885ad0fc6200c33587e904321ffa2d6c41908161fe43fb87e905d20bb437c45738d5e31d420c87f9082a1fd4293820b03760d2c13487f719121ffc02281b5030a1fa417482ed05e208643f185730ffa06443bd824118c6287401c8c77100515ce3ff87e904321f8c2fb85730cbe200c21d85ad0ff6152c31a877f0f1226443978bf90b5627522d6c43b097212f424885410c6a1dfc3c489910e5e27542d685ab098515ce2fb87ff190a20142c28a5d0f2a1acc5fc87fb0ae612f2646c5f11661322635786710ff2199433588050fd2200c17482ed191209a43fb4c898df22922641c0d10ef51abe6418adb0a4e082c0dd8045036a00cc357860304d210646448c8d0cca19ac4938937128a2544463896f05da09b4446818f03261d2c03b8095179626dc30682d30071323601988c1123625a41368887031e064c58389b7002a034403b4c898a4e082c0dd8603083209a46418adb008a06d46468c8f116e231430388bb117232241278c9d85322f2a64dc607087628e464c8790991f0ba4176826d191e21fc0c78c978ec63256051881c991f323c43e818f19231e3c051881a991f323c440818f17c5323e37c888b031e2e92646c66b118209b4443818f1917005405188249907149c10581bb008a06d42d28c830c86180c642834b083209a41a38c8b049e28741598b6104322022645c6430b4a00cc0c285e30476055412084b90f060dbc3b1874d0ed62d342f980bf186a1d82641c52719061694463826d043222344378b4f0562321630184190ced320e293820b037601140da86af0cce197c1348adb1906321445b88bb1172231421d8c89049e0a64585cb0b17961c2c3068785007218d4631855310a932260aa82410ed13216176826d0432321443f887d1102222c4288c63190f31e45e54c858066063c0c98b07169e01dc4db80d101720abc3984c83872e0e5448388b51246242c48782ed04da21ec34e803918ef18345e54c67916e314605a880e9873265c50b4c37986e18b261ac45b0b0a2fe43a487450e021e4c64a83e6983308d41638258858b231445f854b0b0a093c5fc829905892fe624984db09852cee1b0839107262cec1a64bb190fa02d44054ba790a208644434b938a4e2e0e02681ba8d5f149c30ac04b037503b614986af13a203b430a8286822b0a9c45382bf1185036608a80d896e709140cd826496cb006407448eb8c0e17c42c2813b18a61dfc17488ea969710ec3184b3b803a0c9a588c24505fd02160da8085036d13360cb8513099a2c4434085bf037129961238261040e195c132809d162229942d04aa1848e2a82588c5e30946098432b85a095e3065c289883709a20fcc2f1826495c712740bd816b05fe134a340c02f032e144c3c0883709a6)))) (q (q (ReplayFast.packedGroup 6 0x167c29c85e682e7089c01f817303751bfe12286fe93f72ecc1f44897832e099206cc5530275026e04d80d88ecb065c268826104ca163608d87648a6717c42c2854b09b615cc2d882b70eb609844c884c9830a2fe2161c9c10c59051e24985f11322181c4e886850a8e162c29986b70992051c0c6407b8be20b0c2c6864a804f01ec01388030d532d1436086a48b4f05e412789db0bc6090425c80230ef5009e03d80270f8a1fe22b9c6070a96225a013c07b0ae6201413487f7004e32241dd8b810876116c30387850e561e4c31684810b4e311a2b9c26900f61fdc0138adb0fd21fd4333865f0ff2200c21d85730d521c2c3c289fb14770a645398bc893f718d431885530c1a1f8c631803893bf183401c46a984d2305c3fb457388760eec0bc81710ff61f8c2a5857286f317cc1bc407b80f61aa466e86a900f6009c1348adb117222dc4638667117616cc14c843b161516ce35785b2921b05a40bb874a919b263c40d47c389b60baa354c6a90c56190c01385a50a4e321236fc0a301661e0c360c23f13f50de622d83788d5301ec35788c516c216ce407824f014608fc059876880fb2d84127407b84da01f403d42eb8a96314a03dcadb10fa2b6c134807a844315fc2d942019036313442f407d804e01f4100822101ca09a463a84191272149c09686c105d6250c14c823b0f860cdc38f86df0d521ca417989d5056e0e641318261017602540c780df0ec600dc011835085d7197c17589448d8308ec127802102d2325a175c299054e00e40728613057e1e3449e420184da1b0432f82011116197c13482ea8f9f08bc0dd437d812a2ac44db420186fa1b0432f826d004e09a43e788cd0a9624340b88c6304022f24643490d84da2144432817904012336013837d0f9e233414c8bc911bb08f4631824f004205a45ee48cd86fa10ec1dd85008f9f10ec1dd85530ae50df6360866704da09a41be88808d8309b401385a500fa149c36087cf119a0a6463a8c8508320a9c1598881007203945bb8613057e235e4a4878d8f1a0bca466cc75083222045a7816917c51f3e4a887c5883231d2360c0270b4a149c3608cbb190a2a745a7816902ee3012360c027025a169403e85270d8232143e287c785320a9c01c8b7f057e277a3e2c23b169e05a40bb81790e3230d40728bfa8e331d3405188208d83116c360826d0df2222a38bc61d047a0a9c14846f990160acc05186f18da208fc61046d19016028c127816918411a965e187de80ff184c5bf8235175d009e013807f1996333466485f31176116c3f4837915b622da1bcc3bb06f203746498ad08a7f18ac321867680ff009c134807f0b1e1b443ff896904da199c4438adb129624c41dd843b040205e40b889550d4a21a2100c23b0a7e1834360803908a60b5434e8c63136e098404a818f01b208043e646d180fe163c01386710cca201465d895115b624dc368853f169e183401c82a510551b4621d83bb02f205c44ad886f0d4b155c2b9c2a10a032e8431a407f80fe14043ff866b1005140603f826d0a0219ac4438b75169e05a40bb8c8a8a0309b4134888b05d720a43ec80a301662b0c3be4109929e19ac4a5407f804e17cc03e85270c56181c28085730d4a09b4614888111ae24343e2807f15b6056c0b4817702e224ac3c1886314760eec2ab8a170efe1e2c3c289bb0dca1b0c38581db02120bcc15b8095136d04261758129020e1934325810906fe07bc46646a58ffe19c43fc45738c0e116c352843b0d8215cc0b887e305421be4362c2eb13711b0609683788d4b29241368cc300fe2ec22d6c2a1142d140601385010ffe1fec33881790ff232242b9c45b0c0e17cc21d853f0fca0b0437c82ef0dd914fe64e8b4e8a03009c280817912aa19c456d8947125a04b422d83788a0309b4013807f110e19c4440812d08b6331c1bcc43b06f101fe13485270c062d3c56d8419053201fc1bec7c7103e2f8c0518ac280ff181c5e5807b90361efc0518ac3131d009e134807d0a4e1fdc45c893f044219c4335866515b608ec49c8943128a24a409686070876009c49d8179049e0a64318871f0f0a1b7c354870b05e60f6415b8305136e12f405d85c301be00dc0dd402784d224fc33589430ce224e421d8665128a181c45c812d0476242419c81a500f6093c14c863113721c7c3c2845f0dbe1aa4394870b05e612241ec82b705860c444db80bb01be01fc013422184da09a443f407b82e2056c303833915b609a449c88b9125221843e08909025a0a8421d8557142e26e4360878b0f12117c372872f05e61224161807b06fa2aca03ec527067206942b985ad0a7e094456d816902ee180c0bc817104d2106446e8221127222e449f8929127621843e089090ec60bb4178866b0cca083410b8091128625143038a17087626e422f86850d4a031c03e42218a4e180c20c817915b608844a388bd12aa24b4174866b0cca256464d895a8443149c301841902e22b6c0ad83390a02088466582ed05e2163c368866512621f3c48c86c510d11b4643789250fb624dc362c557041a085c1dd843b0c6a1e143c4870b0e5e1bc438b458f890e19ac332896e890f259c32f8968844305dc0b48221076b19ac64543798906326439442218672056c56d81710a4e180c20c8501044224c44348967087630da110c5270416323c30181710476) (q (ReplayFast.packedGroup 6 0x1fa433588030ce21fe40138523097e0bc43fd817906ea291c25f87e50bea0b0423f86070fea10ec318877f13762bbc325807b08ae117c2c5834486eb06ec0db82250b8629140d1434582f200643f5879b0fe2148c028807900d202144e881a306ea0c8c4d142f18f3a009c25f8335013220143f285f50fd20b04335880308fe181c33887f90fde1fac3cd87f10a46137c55887f70bf61fd41858173087615542ab854705e21f8c3778791144a2bbc03d8037166e0e841a24ab18926137c2fa82c108b628e419587970f2a1c0435983eb04ae1312368c2990da127d65b088c48f631ec43d4826d0f39277e45a87f304da21ea44dc89b036d046e132811b04c1275645e826d11051b8605d86e09343208405987189313029405a80b70e9d1f463c2870b13e91f3e41186c118451d0645f826d11091956360863381461756059871a8b6f21f413688b68b4f0f342f3459d825a0e7c638458f806200cc13343f18c661e14385873918610fbe05b877a870b1d042d74173887605cc54d4099804e197c332866701321e743f788030fd21ffc3fc839f08fe0fc43fd81790a3a169c16687df01460abc15280390c1a163c27287fd093a2d6425c859d070a0394585857b0322187c42b859b06de0ccc1f7865d003a26243e7458f8fd2200c5ba87e287e3009c3f784ef07e211fe5e482a118c61f8a1f8c54b035e29221bec16902ee0c020d7c39f035d0bc64c58997160506be21d8ac50c6a0bc43c4872f13a905ce39d8634813302640138173047606bc184c031006609920d7c58f035e2d3c14c85130a3a180426c86670cbe190c184882901460abc059877d0caa0adc37f4309866a2d3c14c823b0cce197c2db830906fa0fc415a8ab10c461bfc38e80b717c60e7c4078b7110350fc63338b4f05321f442a5837d0476197c15280b5016600e41f8860d031e1bfc561862f056e19643bf878507ee1b5439c85e102b206f414285d509560c2c42f847f116e0e7c58747d1917a251c1cf8b71125a1d2605a882086130a6463182af0072183441088230a9618bc3c287390cce2a6c23f880f16ee0c2223fc92b014a02dc23f87828613152c31787850e72124c255830905ea2a6c3c386f317ae1e24397839f14b2311456685810b0e206c3cf845317de31ac40e45b7969e16dc15788148b6f22c433388f7025a2d3c14c885906fa307c37f82b705aa277c4cc437d969e028c1be41af84761474333865f035e05a40bb817104ca00c404a83f08b1f08ec28986650fa223f419a858f035e05a40bb8265012a00522c7c6430b1e147433289550cce252c6658601147616dc498843b18761e1431886350c1a2bf401c8c6310d116de3e880a5016e005423fc6ff158619644d041738132144c28e860109b2199c332865f0c8605cc665826d110d05ce371802701861d240b9826d147622042db888282e7009c06188bb0f6222f445f83350a96124c0b9880f054a00e4306847f13b302d445b41738d82093c2f282410a5a1da445c80b715a622da04cc6670cca197c013860315b6026406186e302e62e0445d8c51116e203c05180b30ed21b0415282af00722154306855308fe301c45e830513b12e061368881073e28ec2db888316e221f405b80a507be27643b54b71825a275438fc71f0e511bc6360824f0bc6090425c80230ed516de1cf826d1016028c378826d054a0abc63c8ba7068505ce01380c302b605a40bb817902e2329c1368ba702e60b944408883073e152c27785b706861d742e78b708e9305c40bc815b004e030c357826d174e22044418885073e152c2778a4318ed1b8e445826d118905ce1368881110621441cf812d09de0a8463940c3916209b443b40998c06199c32f823b02e605a40bb817902e2030c132803101320fc232accdf118a24044a7896112b2336c09682f3073e13942a786e2818705c40bc817702d208ec333865f0066065c06183f10caa108406983cb136e19641ff46558cbe199c11d816902ee05e40b88033014a0fc63b4871d0e461e0c3be874d0e6218141cf821905420d0a0b9c23b0c06197c1278299013203940b98403016e0f7c1f881850066063c38e83030ec21c8c3be87630caa12e419584e5136e1d3405d874887e3273c01781b682e7180c33384210476026412782990b3e199432f83f102e60abc0598b0b0066063c3b4871d0ec22f8c60f87310efa1814272839f16eb08642a98ac6961706d4042822e8b3f064c16d826082e7180c33384210476026412780b907b6064c0b943f185aa167c1f889b682e7000c32f82b502e62c2c06a881900ed2c2e4db8819160d0266333800b014a026404a8421136e039432c80c307fd2b6e30186670cca190c013858f1996252c3e8891b04da221c11d8adb12aa05e4127829916161084498871f0e521eac2298b751702005406983cb07fe03940614b81847605e412786030cca197c0598019004603940dd84bd0b3e078415a4b75831e1bfc0428b0696171f4420180a5016e2b0c00a4adb8cca180c56d893115cf02d44124adb8476199447e86671296190c665858f079e108456d895d032e2b9c5784adb8876199425f8c3b0f0a1cac3d584530b3e00e45e48a148e9317dc2a58493098a1d0c3a489970e0218bc2e883e89567152c6248c76953b06d400d81b88b3f188c16a82430d3a0984131819307da) (ReplayFast.packedGroup 6 0x2662178c2f70d9d08c628982f083e710ec30386310efe26ec6238711077617cc22d83e50f0a1c2c1e887890e5e1d5451c81f314aa04341c780290906120404086850dd20cbc1bb86970e0a16141d4422d845a01a411842f985f23102080c5f302012a4e1c68bc686eb14641ba42898ba20a22500c4fd140101fe2f9807e82e7137c0b949c7871e271a4dfc5f1137d29be1c68b1494db0e3459b479d8bee1e72367c38d0d9d297e1508ca494a313946324a03902e2fd2344c30914051a06340868893f3103452f49f38a122b8a23fc00d08fd23b626d8aba8f4b0abc47645bb800a1e9213fc5bb04fd275626f8a9a939f2cec4c049ad8bea3062061c0db0185263e14e8ba29313332445d48e7816a263a2b6c0a91785158e2b1856c90af128c42b48df9132239a453c91f11bd1bae31289f8827f00d409f4337806a0cda19ac0350669004601c88a68013249c00480108d0f0ef41df86870dd5226e0a981a08dd71bac381832d17a921d624983bb06560c2c26283d5973e0f523dfc3bb0926137c1858aa283ef010c53781bb03ee068a3dbc2290b890046493801300221d2a3d8c8f9058a24ea3d5c0a30d8202cc3a5479d8e22264465683e88e83091c3b9471f832e17ea377c30b07a91b3e22d845718b51a0628f8a6c8bf7142463d41e58922174c4ce84b883a307440f245358612273a119c49d099e2d341b3853504650cce01a83328b7f021402881b685a3090c0c982d104c1132613085e507ed12be2498795095e1acc26442c589ca1614534427f83c214d42bd4255800e00641ed8023037612e40fb849d0345030e340807904fe026465d8027018621cc2fa86ef0dc619dc38f89d50a96095401c82c70bf6181c36082990c5e1dfc4dd8b550b7e192a12ac71f13aa026465d86e30c0e21cc2fa807904fe08f463188550d9e1da4360816905320a9450b80b90efe10444dd86030a261d0412a82c48e3f009c28e81790a76028c3b484a1097212dc05a88748ddf009c04c807901861b3c3b48b610d8117ee36787688b7f1d042bf8513094a064426840c384fe32ec061826d0bf61bbc2df46f1854e1b02377c0c30cda1b8c51d86ef13aa147437885b708220e0464087410a82139447546f18a3a09b43788a3b01860f3c38f874109ca23ac2a98851055e14ea38fc49d184d1bbe13684ef0a9604ec4758785110a1c2c39c85130c0610442db86d186162a322fdc26d04fe32ec0ad816902f205c43b589d510a209042a786d10bf6330433686e3142e1eb43c288850e72144c5498603082216da2fdc26d08ee16fe37c867684ff221c13688c080f30264013866b0ce201e413f87b1018632ec3718cc10b7e16dc00e89d50bf60a643608681195e1b3e051853a8d0302cc29d401d8a4605e400e83750032148c0288069010a068c25089a3096e159c19145fb8876181c61e45bf816a14ee405826d101d14e626f8b3888ff003c56143a1832e13542df81b484ff09fc3388523004e180c23f8989084109fe3358523004e227413f87bf120e11fc1d08c9084ff19ac291802704fe1f64491847f174a0e8611d85230a7109fe03c86710cd6148c04c802704fe249c3ee88c7047611fc1d0853982ee0fbc5a7822914c602cc58f82d305690e864a887dd0e96034c1328197066a0fcc22987ab135a1c7a13fc27f056e1bfc30386710a460264013823b136e0c2458f80d30a7214ec48783a10f0514ee11d83090cd6148c29d85fb0ed114ee21d823b0612148c0bb83ef169e170c5318299004618c425e87851876244a29cc23b0612148c47887230743298c1f7427f8c0e01e43388523004e09fc3db88f7116208ec21d812d08fe14ec39180d304ca065c19a88fb07e617c422986ec84ff19c413f80270a4611fc5f1427f8c0e10ec13f87911316265c3188299087608ec127817902e22a2445e82a110c909fe3038523004e0e842bf82f104fe0014005800f0796034c19a83ff08a619342f88bfa84ff148c1d0857f05e20e3c03c86070132009c29c85f10b16193423f84570c0e19ac29185a504fd156e18383d884ff09440d285fd0d0222b413f87690d9a0fbc37389f3060e156c603468184760c2421d812d0a7617ee21d836f0e3a0c0c17e836d0c52318c39882a10c621e1461d8c6d0e9914ee0bb83ef1476082c52845398a46009c29c43a18c0e148c04c80270c9617c41d082f10a73309423fc169031e10b6042889a87e70f2c06983fe87df05dc1f943a18be2148c2df8c8f074208ec1f78193031e10b429d85390bce0f2c3b0837d07e700640dd43ef847606d40dc8265003605a406987608743148c4bb81970476180c13280d307e61a021a2c24315550bc65788602825f0e84097848881a3137c2498abe80f30bc41288099100a19ac40186070ce21fe43f48523004e06942fe847f0502180c36686cf00f20d143c889970c62291c21d87f480f308ec3f9879d0f361fc415b8b850dfe26dc1308079032601dc06a80d107de10821a2c5230c0619ac40186070ce21fe43f787eb0f3a1fc451c87f708061fd421d86310f0a1c2c54483d915a22e5c3fd83070b960074373864b0b161ff2178c099100a19ac40186070ce21fe43f480270fde1e7423f82f10ffa00743fd8a47187e1fd200ec5230c0605e45ac849d0b8616e42b384b90376133c00e833308060c8a178c099100a))) (q (q (ReplayFast.packedGroup 6 0x2d3c4ed81811521029e32f855f116a06943d3836b06c200142d2857900ea01cc11d8b4f0042060c0a6814b04c20b8430e80a705292aa63d388b48abf22d43d3836906d60d842af8b4e949f008452783ef13b62a460d08bc2949f056c0028393072e244c0c18ab3029605445c44a118146238a4fbc0ad0fe5273e2c284e7042a26062a98c52923714445b747bd84ee1fca3d3c26b10f515a6185854b07a2293c31643ef8a0a0fba002c0051169157e2af88e287d702ec1f5400586d60da41b0891b0ad20014291883d04ee2e7a2e2c2a1189500162b4891b072e0e440028665124e19c4487866b124617143d3883d045201e442e82a10f7a2a4448547bd83e6272c48347a78c0e09dc3f986031396103c483890b087607cc2f9845b05de0b943764661978e248a31ec0a9056903ee0648264814f03ec320409f8f7a01cc03580a7013e03ec3d382948b8703c4053871a8afb08f403980fb052115a648f8567916a0da41b5836104f62e7a027c12d009d157e0b6817d0abd158e6308b4e809f1fcc1b4836b06c22e62002c04f123e00141b4836b06c22e8a253c5eb1551013e002891b06d20dac02789130ad615a425385668abf028c38d44a78a2e217445a82a10ce2199448789270c0609dc3f989cb081e241c0f9890a87430fbc1b480750c0608ec4db82610342003c250814b0972179c1ef83ed0799013e48d836b06c212a4027866b0af90c664fe89d4835b03ec14a419f84d622d2027c4a9000a06942a0891b0f7a0e4c1b4807500d60e441cb85630abe17041d08607009e245c28584cf0f0212940cf85c3174a180c0d6817d09ee0c0c5d788f1014a333a0d6c7bd169e05f43388303121e02946098906809f150427083a10c0e12a40d288b5035a23c42908a950ce21fcc487812d009e241c4e78c130876102c43d890b08b627da027c39300d60e4420a834d13020c6402741ad874222d425f8607095206941c983950c7a241c635890b0ce2243c0d68ab110f506b63de836b169e08ec0d684a702fa05b405283010bcd18f631e8671121d18f621d8a1113a90e863328926835b2d3c0be816d0b761c6a002c91b107a00140d683a10b830da41b583610acb0abc47143a1923e148c1148171049e00740da41ad923620f400281ad0b8208a40b881b486eb0da41b5839506c20e5c306860711be1a7449341ad907a0dd448d80050ad2244c1b485630abe17040d6876f074221ec2ff84f304ea23c4512804d0fe50e861ba8913032e245c26e85fe86eb17ac2f783a0835b265c2a08c6311321834317829d1169001641e891b1772001448f88b50b82170c2a0836906d60dd449185650ad6198431e89270bd22be40d64b23809a26020d6c39307220e5c13d826f0fe621ec0cb823b122e093c59181ad02ee02c46674af9916a1dbc4fe826f10f6065c5ea8a29122d0dd645a85c10b86247c42e854106d20dac1ca8361072e18ac150857d06ea1dbc4cb813b0c5e249c30688df0d3a268e137887a86eb05e445a891f15f2243c33489270bd2268c4788179072617fc274826f06e92be60bc862b116a247c1c984770cea140c48b85eb1646268e5c18bec8743245c0cb887a86eb245c1d0887a803b0e4c03a83970bc608ec11f84cf034500165dc891b000a19ac4914005916a0dac1b0862b0afa148c1f7885d0f7a01d41508179000a068c4d18179059a0dd41ef834b01ce00721f7c393072e2be2002c1790a46063c2e1867103760fbc487871b000a1994493839300d60e541f982cd121607cc48386b1082e01425dcc91b06d60d845dc857d02f20dac1b0857d0a322f625f6c27b0fe52f662e181b49773246c5dc887b116a19ac5e8c26f123d2ee65e8823b0d82093c132802117712f560ad8b4e97a30d841b4836b178f0acc4714bc384ca2ee604a871a97670a9c1274bb1854a238a591cb2311e12ebe0738019009d2e9e05080ad0e352e9603a8b4f033d2e8e13e8b9f8fe62e6605488e2937b12844de4a4389de0e7c52147b192a61ec44a34b818cbe249a4dec16b1379272644e89c906652dd608d82d100ed2dc620c840706652da64198b5f905e09bc42541dd83ba28723d9c43b0f650aa6124816d0552093a59dc793167d2ce613b87f482c713c40b1831115852cde13c88889653262c4fe8a8c9643066c1304b15883a123a587c99113762ae45ce8329164119f631286230b4107ee0fd85a0874f19f41d34b0d8b0a0baa581c95712ca152c4b54af18c0e28e2571c5a515a613bc4224adb95b62b8c4a984e712a92b8e27084f112b92b6e422884909b6211a569cad309e213f447c4ad392aa13dc47e4ac38a9612ca55fc40f083e0cca55dc5c70c5d2a8e463866711752a6e4b6894d0cd22592549c5ff0f661dba0eec58516d1015602a81dc86ef0c2c1bb4a7788762772500c4f30da1266621d83d88eaf08fc5ec406580ca1d5a1f8c55706160fc23d9c98b132e2fca3aac55d096d1a9e1e58b0c818f0a4c35380c688a3114459446cf8cce093405680a9014208ec18486cf05461c140cd84a503ff046c130815903fe0b82382c71d06de0db431446cf8e9e066c252826114ee0562358c5211391159e2b3855d0f6504c635881308d2f114c34e468581461b045e8456f82da05f43be455f8ade157c3d9448197722a4a1d4c17916bd0a261de828886ef0584500432f8542) (ReplayFast.packedGroup 6 0x22d4027809f122e18a443d82c10f020e4c1cb8837030a024c02f801d135a226202fc45b00bd027e049804f0f02001416288f1004e1e04293841f1645024e0278005116a190c00089230f020e4c1b4807500e60e544858c6b120e024c0cf840f04d20b8c166860307fa0fdc478866d1226136428980cb0bca1774487830b122e0e7c2c284af1752226405385410a9e217415582910c82027c07b40a793aa27fc2d740938002248c4858393072a1e044ef83f310320acc36085d4802f005c48f80931132029c48b8629003b00041b086eb009e190c491807500e60b8c153801d0afa1902053c005002e247c0278585012622643ba86f30eee1cbc3b7898b0eda26ec3c088cb0f720e4c1c3839501ce21ec0ab890f02ce242c6358269120e23c4272839f0b6a22d416080a7043e0844325864f08f632d42e8830707a1059e00b891f009e00140ab890f01ce21ec3b689bb14ba0b0445a4157802e247c000866d1245039e0008923002e247c073819f121619b402780050f02243c1628a9711e1039e00b891f009e00140498899116a161400089230eea1bcc3bb872f0f021fcc336890f025a029c01388f0814f00041b086eb12460014272839f0b6a16bc24482190a8210cc42e82ab0c81024e45a8017123e013c309876d13761b1c00089230f0200141c98395072e0afc5d4864d122e18a441b851310f60614267823504b2178405d83ff0cda242c22d890e809f00045c08922802f22d40498017134500760008923054e08f400285a50f020dac1b08c630039005e0008923000a16943c0836b06c208ec2d4801711321bac1538641003b093c0bc8578802f001445a87810002248c11d85a910ba08643bc86e50eda26ec141829b002e00744938663009d024e0008923116a1db44dd878106d20d8404980a704de21ec00b89270cc618fc32a844e802f226445a800500ea01cc3218ba905c2005c48b40a78f021ef40e9800112460a9c11e83610dd61e0403a807306d61bc40e681ac81270004491844d103100760008923003a0bca035c6b7170901463c085150d19007615b82bf067a249a00bc78107260e5c0cb82610bc6135a000c8b50002005c48b4001800a007448984db00a2247c41e83750002181c4938667121e001400e89130a961e041c8836113be02b40588327120e2b943d34001800a000442e821900ea1694035822f00a2247c41e8375003a244c2a587810c5e1e1439c8017122e136c63b8b0d158e056c4938667121e277c1cf8b9311e1005e41e8051123e0dd43c08393072e20dc0c88ba713bd000641e878100a2247c1ba80050c5616941c9807500e60e541cb8c6305be000448b8513099e180c2ed865d0c65000641e837510f61e0463188990572183411a801d122600142a5862f0efe1b5414282870f0a1ce40e980a711961ee424984db18ee17e42558693002e051404980010d6a059a028c83d0e35007631580050b4a1e0403a807300d60e541cb88df0a3a20f41ba817904aa180c2bd8c6305be00740db80e700a232141a5865d0bb612e200ec7810a3a180c0bc825507de01d41b0801d0346055c12789bd097207841ef81bb06960c8a2bdc3ef0f02147400285a500ea0dac1b0857b161626f40d1483d8f0220f45e448df8f02247c46f889917a221ec41e837491bf0a7438d483d85421ef6631885c8f03029c41e471b86ea268a319c677083a277a1bac397072a0dac1b4836106ea237c34e862b000a169431984d90d1a245c27184e5123e3214478468d814e20f40cb87808c67029c41e823b07260e5c3198917032e18a426b8265123e129404a871b04f627da319c005014e20f41b5836906c20dd446f8c6310ba154c10c8397072a1a7423c89268abf08644c0437585060dd448980a7107a0da41b583610abe063c31988e28abf08ec053883d02f2093c03a836b04ca02542af82af0166073c593871a86eb0dd4002854b0c5e1e144d9868d123e13b413d87f3014e20f405680a10e36063c53f80cf15da242a346c00506ea152c31787850e721dfc4dd80a7107a0e44314891709b6124c5d484ab124e0c1404c868d0cce2b94483890f0f4f06bc478468d814e20f41c9839518d602c405280b708fe1c6a330c32b07c918a6053883d032e144c3c045c18166238a2b2c5530c5d157e1b0836906d6238a228c68d0f250e863c989b31631029e1b4836b06c22e7c053827d123d013e027890e867b0e541cb86170cb9067e1c98395081e2c72053c36906d60d840538661014e0da41b583611762226419e89130c5600140cf891709ce029c14c88b5043a06941b4807500e60dac2af890f0cce249c31482e10b0a09ac15f8b5518a621ec13b87990aa60e843f986e510ba180417982af01620484228455f8c1a0cf44898005033e245c27380a7053222d42af885d185a0e7c478851b152a1ef22afc5c1014d0cf6002819f122e139c0538299116a08741b4836b06c2124c58689270abe22643068c4b0679157e1ca83970d3a1e9a0cfc0a706d20dac1b0819f067b159442e419f814e0da41b583610cc20fbc4898161000a153c27880a7053222d410e8393072e067c43d83750c5e312c616878b0f0a124435c873909ae133c25981850a2206ac19e88f0814f22d40d2855f10ba029c49182a10f4e01d411d8b4f06ea293a053c1a500ea029c1f78aa90476)) (q (ReplayFast.packedGroup 6 0x38c33580a90c0608ec1e686c90a22146c089881d0693206c4118ae11049044e30180cf033e26dc1a4811301d11b2654880e3079a00e415f86130cd602a4364838115ba245c51c8791131602a440d88211516205248bc84115ca168c4c746c9857e184c19a819f103a28e43cb8701086326b440d43cd847610c444c82a70c3a245c0078b4f02a205341e643eb8efe08be38883eb045d0346068832b0d9129762c2899113762fe462e8a5c95f3208c41282c510292b96494893f127623d41bb886095c330d4410419f819e067a56fc86110b20b144344add819e067c5b98ac781422ace05682fe821b04341f34ab1819e2dcc3d3443184762264153861d049e003c00384a5029a2ac41e6c5e7052a10c41e64ab1819e067c5b982fe95530a8c4364a91924e298e3dc8a4f815228de13c8806922f090c0678917002e052c5d9433d8bca0cf454c48919322224238dc60d09b21a2c31843d587760c2c1ea88ec85cf1474291894711da252a071c71b014202a405680e3141e1d3a09ec45b05cd044e089813d05c120f65bf832b0f2e1c0441e4a2f858a0052516c7b112a928ae0b481770f0528860568782845f26ec11749f982d205dc3b449f789ba1a2a4efc16902ee1e3a4e2c16902ee1d8a08ac11512d526f6054882293570284056878e931f0284056876291971b04465422f8e2226441f285d10ba6193411784c49303192c03d858b14d91c6e54f871b124f02a4407471b8e36247e054881e8e37293438d8927082e268c48f89ab01521e042fe823b0532263c127801101c6260448b491f883e17f4054891f002226ac5bf87970e0226b6487883c935702a4207881c934f103c11d824f014202b407189810ec5268e054881a9303052c53f497b815220a24bbc58b05f125ce054881c924f02a4491c279104d247e11d82a7049e038c53f814b11310b9e0f9843b05cd069e18581a6922f090c00b8b5d04c5244e41384171035120e121828f04c207f60fe889a85cf2bbc1738482921f208c485c32b102901260178048920f0c0c103813e91e313d42ff48e3814202b43b448df88b62f3a465c0a1116b02b43a7489984760c24442c61d014221ee056871c90bb116c0cb8a390c920adc2bf82610bc604fa41ec45b197920661c58b3c8fe700a40168aff0f811fb640e8b7f10191ef64a18b7f1151049e09384828f7302a441347a7814202b43b9478183e620a238dc0a90e351d0622d8b5b134e295238dc0a1015a038c53f819b0e9d1bae39d84b283f7134c26a84a303f50eae0cb8abf0a260eaa36cc3bb0f221e5c4c5870115c108ce28282328d8f05a40bb87728d6f180c28586768c7f065c11d84a502d207fa2bcc6c10c7e093a1a8c4a50af1006e00d802506a11ad64ed85a30ff60ddc3f1468d926e17cc49442df801e0b7a344c9030be623d22fdc82b0be620722e1c8b904ee2102283c74b0be61d8a225cb9512d90d5e2f1819708960d5a020c40d008111c601184b8833b170400985c28083033c19889f9183a141c53c86d910ae0f24019819d033611c41808077008217021edc19707b617ec19e82648d07065c1334655819a288231fc0210ee518ce4b785f5111518a64b485f3127d17764b785f112c117564b785f31285170e508877a8afb171c5a5457b82ce25da2bcc19b09a5159e03b8157163d149e184815701cd13460c78a2c855b0fbc156413d80d204f2024c04900ed132e627862e895f0874651448d8b9625ca23dcadf0be217d4442446b918e17d4439444f95ba17d42f9887e889b20142fa87e487b7065c1ed444b8a121a021ffc04316ca022401081b287fb107461780cf04d2180c19a8a9907fa17942468a7b036203a21f7c30b15790eb6289852706690eae26984d50bc6099413080c9040e13321cbc32918710e5653d84cb15310e4e40285f30fed0e465ff8b1283c307842f885f312790e1e40285f10ff90b461688b250ee504fe26b813f09a10dd6287859709a90dae2b084ba86d3178c0cb84d3153a0cf21b0c61f0fd90c86225832086af065c19e85fa86970f2c2f3433d848e2c42193c30514550c8650885c100261e0a18ec4ff09ea23e218bc321063a0dcc508801305f90b8e1218a3685bf066c29a42d1848a1d0201ac031006a0fea156c5c70d550aae4818527109d09664a389d5129107860f0896284ab02ec117c185056e099a0f0c5f7128906b604d8290834717dc49f40d781ae0fda000c00116e9067e000868282cf000453140138002004a044c0010111055e0008b0681cf000451740bf80021a2204fc001135501de0008076812700044bd404180820c5c1d6835680eb142403a404f832e14542028c1d066211ac26984a3094a229c0278772811b008c1f04087931a12aa03fc197154208c4289824305a2133402f4075893a27cc34085be80e7021c04681b880bf2714132405189e212b2027c31707560d3200ec96b129e101c4a1401784860992002c95f0a462572000c0010ace247c02785f10bea245c314887a8003001400b8001123e17fc58c84f9122e23c4028887b04de22d2000c00112460074336890e803b024c02788b50c8600044918781072601d40398397013e245c31488370a26133c43d82e3032212442ed801d0fe6017c48383bb00fe226440c82ad0b85007604f89170c5221ec04980bf0039017e28989ca803b) (ReplayFast.packedGroup 6 0x1d960b481770ef51d8e15b82c1057e1f9401c823b136e0984153824f012a052c010877a8e872d145a746a98d521f82349c49d06ae1d92326c51d1109110e32584430c990efe1df86928887117c4e3402f805e2a7a21ac513094a1d8a0fbc00703ed0eb62c28991137610d20fbc51d03ed0dae24f836a805f00bc48f432591a22272173caf9103900be01783cf14ce02ac0174101875a09a463589c3059a047423a8365088600de1928cb6805f268c01b82e7113e0a643a1802f118a07cc48388b8805f0b9c3a18a970e86227c14c8037005e21fc160890f0f02181c21d81f316261f0448488f505de1dfc3c2878908be1b544dd870b0e5e192c09781010d6e24f403d897682030b0432585fd053204041528039046a294c0f7853105f11e06487894301521e02487c90705cd21fe173802f111607cc43f8907881e180c468c5230ced229643588a3855e209a43ac78510bb1ce43858cab07a11fb636080ad01421df23a1c02f124e1d063dc826f07cd10c60548808806f00dc43a43ad875a180a01bc431006e2d82218c03710ce0b9a20fc2190a9e121212cc54f061900de44f874305820b9c42e82590cd630bc01b82b3103a209441182a71776086416280390f8e20543a08121009a32e201bc2e710ba227c12c866b185e09a430182cd09b20acc40a88251046208401b8bba84b3103c20f8abf05660a9c5dd8815103a1fb43cb87950e021bcc21882590cd6208441284ef0a9e0e7c468489f85ce1b04050889b815a2266054874e90eb21d41734885893e158425b412788be049a43acb8d0d8226aa42ec2e710ba21c65b088678d82238a42ec74304de1ee2429c0a10e9d20f61c7838d0c9d1efe2a7821914862a3a065c3cb0196180c1d683fa8ec706442694743805e1be41734117851e045c14a43c990da0a74429431b8792003c18d46ed938e32cc32543c98c3a08f4153831b049e05440a685e7051e0a541e48117822e03da36cc28f049e0284056814d0ed51b2611e824f014202b4362c16d0e9d0bbe30382ef05ca1b12177c60715de1bb43c882ef18110d4e05080ad0e8d00f601e802506a513460b781810ee50f9e054880a8643110c1904349901609ac403431b847a2212173c0a9101e02a440380a9005e0b9a080c80b122620a440e881505820402173c26b10150966335823284172da4102c13d10e609cc461413d84d62cda098c4d3099e052c1024113810204c2084c23d1369040622d843b0db22bc2043c70d0b9e021a073c18102de1d1a071c2c1057e21c2045c1c9113500be54f80e3022608ec058802f18ea0b346178603066a148c0cf8677145a18ac2d480a90116252449588f71272218c08482e70a9e1d0c4fe82588117148c26c823b034e0d2449e892911ea24fc01bc585073e153c053402f924e08ec08980e3011600bc0218047016200dc56e819701ce29fc08d8001019201dc31f8906806f028407181130116013419a819f006e040409e894d129224ac47b8939128e1374195830b0bfe0d040d8c69f0ee904f60268047008600bc11d813d0362257c3648773031e00020d8c45b036224bc03788f2836308ec07382b703621d840c78a0f000202ec3a088a28363116c0378994827b010c3b180e1141d04060268043005e08ec0bc824f01c208bc53f8303036222ba045c23b0226038c05080b10116065c00b811b0af6040428a809f143e05a40bb82fe820308ec0cb811b0af602841aa8add016204044a6892b11ee24e44a3894b15d61dbc4c58a8a820308ec0cb811b0af62b74199809f09b229fc05d87b912e60f9c068c76d0bfd00ce0508353007a2784268831b00660bf2045c08b01c6044c050823b002e1efc19b806d01a204044a3894b129a252451584e30b0a17fc3b68775132226ec3798bf91752061444f81b30002082c11385b10a9e218a080c973137a116c11d8101027a24cc4988b1914ba1db209ec45b047630d44b289710bfe1db43bb871113761cbc5e78b7f027a02ec4528967141e2262080c23b12ae24b44aa89710776161458c81010eda06144c889bb0986173c5ce40d180da08ec29280d1007a05dc0dd47bf819e067c5078ab2851705e428c80ad115d022e19a80e3022602840cf808b129a252449588f7127213a419585ff0eda1c4457f80bb141e2882045c0e302260cd40cf8017014208ec045828b145a25cc4de87bf11e630d447e47bf88b60b140378964851708ec0bc824f015a20f4117c18f0dfe12840ff828b02b1022e050823b011603440dd8a3102ee05e44e286c70ec21d34117872281a3059c11580cd017e25d2045c4d90a32022c4af8953127a24bc47d830b180217fa045c51909b2022c4b9845b0152205405680a110ba02ec06680d102ce1efa42eca7f141e061443a878e8f7f06140d9815b0f7e277a045c9571276022c47c483d8ec61c8c517876080df13a4195806e87cf116c38889bb07ce174442e4355832e14244f98a1e811713a4045422f89ba022e195845b00df08bc2ff406d809a147c268835506a60c6c5068c57019203a404580be802f00c4019806d00de163c00b82e0845f08bc3b646c991fe24cc41e8010834f2b7c4334113923e2a44071860302261adc33b85170a420cd40cf80b101522074403881b1046208440a890f034e10c2089c0a90162044c40743cd917a30d445c41139522))))) (q (q (q (ReplayFast.packedGroup 6 0x3841da81d3057e0adc014823b022a0de4398824d014207340088c7d04f220c20e6c0a10b1e08ec01080a90ed609e43a181690efa0dbc1b6861d0e2e0a3c07b807103991d0e42687430e8d1dae4b587a70e8718740a6828e8e6308ec4db82610cda03240a586df815a1df21bcc7e710060a9c30e871700420a3c04b814d0ef5045611d80e1076a0ba415f82b700520de436f824f056e0afc08a82790e6220c405680a10dfe224a398c2a7109a02b405086ff0ef91b7e11d8039136e10745a782a704c2180c05d80cf019202b40c2867109b2250c3be89671642063c4b0884d0b0a1ab44808c2b0d222562356c32b15fe31fc263469182c2153c0ee43798fce0f6440140e186f2038429dc2c107cd03861bc80e10a761a4405080a902ee1b0440346998d8e212a348c0e1169d14ee15b82bf04f214ec00840e1849a038231ec831054a201a0bbc80702ee1d3a073c17901cd138624984e116f903861bc862b076a074c31e8379076a0a9434c8923100e0adc2c7823b015a02843a7818f140e033407081b3036e059c348469984760de41da82b7005226dc20e80c90c0602b4338869189b20b9415b874f104a2c842a988eb10451a1649f88eb12790de615f83cf0fce0de415f87e705821f9415b867594e608f44db8261012a008448b80b88b570a9c55443b5876a0afc5f882a385460a94404453f8fce0a8c3f143b585820afc15b83b50a7e16ac10280e310a2318c41745ab8476093c05085ab04f21846308817102d205dc3984611905a05f40b687468b5721ac0b687a68a7f0adc15f82c1076a1f9c3f1830718c61f821dac039047a093c01083b5014214ec3b5816d10a114ee050823d0152093c010826102961d3a1dac0210fca1f8c4db816d012a1dea014c0290c8600bc1da853b10860a643fc8643198209ec4a6807912962f9c10c853f129e1b7c15382b300722ddc072861311ad14ee01483b50c22210a1dac643005200bc13b87f881bf05bc5224083969e26dc1308021012a052c3c140298c86020c01480df0b5600bc0ad844304f609b41da88888a631a1441440df8a6200a4041815b0c8600bc2d5826d07da2d3c29d864301bd16ae014808302b6190c0178803168a093c11f86a48a6300a4041815b0c8600bc13b826b10061d0c3f2449b857e115e0ad8456876b08ec12782b30769115e22183d90fce09ec0084443900609ec4b543d9847a2eca183c27704f22002177c80304ee01e442640298c8618ac33a843b0c0e18ac321802f005210ec31580830c8600bc3cd87eb10fe07cc3fb89770fde0bbc2d5803908762c4c3bf89bb0c0e0afc32584570f121cbc09787850e161b5456883d90bae0c1c5298443130207bc298849a8b57056c11e824f06f30a943ef4109854a1a12041c643005e0424468808301bd0a261578a1b049d07b6157824f014600840b6870481bf200c13b81271099020e32188d1021200bc041887f03e61fdc4bb80df0fc2049e03c867681bf10ec303887f0c621e2439787ef024e04bc3bf89bb0fe21e6c1e7826b187e1f943fd80df00721f7c62187e3016615b40f6816f00f623243fe41ed8d321ab421d86310f0a1c2c3bf86d515920be40e1828881bf1f7c15289db0ad9031e151817f049d020e21d86070c862344084802f005309b413b812d06f20fb4177823b071a117c4d589750c621dfc3c587850f1226ec37286910e161cbc32582f3166612240f680830b56263c4cf80df0052031a4bac29905422f24127890f004225d24d5c26d04ee0fb411d8379025a10ec3038643056e0b94131863101761e2c3c287890d221c2c39784891356169433b49ab931e267c06f498f931e009c03c88fc931f210441c897788162b624bacc630d822f7248bc2a5169e052c2b6487f8fbe0a8443f8bc887970f2c06983f891a3042433a4885910a21aa44fc6ff171d2216442882690eb0c2c43a862c910b0aa4579487f8fc60aa42b646df856e0b0415f88810d5300e411d861d054e1c5c48b828e82130424354881f05661b7c13b88428c231b045f1443f8ba2183c308843f159d042635481090a7621fa3c6c17702d2005229dc2a700720afc30982b3053204b45dd82770a76201c33580e5104a208c10c878c90ff042415988848e33046c0b381b2876b09ec41341098d5200bc43f826d04ee0fb45a780210b46042401c83b505360afc136827707da2d3c096821905e61b744dd8b5b17521c6436080e518491efe05185348e3309dc40385c3108e028c5a180e70df320e43df884482132d3c0108109076b0ed45d543ed818620ba084c23d049e008430e801702121b040bc80270e3a1c6405187bf1029042610c8021047a201c051874701ce052c0a8884504ca14d408487bf0a9e0fb441c8603168613640ee88468b471be441688070b46234237cc89f0df1245e04b8916928f1be441743b58d820ed248bcb4f002e00840a6871c9227028c0598014921f201c41682a911a3028c5d6489f8d822d3c44e802117b9227611d85a890ff21fc442c82704f61aa243fc6a910fe09b413d80a3111208ec2bc44b185f60bd425888da90ff1aa443f827b109521fe13b86a9805e1aa40178b45005e09ac3f2887f10021f7c35ac23b049e1fe42b680a30cd6276c0a5816d0ffe1fec29a87e3179a1ad42a784f10fde07745a187fc90ff00bc3c0c2790d51) (q (ReplayFast.packedGroup 6 0x1be03d80290c861ee411d841d0c06005c336896112b201bc0a3894280df19b4037815b0ce2259c3678a8b076a1c34436898d151d01ee03d87b9005210741c089bc80f701ec3dc428b8b5a155c0b086ea80f70ce411d80290c86107400b86030ce214ac03d814794f60e540cd813480f700a419c862b083a180c338852b00de056c26c807a81030c2c2a58c49158501ee054881d104220941858a8b14122b0a037c6cf169d00ce04880e10052190c1e784bf010201ec03787b904f2051c1d1830d02f202b419b80a1074e0e5c01988950c260a2a019c41b009a147c019428b87420a2a1d3c9010efa063c4f043a3909a0e5c418866f0c2621241d0c3a1167d0e5e1ec80a101cd051e01487b904f212fc3218a63061a0cdc1cb8613074602a405683a708360134050814712e217fc3b789fd07aa0fcc1ec880c87e7056c308878d0a9e28a21eac74d0de222821d3c895054e02843608722874712fc321830d066e240420d804d028e19ca186c0cf061a283c5634397897e00a419b80a9102a106c026814712e217fc3b689bb167e2092037c07b097e024407080290c860ce419a83a707aa01bc186c409019e2a6400b8a0f026b02b4050830080df13a42ff876d132225cc037832b026a173c32284c0826b13a42ff876d13761dbc4c5802908ee192c2c583bb090101ee040809101c20c341d3807b02690a2e25489e50ecd04d625f8029132a106c02680a1072e051c19b80cf141e04d445a41478a4a27b203dc3a701c20244040830d079e0ce403d80ad01520284412874f09420a2a03dc4bf06720cd41d381a50c0e024412880e100520f5427485ff0eda1dbc3bb8711137627f437a883d15de01ec22983a30fe602a44108811103a0c2c4ea832b08c2118c2aa8651028d0f5604087b901210e9e048808114c50e8e2048b1c86f318bc3c28739136627542ff8956861b181c59f879313662c5c3dc428189b6152c14042ed8152208206cc2a101b10a0630388eb05da0c32040c09104a2038401485fd083a19b43388081034a0ff463a82cd05021b341bc896712b2250c1ea890086f300a420e860309b208ec4ba80c7020e236c488837911f1020601480910cda25ec04880290ce202041cb40c78ce20e5a040c60701c202441d18029083a180c26c85fd04a211dc2c28b3f0f321e443ca86e5132e1acc3798be107e60c345df85b50a8a154c06382f7010228ec0548bdf1041020631882f3086e02041d342f785ee0bec26040c7805219c420e8603097e0ce4063852a87e72f84176821d0c62292c41a883b050210dc3698702818f181c59f87950de61614014841d0c06136418685b50aa60e640638bdf1475031e3cb87010f22265c3cc86e50c0e00a411d86430c620bcc2198121162a114c1eb897314f6033c23780a9136e202410180c705c10f5e1dd8660874700a433683a312f50ed65a780a10add0e8e014841d0c0619c426c823b020e0e5e0548824820f14cc2a582ed11d502463218107060e20043f0823b0122200c2d487e3072e1ff40cb826107461ffc1da87fb02f214244d8820716150e8e11d81970236099400b850f07462de21dac23b032e099405d85a5076a1fbc28a809f06520cc43fb8aeb160a2bfa1dac54f09da0c2c2ff8b290edd0e5e0488803020e08ec01483970cde1ffa1cbc801060e1f8440185a90fc6038427180c50ff605e45a340c58432153c18681dd0c26115a048c107100208ec18387e101c2190c30380910ffa065c00b8265023602ec06287ff0a1e059c1d181b50fee05e40b887fb0fc60da61508a170efe1c444dd8aff072e192a062c23b032e099405d86070c86169406287ef0a2a027c19483310fee2bfc38889a50eda1e4c575864b0ff615fc4d840c58c0e13e42ff876d0ede26ec4c589fd0c9615fc4d887fb0a961b42048c10710020c1c3f080e106d21ffc321887f0122005c06287ef0a4a0e8c0c786a4874708ec08d8aa102ce1d940da40c5897e08ec321833909d20cd42ff876d0ede26ec4cb8aef08a60fcc3ef8765049e0abc2b687e3045e285c3fd409190fe08ec01480910fde14941d880c50ff605e412787df054a0abc2b6818f0942037c0da81590aba2ab2062c60709ba17fc3b6876f1376265c325862f0b5a15fc2a087b70fc502463fb86070fe21fac3cd825100de13a4195846108c617fc3b6876f0eee1c444dd89970dea2bfc325807b0c6218bc2c5843d0a821b9c53786a30ca20314182830b01221fec3b28b0886d3181c083880101c2138c2288b3e83f7065c2898c2f080e2dc441b81fb14ca0da429a41078bfa094407080290c86041c0d28079004e0a043ff87ef0d9a0e6c3fe81cd0fe21fac43f83788737144c6178b71013d0de630384e5167e23ac3c885510a8a265c3738343886e18c2083c0290fc2041c0e6c66d1005041e3f887eb0f36038401483cf0c0e21fc0e687fd16821fbc33887ff043a13f41bc840707021fec2a5830b06860bac09d83a3073616243bf878b0f0a26ec372870b05e6041c1eb86ec86f31ffc3f787f10fd61e6c32187f70666160c11987fa839b21fc315823b0c86005c07080290ce21ffc10e84e70b0a073462985530fc607b43ef41cd90fe08742b984e70ff623ac06385530fc504562c284e50d59038e2c287c281c30b0415b80e1022a038c3f2888b047a0a9c30e86d8822b) (ReplayFast.packedGroup 6 0xa3606d851d0c8607ec19d847f1849087e28e8179085908464898824828705e45a740e3861613bc546401d89b616142a5860702761eb40718c450efe087c1088389132226ec598864b0056050c160801c851720945f486c112250a262a58bc90c5d022e121826109060a34312808b18d1099632183cf031a2d044aa88fd15a60c2c14581fe83bb0bd417d84aa831b0e046158b710465062e05486c91011041e1f387e4818b1c94232406b886e0ef4564404f905a0abc0518611049e08fc5d6403389ce1a42014c2a10abd0076035818c803300a4027866f003a00cc13d8277109609b4444804f01b6190c1e78965018a257c0cb8018818b09ec13b884b04da222444e886b0c5608ec06d81070432255c2a784db03ba126c062410782f22e44127401984760984132811b012a1b1c2bc83d905660b8405c81f9003206ca027c03304da09ec00e888904ee212c321804f02f208ec127822f171d013e00e803304f6013c4b280db0886181c1368889047609dc42587d512ae041c287819704c2099408d82b70176059c0da869902e22a8443583691281041e083818a850314940b38257032606d212bc52502ce185403b4253831e06d20e2c6ff05a1062e019801d04f6013c4b288ff04ee212c292826d111208ec3ea882715e6063c0b4811b02ce06d2083c03304f600744af80db088600cc13d801d04da222411d895704ee212c0c5886b02e2228c127404f8066036c00e844304da09ec444823b04ee212c014810711fe071428f804f04da09ec444823b04ee212c0bc824f12ea181c129862f0efe26ec5d48011054a209a129c54101be2e3a0e2c01d006609ec08388ff0b4a036c221826d111208ec13b884b0052255c58181c5009f257c0cb804f16f5071626d828105ca23aa083c03304da09ec00e8889047609dc42580db0672041c4af819704ca071404a8074838b00cc136827b003a2224083895f04ee212c06d84430c0e190c4ab8115904e13bc5798c110c7e0a84442410989de25d460841078066036c00e844304da09ec444823b04ee212c272810702f225d412788eb0aa62292083c4e50b4a00cc06d801d0886181c13d895716060a041728378803b00a4336803304ee09b41f6823b0c86005c06d8029038a01e4013839b003a23ec47e8901020e23e44f58b4f045e045440a410789b6041a00ec03301b600a40e2807904ee09b41f6823b0c86005c0848179169e08bc00e8825022b0a9406ec0a301661c1200ec03301b600a40e28027021205e428e827704da0fb42168185169e0a64166864300f20e6c13d847704a61f5c4748961003a13942c283bb0656095c15b83ad0dba1c1c0f284c1022a0f0454180dd0c1e0bcc1bf821f042229ba12bc23b136e098405d81850229094e019827704da0fb40bc80290c8608ec5a7822f01b601e41cd8c250c0e05e45a782990c8608ec117851d004e005c272858511d6150425b84bd0922176c011871d0b7e02540c289b709860adc3a28b3a8213190c0148033038a09dc13683ed01b601e41cd810904a50206277808084a725744b38955031607fe43487a51049042601986430052071413b826d07da036c03c839b0476005c0ff84070c061364129896112b216144148109051200e44368613057e107a129c6430c0e25d4608895311d6154c4328c6303da20820ffc0db00f209dc13683ed047611fc0ff894312c229444ac41ff84ee25d44d086070a960c2c277862f0fa21a120e2c27704da0fb411d8643079e21343038975038a19c45a081cd04662dc41c041cd9072212442287bb15c6303a0e2c27704da0fb43388847047625d442481c511d62b6c2728c2b1071071642487bb0aa620b40c4cc43100d031e3dc8800806700a401980c703121d040148033018e062420e8c2f0745062632183cf0fca07fc137880100f2144c01387ff0c061fbc3368b71100608cc43f87fb0616152c2778c0d0275031e01981cd018e1d02070c87704de23fa063c1cd074600cc07080290ce2107406381c518ea23ec0c488fc838b10741664189818e00a420e82570cda31d448040c7937a06240638028831716b42ab87850e7227520c4c029083a180c26c82cd0cda16140c486070c2625643f680390b5602442a783190eb906262c28029083a180c26c82cd0cda2cfc3cc87910f2a1e4c36b89fd0d661bcc17b825712b224843f6888b092602444ea8bf90532062c2d585430a9a094c0c488a90bb2294c1de81c484af0a0417641cd874600cc07080290fca1ff41378801039a01e43ff866d059a200c14087fa839b009c3f780790ffe139420387f70656095c30381cc84af2cfc1e0879704ae1c0457f43a380660c340ff4349840a2d7a186c0a9069107fe46787e481131a0c04480e881230864650406f8c0619c42954033812200a432183cf047600cc037830d137a065c00b826104ca046c0648147027e081c1708077008e15ec0ff4397883a0e021a9caaf0ef101be0488a4f012200cc03789bd015200a44ca8b41104d01be0378339047600a432183cf149e0c3419989bd032e005c1308265023603240a3813f09a6081c28782e103ff168433e83710b4d051e2ed84a510f501ee0678b7306a501be014806f0f72107461789bc80df00a4321807b00de051c4af896b093a08ec05087a709a2066c1ec81fe828f1074336838112c1))) (q (q (ReplayFast.packedGroup 6 0xadc25585c915dd007632184bf003a0cd40ff803680df07e4002806f051a039415642e583f60ab605a880680df020406d84bf003a01bc00e82e5035e137c2f880db00f2170c403832b08b60ab402742e589be17c4424894b127e0a2c195845b055b0fac2d6406f882201bc338847f016e029400a428d816a208a10ec403006e1adc19a41ff8ce22b9a0fcc277010100de20183c318d62d9c1b28429006d06be05a881e800b07e4146808101b6190c0ff85f10bea001421082ad125e21f410e81ae855b17d42f88039055a25844458967043b142c0cb823104760872156c03901b60ab403c8954855b030c01c85f30be2172c0d280db0c8608ec4ba82ad08760e44185898e855b252c4a48523032e08c410ec05f1542166426641ff83f2020406d8079043907e6146808103fe07e404081cd0102036c17785f501020f542e5823b04ee211441c884312ea0c2c21d839083ff073401c801912aa21244b385c70b9217d456985c503fd0a36040828d055a036c03c42ad851a08742f8819f080e00163018c2f125e00e4002421d81020064479892d126213bc2db8019126a24c40d28643047606bc4ba821d125d0a3604082658ce209920fcc1f9010107fe0ff888684cb07e42f885f5051224c4424895d110e09944b34289807207320fcc019039b09dc41f419f8c861a3401c862881bf127c3aa4025804a0bf2040c0df016202044d180de831b061419584e5078100762f8801c81bf020452440298b0a00a2016c519015a037c429402b805a00ac26240d58bd20062040c643003217c42fa808101aa2002040c0190bea17cc2f880390c86067c0c680170cd602020cfc0190bea17cc2f885cb0b8e00e4321818d002e02040cf850b0ce2180c0e68a95157e269c2078689053224e44a18c3f087615f449d8785093a1c2c26783d10b720c9a0e6c5cb0b8e200c3fc887f15ad067e1c381e1081e180c3388521066a067a040c23b0ffe24fc040895c831b1134444847b089e221c2078c0a807301ec13d8038827b098c12786c10b1e034c010871c81cf09b4444407b81ce01ea06cc84b0d822bca03dc07b01b200642fa894681cf039c06c823b00f6212c09ac8270566028c2bc40e78476094403d80d90b4a190c00c85f10be619b409a813d0566028c1f68b4f01ce056c0c68b43039a144c0cb8c2f1716027a0e6c6f9108506363e78846827b208c0728806826b210407281e0822b190c15b82bf0d51040e23888ae81b300e406c80190bea17a41ea888881b3169400c85e90be217242e38643047603644b5844b12be01ec42581971542098408d86c70206004431f82e1053a1dcc10381f91362284c54e8957160623fc26c82ac8207065c00080850a1214544ab811511fd036611d85a5003217cc2e38643079e01ec06c81af108221345a18975039a063433b40d980f608ec2d280190be2171c01c86430bba0784423826911f604244a9828d0ced01ee13b8039803217a42fa85f10c8600e403d80d58896257c558888880f701ec06a810280f7069406a830c807300642f485f50c861f941c38801007203943f04039803200e42f488010cda17d43f287df05662d3c0ad86b4807300642f485f50be617c4321803901b201ea089c3ab185d01ee03d844b12be222442580cf0e6501ee03d810388f6113c212882e80f7040c072807b1081040e0f0884707fa241a06cc039003217a42fa85f10c8603642e485c70b4a040c445847b027a113c0898b4311062b4c43b854b07de0a22081c10301ab08ec00b80d482270e5c33b40d987ce0364081c44b1562257a06cc017047a035605485fb10460206067840f16e6180c09a83948073035400c85e90bea171c2e685a50c86200c3f2879b070e20041748017047621fc3ef8081007207b43f180d9065e1dfc36a828714a6040c0df81130fc206be1cd86768227154c27e8c2d035e044a040c2a5169e056c2b6808113b61fea06ac0190bd217d432182b7057e004417282eb01aa113c3d480a906350bae3b1880085cb00642f482bf00220adc2fa85f30be2190c17282eb0a76090c542826105ee2102175c7e5070e0d143f042e5803217a415f8011056e17d42f9864305ca136427e82e9047a0bac542813d152a21da175c941152a23d2174c387072620045a187ee85cb00642f482bf00220b9432382e9056e17d41e784270a7617a42f985f10c86090c542826304c2250c4a0893d0192066c629802905d6141c2a08861127605f45ac44278022200c3f280290a7e19d21dec3bd084d10b6187854d186108be1dd842c83ef05ac1174033842a00ca0bdc17b03ed00061218000885b172c343441f8c0e10fa117c245045d0f062f883c087ff0c2438c43f38a121a4a053c4e5014d044e1c4811283f719c40fd43ed9776168a1d6c5f107590406201810087b7000c1ff4395881e0e521ebc50907b500061848000873719c41cd40838476020a16fc24505bd032e20780ca87ab306c1f643b58bee0f5a1d3c02d10310c862228320874708ec3ab437f900213ec3f04379808e06ca06ac0a9048618741538717051e02842c783d9015a05341b6881301ed00c601880d500ed0da605d8afe86330a7465842fb8152318c40442f7832e24f217ac97b10050bb621e85550c590b4611d82a1053221fc05480a1049e02b43628808843b1614175821d0039) (ReplayFast.packedGroup 6 0x21045e58842857f028c15f413d936e0044306829d0c560f3c06d80d30cca04f417282b50ac50b964db80d3057e210c027812d087626e410c85530c62114c3c387890cba1bcc397857f0b622a9426c8b5110710afe11d86ff057d04f64db80d30476212437f813d002a02cc15a407f904e222406d82e504ee01fa172c277109602cc0e242c5885e275a160c0b318050afe0598c2104be1c72158c8d30f822742132c0b30e39054e15b818901b609940e9826d04ee09ec00482ac812f14f46344009847a097c004828305220a3c130809702a631a41b78021169d0a0e14182a50c7a20ac04c8826855b09ec13681271111002631186250c4e213c3ee888d1056002405186ff01660d8a041c08311010a36350872508d10a26437886b013220b2132c27704b307fc48742318c1610dc1de41ff854623720fdc60b068507e65da8607124107361e481a7854228f20c4c27b005105460a88189109a0a74418418985320c642984151853208f45538a4c826b21fc401411581521fd2080c4f30bfd039e02685250152289440440d58016000c3bd40b7813e268c3fa409f81aa00a2040c23b150901be0a58b7a805300140148005126602040738005010209dc037884a80ff212c00cc47f171d00160028101003101ee11d87be80330204093807b013e001400c807f03f22d3c11d80a5022a02dc3a34115878605442f386190c3618dc1898012813f001403d841500fe020406d8127169e08ec3018b7b00e2246a03dc081003209dc04f401980f6001400c840b0c862b6204dc3310a5901ee04081cd00f5006600286430032105404d8ad881cb178425280368137020406d800500fe049c5a7823b16822dec0388b6e80330204093807f0102036c5a7823b00422dec0a588cd0c8600642f98c950a0d01c611d8b7b00e2080c5bc89b680ff001403f840b18ea026c04082b3031101fe002808101b6009c072809b00fe001404082770b86210c158812d0d6220b43e382191091039604d81f9013f069c41f409b800a020406d80270c86001403f809f00fe00143218ad901ca0014205809b01ca01fc14c80050672020406d864304ee263c177883f03e6210a072c00501ca040604080db004d0396321807f000a0204144809f882a2b6203fc66d000a30ac03f408d900e0abc416407f853219c4002808101b609dc0138b41109a1eec424884715b623aa03dc0050102036c0138264800b01ec002808104da09dc03f8889109601bc499407f84ee01fc425408b909608ec09a407f84da023411d8888800b01ec5c8800480f701ec0fd80050c8619b4080800503f601ec3368643066601fc28e81790cd6193405a808b093a2d32045c2e7103d01fe04081fb01b601e403d8ae7000a07ec03d866d00fe02040728011011623d447b8b7f025a1e6437280c3113a216414d821905e5022e33680c30666190c44e808b0a26027a045c6130f62022c277829b0a9e086412c859d129103960d286f1016a0f64052817680f707ec002828d00f619ac072811510360acc05980a30d821e3a08ac039003207fc2f8823b12ba08c4555858d112d039637888cd007200640ff85f101ca257203dc1fb000a020406d8115084219ac617809b00f624a449782c512550a363368004843b0e0419a41fb83f200140cf81a780722eaa0cfc2ad107d04563218689003223ca04dc19f003224c203fc08100fe0012045c1a710c501fe08a8126806b09dc4254005800a01fc0458034811b02942bc408b800a0204073800500df00e44b281a50c8600642f8844b0476257c44b81970a1e01bc06982250d3206d203fc00503f2212a037c1a5112e065c28780d300621a640424035926600a605a8826802f090c0458262800b02043218005002e2404014894f00de00d4046807f0c860c941f989350bba0062046c12d01b6250c3de845b0f2e1cbc566807912cd00d6321808d006a01fe3198019064a24d201ac51d0c0601fc01a408d8dc6190c2ea8019126a1f6406d808c80df005c0408277109900d632185dd003224d420180348053005c014806f126900a601c867112cd005e0028081013600a40fd80c301b6190c1928017011b11fc28e860302f20f7c05b80a5060612e201ac3c3006a090c19a89c318d62d9c04a84290c4e32dc04685e709420bf20fdc09b0102073605a818984ee201a014c09b000a00a420882cc80530204093809b082219c40028603070213640fc81890051063605a8808824f09b41ea40299092211c014882c8137026c04080db0c86049c04d8081031a004414e81cd0032172c303827715ae210a0c6c1cd003217d41ea80190b96181c1218277108625d456b409b800a020404d8011057e036c0c6409b81b6026c0c6c2650186147430386430ce207ec19d81e1003223cc4988929125e063410f41ff807200642fa888681370b0404d887d007219c4443409b81b6190c132851d03f619c419d81e1003223cc498892f18c61394014885e8117026c045401d830a3232002c01d000a01be05a8828803b00743a48004803b007414e801103f208f44ba4037811a32a200ec01d03f2020401b80c3010100de136882e803b07e40028081003a01bc4c9401d8c86007410e80db0c860b942018847066a19c430189c318d6257426c80d308a6122c2a580b7196e04ec3b083050efe1e1437f89bb0e72)) (q (ReplayFast.packedGroup 6 0x62621d818885371ecc3ae405b8542155c02d42938e720a1a146c245031e0de42934289851202a43fe4289917e001c05a892e8217265c4fe816102150a1e2a584ef09550a0e4c18634839b07343b7427f81522f12132ca750959097e0268515036d084624e8a8083db13cc277818780f2230a055c93101562092084c26f0fc9026e1b980130b82284417e830107c101ee2c38187098d01e649387e90186203c60a8cc9118219944938ccb199a181c4c4866b10aa01e414c880f0212026c4398b4f18a2297c0ad80b3116e1da412f843b029622f40c4807b12ee22c2084c80f05321b040598a5f0ed1026e05a8833124e1fa412888550c0e22dc21d81ed1172099445e81090aae062431688b10f0a102c290873910ba138418288bf0662026a0f6c45b07761e84365871280f301e4108887280f3314403c885503da09b6152880e8423230403c885519963334303898904a209b445e8a170f0a203c15280b5116e084445c827f0d8202cc5b1427f924e10ec39c8855117a155c419810909c230fc42e88bf11620c1428583310816026e1a6809b0b7a282a136c079101e0a94132c0b304bf028c4ed8768842f0f1418b407980f2085c460866b01e2215462881ed9996333430388c10cca2624664866b116e10ec108880f11722d3c051897702b6008445881890ed2276c45e407980f223043328cc903da093660d87e880f3249c46080791065030e4398271018620ca10bc8c10cd60ad44ec88c10cd60ad40788ccb199a181c332898919920f3c21d8211042e22e43c289770e1622c41268a891179093628b824d014602cc3b48259894222ba10bc8c10cd603c4666863118a210ec45b4211931207cc665420d957a18b20f6c46b005d078618f827f0375074630485470c5907364c58997165900de1e185e7047e00da0d0ca47016d06262ab887480e308ec0388b7a82a7249c3f4414f805224dc0038804825f103c166412d932226ec6468ab9167e2e740c28329056e114c264412b8c92193c0f58cb28253143c5304123917a231442a888f0aae2612085c5570d29042645e885502c220ca07ec18102de0c02078c1cd118a215414f888e81db038c419827d0fd1038e13d82790fc103760a5814f04c1036616a896f00522312049c5ed065613a42624065871e01942c8408b832e0dd203fc16b0369002605a8930800f06240038299001209dc42786c1058220aa004c0070312036c136827704f60ab40048011053a0a6c1f6807e80130b540a9800880d70a7440640078312001c13b884f00d606240038277109e0ab44b780930116256a049c007031209ec4b680db04ee213c03c8027120625a4156823b02121834455882b050604ba045c7dd028620ac152823b03ee0372035c82b05661eaa027c4ef1821006639b89d4800f001c06d827704f60ab400c865f0132199c332807f100e210c02780f1109204b4008860d065d0066156827b04ee001c0c480db104e1f4c48e88e50116036403f82a5055e0044144860d00322534096843b01d9006606d827704f60ab4045807f104e036415280110c1a062415782891096001c23b8a9b02560cbc2a98123025201ac47f80190faa212c11d859f01260364236856701fa042a035c0110c1a18bc3c2870b00d6038c21e855a8217101435f40e38022183431787850e721c2c472891d0fa6038c4ab83f312be13944e984ca81db26e4318878b0f0a1e24372870b0e5e0bcc5998489042e083430686310f0a1c2c3bf86d500d62b245de85d7050e042c076414d89ce2352078c23b0612188c16a82a5051e03c45a7814d04c901c603881a0838b0b54130415383a6096209ec23b12f904ae43582191535001e0c48007025625bc4158277055a213c159812f8476028c486824e8257036c003827700fe09ec095865f104d04ae159865f01b101fe22180991099019e404889d100d015e1c68082807f1c242d8403592120ac2003c2b70312054c00385df0c0a00d445582bb057a0ae4446803f04f625b201fc18911560a7409789b701760624455829d0fba18ac338896900fe25141dd882b03da21bc2a9862f0efe1c4413b884f15561f144b181e11636240a01ac27b02a6004415e82bb000e181401f8057006a09dc14e8189108620ec3d1812d087626e431887850f121c2c397812b05261c840338bcb1081019e1f18468806b00fc01a82770cca212202bc667006b00d401fc007056e0ab40a98011053a181406d813d007e02644a08bcb129900fe2ef82630b3e1bfc30f862101b600c401f85a5013218ac33d403f84be036c01f8665042100fe58f88a712ca07140b383af00ae00fc04780b300cd04f615b82ad0cce227a003c27b000d020e1c58cbd1211001e0a982b700220ae40038082825f2544096843b0c6226e43c287890e161cbc0978bcb128904be4a8843b124a1f6c31583e312ee240c097828c81070624415808304ee213a041c2bf111901fe0c4833b0ce225a413b8189109e0aac28e810912b5001e0a9801105720adc03f812704ee01fc00886670c1a0a74041800705ca183414e881f003f2f2c40e400783a626dc11d83cf01b6034c3088665169e0abc05c8067003e201c00382690b3e00c411387cb076e0e0c1b381d0810708ec03f8261136e0044333860d053a18ac09e82e5056a020c5a780950042052c64f42e5857e) (ReplayFast.packedGroup 6 0x20ec04080cf081a08ec2cf82dd0cb20fe41e5830304ad00d60d888ef0842248422589050b960dcc161891d0bd60d7402e806300c20d641ad85ed006a0cc42f78879089624142028445163a11020d8c2c3123a112c482835d06b60d64031806100ba0c940d885eb0bda17bc222803510f222cc00387f10812033c35383bd084906c619282c3123a112c482842112420d741ad835900c6018402e838903621f241be891909f20b141b7877502fe05e4379885b056220ea1bec44b120a0fec213892486df0b0c48e84f908910c96161891d08422484225890506ba0d6c1ac806300c201741d787270e5626ec4d9832510760dbc2ff81b103f20b1427487c9124a24641808129085222ca1b7c32510760b0c48e844b120a108449083af0e52262c21d835d06b60d64031806100ba0e341c485c70bd612345b587c90a820c040bc8335096d0c96161844712390b0e2258905084224841c785fd058623bc192838306de10ec1be8bdb10761c9c39689bb0de607e44928665116612bc48c43838bfa0dbc2e584211242112c482837388762f6c3658728864b17f42108921089624141b7843b17b61ca44c58bfd089624142108921070a1fc41c1860285870b0c2258905152a1102161c44b120a108449085fd06de10ec26c85210a360c9448c891106e6152c2e382c317ad113e1928602889b13b4511842112420e3c1c4854b09da16ba1b7c91d078e0dba225c0b5102d11261c7838b071217fc3b687770eea264437a86f3122a0cfc56585ae888b0d741ad835900c6018402e85e90bda11144924373884224841c7838b07120dca06bc33101ad108621088b2884b02b436d4421884a1082223c2791165109613d8424888b100c01a44419166001c3f841b187160e24279830b067e06c42ff443f8bd210d622886488867100c58e442984de21e2213c09f116510963f8835d06b60d64031806100ba02a45014421923a00a432f892482572f5c095412381e2048a1bec37d065d06be2f881ae80f7139c03d441d88ee19da20dc4770841106623b8678882f11dc33d441588ee11d2209c47708e505562478154827304e40aa413382660552208c44102a910262048154880b10140aa4407883605521d9c3b302a90ec61d88154880711b40aa43fd888e05521fdc66902a904de09b815487ef11240aa43f3883a05521f7c66f02a90fb6331815487d7101c0aa43e7882205521f0c66d02a90f1e333815486330cc418c43af88762f6a1c9c41902a90e1600388b287070e341c58389082e103c20e89051212055421d83bb0e290df61c7838b07121364291851d123224441b9c54b09260e121b7c925005222ca111c227044601da123c0c905c503ee12380fa86c7171c2e789a90bfd0aae30682ab13060b1210ec08b064201341994217881e0874106415582aa0d8a0f0c12f02f614740218ac1066608440f08312835f181c2738553042a16142424155835e24ac00388ba80070f1c00189cc82630c0419c831302620e0c18c83930ca612e40aa821686db05845474363923e1fe21a9c21906a617fa18ac40106e5097e0cb825e85530c5428d84b4822f1c444c889fa801f003c0e582a9022d092e1e185e681fb092412580148007000c07e4037800600da012c0030049039600180e48113000c04442578006095a140c0030501051e001814680db000c036432180060eba181c00306f9059e001816685fb000c38e40f5800603d2175c00305f90ba600183028513000c1b141578006055a03bc00300ed08362078b6c81af10041fb409b80060e8c38e402f80060bac3bd82890c8600bc1b1836d06de026c05b40d58e9e1dec00380b50f1d026e23b84130642026a043c2150b61003606b83fa801710ec277830b0a96021c2e885d30419000e0058003001a0ba43bd80d50ed10a262f48028820b0414144421184220a22038c4bf00e1097e12f8288825304a4144408b81160a2200bc4bf002d0396072828881130224144411382260a220a3c14705110f7e44b828887b32aac14443d7985e0a221e4c71f05110f1621a828882f712fc0bd43c1897e120a1aac355051104c60988288846708cc14443bd96e60a2216fc2df051101060208288876f26c4144435786ae0a221d7c57b05110d461a8828887570f5c144413f827e0a220fec4bf03f9017e02f828880eb01d414443a994260a221cdcb4305110e5e2ca828887030e0414443958a060a221c9cc3305110e4625f83a8870f1434144438390ae0a221bcc4bf0b750dd653c828886e728641444195832a0a220c8c1910511066e0cd828886630cc4144434d8b320a221a2c59b05110d0e2528288832f065c144433b897e14aa19cc50505110cde2878288866b1424144432f8a260a22193c51505110c962888288863f135c144431b89aa0a2218cc4d305110c4e2678288861b165c144430989460a22180c49d05110bde25f833685cf12fc2944127897e0cd2043c30b087615a404383d081ab03543ea82e704a2049a177c0db01310bae00382ea81ab000c005800d0e9e02a400680d504ea0b9a175c8e70e9d0ba6006800b00062262173c7a900060e8c18442e5800e02da162c4f90bfd0b0639d86aa857f0b143e642bb8c1a0aaa15ac43b142904ae4e3812b0b6101fe0c7807e85130a2441142b18aa62362155c29f0ac9040e12785e30205)))) (q (q (ReplayFast.packedGroup 6 0x17a440285eb072a022c3fd84f50fc1095e4cb898b061e2c04176407b89ce16141cf83a5073a116c22f8257093229b4178807a86d725a4014807886d3001c06343678fde13f43ff4361902a13f4412435f800e1fea1a9c99b00ad0cf63fb800712510ac62a982b1138218d2191c5530b610c0e2f58372825717a44fb8a16821b117408640bd817a04aa041c083032e01d2149c43b0c590a26149878483e30c0419c831283b3055c13041d789260c2c187822e839b07640eb8a2880cb033c526402b892600ac29c84c103e229b42c880650ea211640e6413382660a22173c21b14ad0b06181824e823310bc08c8412846f13cc16085fe80d308dc1df40618776101c034899d00c10b064f78a88803b0f6400e826084bb0614597819683eb0c9c1b8418d880e07d202bc25d01b6015c0c6885e84cf152c21d82d10a01097621887e284b7147c0bc8b0a82732eec41440e986522d5c57f406180ee012409c806101d20ca41b441f584ba080c03b804903e909160148a9e84570d941388a9e8123153c50e89ff0121073e0e68466836f17b457584ed0a9e08643b6877506a61c44379847d14a9047e5ff82b4819f02844b980cf141e226a08bc23b07bd02fe0db8973019e10240e7833d14f6064c0cb822b017e01dc08b811f024e2c72115c04703eb04e407441cf92e610240db80cf16ca0f6c09c825b017d06de040897280cf02a403340df89b6124c2a5860d058212aa057c4090865010e050807f0bd617f406f88fd039e240c02180af13d202b43918245031e0a3429381b7038a089c173889510b22c9c2ff8aad0ede0d9c4cb832305760dac48040af839e240c02189e9015d010e02180470e46091429340af815e063c0fa40af839e240c06f85fd036606dc17380af0e4609145938527038a089c55683670a6e0d841ee8bd2839f037c0e788fc83eb02bc39141cf916200e44bf416b848a0a34115852681bf27a406f823b015a1c8c0c783fe81bf08ec45880db008e149c1af8902819b063c0b481b680ff136427184e909ba23f447c807f014202b4391407f848a063c0b58b2700fe07d40b38229019a099c16980df039d0de62f58378870710ec668437d93c61c3c47f437989c616141d083738bfe173c4d74117809a101c07440d1865613a42f5811701a10d5e1e480c900fa0eac1ab83d90666011c1038030816f001c1e780b712f10dc61a1819106310dbe137880e86cb036c1afc0b1016d09fe13f880e84db09b444742a7854e223a0f9c1f313e90d7613d8a6a86b7065c62f434b86b621ba120c24106950d6e2fe835b156a053a1adcbeb014202b4520874a801b1794120800c86b3001c55b43558aae18d21a7c17901bd0c861908ab6864b27f44c584ed0a962a32190ca9f100a001c46343178476065c08d832085f30cdc0cb8396859f262c4fe8c3085530fcc16642558b0a26443ce83ad04aa131a064c3ab01920d52144c13700ed087611d827107be033c10e4271847619520d5c29f1309060641f89a3167105fe0b88197066e08a40da409993460262072c0e5005104561b283710aed017e02f881a81cb09ec05b40d7866210aa02fc27b022900de1808179066a278434088ae805f0e4c1f58332804b08ec2f340238786035a009c0e5006d00160118179051217f44bc80051066008c0b7802502fe0a242fe8979000a004c0ad802f0c2e177c2ed8079124e22c42d28bcd09fa1fa401d8181067208cc25a832906660c141a086f70d7206ac60d818500be180a0c0c2890bfa25e4002802302de249c3f481810ed209c41bc8872804b0a2400980230c3618642ed851b055212d4508802485530a2400985db05510a2601182cf02de0a22167c18100450a2630c861b12f2018c14482cf11860be405080ec85f305e401142cf92f2008c017802904f205e4172883e806b00d44c342c7806a107a162c035059d08be01a822e858700d417c4257806a3162126c0351691084601a89d083f300d45cd41f7806a0d7a0e6c0350dcd06c601a86a0814b00d437e40838792065c550833280fb065c1db40138c32186c254856b12f215c450885c1002600bc2ba80390ed1008e4bc80230052186c30c85db00fa230c57a851d14f901f603e802312f200a44198927049901f631c8b4e804701f42ed80830ae212ec011802f0c2e177c12780a5107e22dc13d826f0fea21f405081f705d5029603e85db010615c425d8023005e25e430e860505ca20cc4478a27042223041d082b7058e21cc37f89b7012a0a2203ec5df04f201f2041c61b0c32177c2ed8a11002617041758082805f186c30c85df0bb60c5c0178083897618ec127402f804200bc0b78082805f186430d802112f22844009802f0ed1020e052828880c72bd450880130b8200ba030c3b3069d017605180b30152015c157805d14821da202ec0a900ae02a400380b301461dec1578a4080af1f8c0038854808310ec0e685fe806b00d445982c3123a10840d888ef00ae0df448c86730852112c48280070fe20d7402e806306b20d6c03082c3123a11343e4838d0082020c38882790eda20ec58c819713c101061ae805d00c60d641ad80610586247422687c9071e0e2c067804109c62c643b6889114fd015e01a81b111de0b0c48e84211242112c48283af0e4e1c444dd805703f22494459841704f609bc13c87f110f2) (q (ReplayFast.packedGroup 6 0x13640c285ff0eda1dbc38889911316018440a8093076a034424c810f039d030616a86230546068c05081e7015a09c407a4003800620a42fe865f0289000e097810b104203041808339070205440b6881b00062724098828b004905b600f810b1042030440782a1070200bc06f88250aa604bc4038215000e10ec3ef8635020a1e1c40a83610de62bea0a8c10b104203041c0802f01be18ac20e402f81be0f1c1c983e7005e08ca060c5fd01820f1c0a2c1d3105503060978807018205443ef40c18216208400f80df104a02c4060880f10362054093843b073e0512085c0df104a007c2a9812f100e08542788161021631dc39f87390d861e14019882b101e02440d582a104d609dc2bf880d03b6202c3ef869d048e06f415f410b825e201c06f882509e2007c2a982150bfa05b43ef8105102a203c01482a11056042c1e3875d15f505b6097880702a309dc407412f901e17f4014882b05de1f7c058812f1042203c0a885fd005220ac17787df103605b454b881482db037c412800b0cbe20a20a8c80f0bfa00a41e3882a829f0c144cc412f8a3a037c41285fd101e00a441582ef0fbe04bc1548a971396197c40a8333103620a41cf843b003e051615082190aa618d4562878709ca1bcc11081f0828313bc41c40df8b4a01e433280df0bfa00a440285fd00520d6206fc6650bfa169412280788173200c003893480bb1fbc00388f2803f007c02e829d011a31bc0a2829d000e0802046c87310fa001c3f2401f81b6007c32f808d02a5007e054882900ba02b41d180a901b6054c04686650012202c2fe80a1015a02a406d829d029e0b440a0816d01be02e406082170022183400f881a82831e3c17f82fd041a181464f40df81522084054829d1036054408285fd02da02e4008860d01b60b4435587850e161ce40a7843b00162f2c1be860309b210b42a581dd01521e7c06d82d10bfa05b405c801101be0c44249814f0c1a1aac0058bcb06fa180c26c877f13220504117826682a3053c0058994811b17f4122405d80ba054c02e85fd011a004415181ff0ada02e40a8823d044e188c17e80a10fbd023602e829d011a051614487f4811b0a74054881b014202a40eb874f014201740a982270cbe1994004897b015208a4135861104a207fc0a2808d094220820a2c2b9029e0ad4135860d046a1dfc36a828513221e14054800b028a20520ebc05d016602b43ef40b9847a0a8c127405d83ae001c05c805d0166203a0ebc29d01720174059881a81730a74051881b000e329202ec0db053a02e406581ff00ba239a046c0cb10422eec14e808d018214740f088ae828b1ce42548a97152a041433288350f46136424985f900121eec2ec84ad0956051418881d6853b314414e82278bfa089a14ec0b1016a0a7440382770fbd0a7617787de845b233c116428b8c02194c189428980ba1f7a0a7c3c7029d096e1af88bc84b3001c407414f8bfa089c49385fd01ee31440a7422d87aa1f92114c29d101d089e014834a829f053c45b41d38052203a0bfc1d304b5015e0bf8056801f003c02b42238446015a0ffca4100ad03c60e980f08247074c091413d827a015a04bc1d3012d079e37d80568397074c11641a3947e015a0c5c1d31615060e0e98bcc82fb074c556405980b2015a0bdc1cb00ad05ce0e9818282e3079c02b416d82da015a0a8c17d00ad047e1138056822708a402b40fd82e2015a065c2af00ad02ae16a83d88013209446080a90ffe001c004402b8476167a00ac5fd06d60bbc3ff80ab0bfa0dac17787ff152e23f4144862b079e0f1c015832f07ae044c55f840f078a24fc1dd80cb060202840bc801503c2040a065c289118217f41b582ef0ffe255418585fd01960a645e482a10315032e21d83d10e161e1431a811f15fa07fc008402b8bfa0dac1e388c105de1ffc54b88fd051200ac065812f12aa1e3451d817315fa0a2a015c5fd06d60f1c49f83bb051210ec1e988e1051217f41b583c7127e068c47e802b12aa147419583bb08760f3c46082ef0ffe0694383870b0e221e141f480bb02a21814306801105c605ec07e80a102f2096417e41518c560544318402b86560eec21d830b09be0f44383870d0e161c444c8869f131a1e141da8651067e27540e8837b00550a2646085fd0052121a0e4c1c900ad078e0f18056849721cc067883283b317a40ec42418bd21614271843483b317fc3b7898b172d055e3078be481ef017440740f581ea03da03ac1571002197c03a40718476093c037c06f00e1055e3c087e88253227402b40e3842a3282045c54f11b101f61f68075900a01ce0d087e8807f065c193808480371fa42f5801b0ffe17a4402808b0252038a00dc08b003608ec2f687f70bd2201403e85eb0b961fa40ab88030c2e01cc12580250fea03b43f7823b032e0f7c2d4807507ea015c3fd831f0432153c377857f007d055e1208a490bd2201416a87e70fd20a740ab801b0fde17b43fb85eb0b92171c13c87e1032e2a840ec83350ff61aac1858288848308ec2f583d901d907663b28084811717ac1a186a480e7185c120401b8bda1fdc2f585e9100a03b4198823b032e07d419381d900e62a84042801b0ef501f62f687f70bd617f403e87ff09da0dfc27c8af70ff501f62f687f70bd220142f5830d01160cc43f784f309fe1fec03e87e08117) (ReplayFast.packedGroup 6 0x9b43c28789041e086c306870b0e5e31145528581024a0b0a00bc00d116201e445e8aa300163372006c1271162054c00f892700f2005c053887301fe22f42a789d5019a1cd439c87110f0a1d7c2978175117200341f088c50c0e04ec587829914be0b0207fc017079e037c28e817901fe040a053c0171162007c06f80a7019a22f40a180ff853203fc5b0820081ff007c03c83e1118a154c07f813a819b01e42a789d50e6a1ce44c8875f11da05d45c340a780f2161400f82cd117a153c4ea80a70e6a0e7c4c883e111da231445c86070259005e06f80cd0c06005c19d40cd9066061445881af07d622e4195801f01be033403c858509ca06ac3ad85b10aa60f8446241af830a007c03c88b1124e0f3c45687af06ee01ec20d88bd035e231200bc833030a007c06f80cd00f2161445884e5124e005c1f08a69117206be0368391169d005e41988b109ca049c462855308f2181c0d789bf053203c415b84530782315400b41858186054a07fc01f124e1e14385877f132201e45518585139e17c4419851d02f203fc458821f09ca06140f284c281ff249c013400194b60002001c0ff000504de09b8002841b0ff4001405980b2000a079c0f3000503be07780028407190c20c42018c8610720ffc64305c107f6321841483f7190c2d041f18cba0c820f3c2d70641078616c832083bb0b6c19041d785ba0c820e9c30d0641073e32b8320838b196c19041c185aa0c820dbc653064106ce3118320835717cc12a409189b60242043c4fb010d06a621e825681070d5c041408b89e2022a071c4f101c5068e303864a833f17a4574400f8492003a0c6c519069d060e116834881870ab40614139863a04e200ac0df0029060602f88b6818721cc0618275118505de2728afa82db200406f87fe81330fb4190405f8132017c499416b854a000a04cc18101ca0264190415187f60c8205ac403064102a600180b50152096a05ac0b5125905260b08497038208e40ae81490352076a0a7c43b0c1a0a7c25488ff02720fc2065c0cb0005051e1a68203063505163fd84f10ffd04fe180802482732b4c06f88ff09ee255a099c14f097104c62088002825f02e4462411f832e14d2087c4950a9212b2085c833000e20fa07dc133000503d602e88b081a30cf445c40cf87ee000a033c8b100ce2312066c21303062302033c0671181030646180bf84fe20ca01cc87310fa00e444340bb8052230a05bc65f064102ce05980028147028c00140ab8156067a057c3c7064102ae41980071469027e21d863481370194076407b842a181c2a98293137e139c2c285f10efe1e1c4c886f300f616d2033c2150aa6019a049c43b073e0ac203fc1fd04c101b6159800280d702d4001406789fa2bea032c0a9000501862f5855709ba1a2c0d540038006203a015c2a106a9000e015881b00060d74413404787860c52015c003104e00ac0308047101a08f4407803904f209bc41588070156202a023c06b01a2202c0328061008e20a40158003104e0f3c407822904f20ad44038785032e033c4d9803715d62082032c003104e0194033806b84b21f7a033c04710521834030802b079e000c413880f045209e44038197017e00dc2f68a711041018640780070fbe00ac4128067100e000c413809f1056087403040678006019c41340478006209c023806586de202a023c003104e0194023406784f2203a032c065048600ac055880f013e20aa032c62b00560f3c001882700ca2d8409c800705ca1f7c415827904de201c4058197019e08ec07d83e3015a051c3a7813f02d20a340ac834502f9019640780070fbe0194465880680cb000c491402b901e001c3ef802b0532232c0018827008f28dc407402d88aa2f02015c80f0006209c137880f079e0b94415802d00560fb4414402d901e001c3ef8003104e09e4403802d02d202840bb402d901e000c4138279100e001c3ef880b04760f3c172882b0a4e011c0158829015a019c03280b70bd6028404d80cd02d6063c37f8a0f09b2209415b80bb0bfe06dc3b688210e2227844858afe8057000c413880f000e1f7c0168003104e01ac21d802b101e001c3ef85eb079e0b9431a882b0f0a09e413789b3100e202c58c85ff04e2209426e807f050205e4410406b8006209c407806101260bdc40e880f000e1f7c11d806d054201ac1b280c1105501b640780070fbe000c41380af080e03d426e84eb104201b440340f5901e0f3c172882b0006209c01585eb0bfe1db43b78711132e2b54317880d038a0b8c0c280bb06062f3c2bf8696815f203c1e782e50006209c01585eb1022205448584e90bfe1db43b78711132e0ed457f86350c5e07ec087843d0c12073a049c80f000e1f7c1e78093024e034440580af05ca20aa068c00306de209a049c80f000e1f7c001882700c208ec1158081031a29ea015c80f000e1f7c0018827005600b6150806b05f628da015c02b101e0f3c172882b0006209c00387df0bd600b4001882704f209bc403880b01fa08ec29380c1023e011c406871b037500b62a0880f000e1f7c00188270aa6155c412882104f200b2015c80f079e0b94415843b0056154c1fd882480c309bc405402d805a201a015c437087a10ec40783cf05ca20ac0018827000e1f7c2f5881104f209bc403880b019e03f4015827100ee088c02381bb0366))) (q (q (ReplayFast.packedGroup 6 0x3406e8060801b003452380b1001b02ac024812101520604001800d00c2026c01f821302c200ac09787d711d225ac06f800909e2153c1bb8901020a0534048873f0e7a1ce42bf85810b0e1b94397875f00ce022c52c81a700220e7417982bd04220adc0168152801b060400180a9040a037c006801f0012060c135816100f90126055809700c2026c0548181000607141098161005604bc4b5822b01be028400481cb0a9e0ddc4808105012205342bf873f0e721b0c3af808b0732019c0d381df03b6014c0de804903ba08240cc86de809301dc024808e80cf08ec06c807f00dd00ae054809700c2026c0e2816104260604001843b0aae0a84015878b0f0a1e1c36187390de6076c27084b1013205b43cd812d028a038c040815d021e07bc03340998152000c21d802b0f0e1bcc2ab87850e72138404c81610542084c3c586c303b606f4258806f002202d43e9814f010200241c387a6810305841508557042610ec015878b0d86076c0df81c30f0a1ce43bf814909c21e1c379878909e2020205ac0a902c2000c30681890542155c109843b00561e2c36181db037e070c3c287390efe052425884e10f0e1bcc3c480df020a002409c87b50103058c52c80e30b261d4c3a887590cfe07e40d880eb08b208c2037c23b0366070403782970102046204cc57f03a6038c00440978302000c054806101360d240c1803f01be02ac0b0800904d601f61bb888b10ee10ec0158cc50209018602780c080b702a42768008807f007c063400f819604f2001c06b01320604001800700ca01f2001c0990302001c0e480a9000601940d5805b004a017400780b5080a035c11d83cb02de06a43b28077007e08ec00381ab012e01843f3400f8132019405481810006001c0d5805b05420cf406b800f047617b453886050c1a1f9c0e0816b02e5035e2fe812480b7001c02cc0af10010096150855709e60c2c01285c9157a2aea012c4f30616016c2ff40038006003e0a880088007019404c8181000e02a40e4802502d2169407e823b035205bc1118077019603ec02c817103c602cc05181150a6e1dec0ce800f041a03e400140258302001c0578151001201940d5833d1002152c575876f132e079c56a805d0fce04240e08243036603bc06b8223004905a60c081690213001c084409980d602640328141030206140bd81c9015223140a88009012a22c40d680b5080a0f2c11d89f9012e06a40b7888f00ee018401f41ad918a050405488b915d61dbc4cb82bb0246090c0e081b304da05ce0d681728353075c58f41938352265c4fe898b0aae2ccc167826503a218b4188815f0c1600d20b7c19302dd079e4c589fd1401079607b818083c3075c03b41c98156026c0a08065015e0c1a0e2c14100ca007c18340b980d602e20d7c12d00e106ae03e880281ab02cc06a41a1803602320bdc0f700e105a6003801f1001050602788c280b71dbc4fe899700b5035e06580d6801f06cc00740d781ae05a403b4139815204e40a08008801f092400740d7847a035a0bac4e30b0a2c643b8832282e70704131416f83ba098204bc16b03660704037828f012e09820b4c1b303c203ba06bc1b303ce035a077c2a301de0a420a9c0811285035e0e4828e8027100400980d70045050e0b48252827701ac07241378342017e003805e825b037c2d2816d000e230a093c065024b030c3f487e504de200208ec60713b9040e14185fe81ff110c4624047866e065c0da403b89ba129a011c0470076008a06ec00700d6017a066c9bb150e2d52053c8c107de231204ac8bd009e230c279830b012a1dbc2ff85c90b960a1c39e868f0ddd0256185804f064a230a001c059000501ee027827d118501e62f482cb09ea153c10a82c903b20932007c2a302f6003c079829480e301ac0c0406f836607040f84067838e1aec59a404f801a319a01dc11d03f9009609b804b07660164047400d80f2007c0068025053200ec19c8301009e2d844628553013e1e14385806702f204ca033c04f00f200945b088c50532007c2a9809f0f0e1bcc136860d001a037c419806707362f2c45c404f8076003401783808077009414c800d16c209b4462860d007622c41cd844f11722f2c1c9403b80f222f40128299009d00960068153003e249c03c80df030a08ec5a7806f117a0084360834301ba052c16f883302360e6c27888b100760db4185873d0dea1a3c1a086ef06520ee418f8025040e071433e81fe804300840b98769012a045a037c185169e05bc00b400d80f600342d98832802f02cc653400d834a01ec0a98927001a01c4061400d80de2cac462807b02a6005c006807901862d3c5a9815b070622f203dc06f002e003400f8079053201ec2058c7510662cac4628553013e1e1439c84e116a622f203dc8b907760a6400b801f00f201b446285531742027a037c01700de0a6403d81f3117101ee037801700f2003400f88ad0f5e102c63a883300f627d2037c079003e249c0c28b4f014e20cc0378391006622f2037c23b00dd029e0c2823b002e003403c814304d20f3200bc00d0726005c63a8832802f2a8c0068393003e01e401989f1117900360068aa3001a007c00b807901be2cac46280670aa60a6a00bc017001a01e445884e502a6007c1e787af106614740bc8aa31656040c1cf88c50532154c21d809f158a) (ReplayFast.packedGroup 6 0x1140268036804b01ac0128932802f004400b402586d2230a011c20b024a00cc035802d006a02840098191004602b41754021804200940314015802a0022000c13f0001011e0998000808b0d5c000402f805e0002021c17f000100f60418000800b0014000403b831a000201bc0c9000100d601b800080670cd4000402d86020002015c375000100a619c8000804f2d4c00040258ac20002011c4b9000100862b88000803b1284000401986a6000200ac5190001004e0bc80008017147c00040039162223c15588c0800301ac0c08003000201ac07280f68003004c035800b0002000c0c080e50129004e009806500d6000c00586070c56000400a85a50bd202a4072819f11621dbc53889fd01e2006406b835b022e065c169802116f10066001800b0c0e00542f480a9000229c40e681748027026c00a400b800604ec005802918cd002e00581a5002a03b4001813b18ce000c09d80a9002a00040058033004e21cc00988b9047623140b085e90a9e23c43b6876f0eea1c444fe86f300a2038c248857f16c2093c471814b01d20c7a009c23b14f6066c471400b8016000c09d88b1002621cc00c823b000604ec419801500021694054819f0eda1dbc4fe801d06b6065c5bd8021864e0c641d48309040e07ea00ec9910476000c09d8833118a00042d2801500b617a4054854f0b0a287412e8bd5019a0a9a00cc003027621cc11d8833118a000400a85a500b617a443380b1015a0a9c05081810ed200940c785ff019a1db2009c0150bfa0944093400b801600640548001000600cc09d88c5115a1ebc45888b900420604011861b0025002e001813b118a00ac001813b106621cc438807318ce0004054854f0b4a005402d80030bd217fc3ba86f305ce1db44dd89910e221dbc09d87af115a0764005801d1172116c05e88de803b08ec001813b116222b400080150bd2169405483e3003a0adc0ab80a50dd20cb455c8327022e065c06983a913f2081c0c5402b8006005409d88c5106621c413a80728053000400180150152153c2f4810103ce1dba013c273002900964198327032e0f3c0008003002a169402d85e90496097c203804d007a06e42ff832901121b843b64019815200540008003006605842d2805b0bd2153c22d8aeb06c61db43b78775087e1c444dd89fd0de6162451c801900a1008600082150152058400180150b4a016c2f4854f03b223c43b687790ede1dd44dd86c313fa002c379807902ba2fdc25981f7010e022c18886bd0b12071c02a401985ce174c1f2810d074d0056001800d80520502000c00900e2037c00180bb0002008400680270bd202a42ab83cf000e01ec458810b09e600ac061815b0476065c08d8167008d003601380a90aae0064038400180e2003401083cf0006001c03d810b0a4a0054016823b07b2065c18b811b00020d1c012402d8042037c06d8124802b005401083cf000e01ec085800d007600d4016403b800e08340988af505f2030a01ac01500420f3c003807b0216003429280fb044a065435781b4805b0054013862b0006008406f80bb079e001c03d810b001a0ec42f4815508a600b411d83d9032e0adc0008aef1466048a016c3cf0006037c05d80db04ea0232006c021000602a400387af115a037c05d80270bd2181c2ab849309ba04ac01d85ff023a0a640ea815f02ca1db43b78437087a003401a806917aa21ca015c30b140a17fa00cc0a909ba000c2f483cf01ca22c400c85fe804f0054001813b014d00960a381fe802b01c400180250c0e02a42ab80150bd229dc26e84f300060f3c07285fd017e22c400b8065014608fc0fa811f02490096001813b118a01b400a802101b6005c36080ec8043000c0328072802b000c0148186801b162c34d400b887215640164003800600940368bb700ca1fa40058015001a02a4013827510e62d3c3608020804f13b42a785fd09262c643b789fd095a056c5a78124804b0194001801b80d6060400380748017000c006814100ca01b436080108007005400680030152002c01380090056019405c855704de00940358181011a001c21d823b00362a4c0b784dd062e0d6c02581e0804b01ac0c0802500b900ae00680270012002c00a80030152019403588c50fd2155c0c0843b008618d43c2870b0e7226cc13a8873047605bc01584dd03da0c5c0cb88b10096046c03b402b8fd2060413a8873047610ec0158aed04ca123445c815b116206a414040438fd203c413a887303821bfc00b40278152002c00a800300ca009c05c84ed0a9e01ac150818104f610ec081826f0341009e0058003002a0034462806b115a1ebc05484ed0302025421d88b103261dbc5758b19008a22e2005c00b001201940d7400b80d605040548003001a0604003806510062004005802700b900560218015001a0194094806b0119010e02180dd008609bc01f4043802a00340218129018501160fa80168087005400687e91776219a016c30f059d00560bd80dd05ea05ec0068003015200b4035803f001200540c080fd0226012402181250fde08ec140852503ae050c0dd8263008a320a021c0e701c2010c02b404984de03f421d8113046e17ac0238106805b000c054854b007e17f42768065024a006c035802b830210ec549400d801a036c076814101ba0036006806500e9004605180d4801b)) (q (ReplayFast.packedGroup 4 0xa006c0130196093a004c001009e230c14c84e30bd601044fa40078fd2013c46188c101da030c00a80130476093c01d8019000d001600280ed0019001603980dd0002004c006801d0012138c01585fd00e617c4456806b030217fc3b6876f1376262c011812f000a01b41018b4f019e00e4320801f0042223c0798717056e0b1c59f40238002003427185f10bfe1dbc4cb876d13761ebc2c28607004605d401481a3057610fc012821b08c609d4162402b80d604dc0f2401d801a03b401d85a5002a004c0398007018608ec5a78019802e05ac00e818f028605f40ac4007800e0062014c0010aa6181c2f581750742090408e820f0436044421181b10189009600081e903d60de2011c00109c617c4303855314ed007e65f8000800f028c00e80b305d1000601185fd0002003405b4001804600a42fe802d004a08ec301800d000e02b455f8351062606dc0e7800105fa0274131400780d600940c08023009e001c019802b015600a4301802f01be002400f812f01ea04d41b380928067008c0128105004e0b7c00b4025804617f4012800d015d0096032802301be01ac004804f030204bc04688cf0046007c1508553087618d43c2870b005200b400980468047008c012402b806600aa011c065004603b4015c23b032e00f40158b7a8067) (ReplayFast.packedGroup 3 0x1940028003000e0004035805f00b100060358009000204ba004c01b0005000600080030012001c035805f02da08640c082a10aa6027c3c386f3001605dc07a400b80d60604003800300be05b400482a10aa6027c3c2870b10022b441dd802701a10026003803f01ba000a003c00100d6001c2fe812501da001411d816f00262d3c001801b01fe09ec2f5801102d6283c23f818f0fce00c4042800b002a0aac07a400781da17f4007812480070004003804f118603b43f480c3047600146288181001a004c127800902de16942f589e7002e05ac462818f0086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h14 h28 h44 h58 h64 h74 h90 h96 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),Z2251,(R u128 Z3095 128)⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 (R Z1418 u26 26) 28),(R (R Z2456 u44 44) u64 64),Z3322⟩,⟨⟨Z705,Z4112,Z705,Z705⟩,(R u101 (R u65 Z1703 65) 101),Z2672,Z3668⟩,⟨(R u90 Z910 90),(R u101 Z1932 101),Z2807,Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3974 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1207,Z2271,(R u121 Z3143 121)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4059,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1515,(R u121 Z2523 121),Z3390⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1758,Z2690,Z3754⟩,⟨Z966,Z2029,Z2856,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z180,Z3991,Z180,Z180⟩,(R u121 (R u90 Z1271 90) 121),Z2359,(R Z3209 u122 122)⟩,⟨⟨Z509,(R Z4075 u96 96),Z509,Z509⟩,Z1560,Z2615,Z3531⟩,⟨⟨Z811,Z4144,Z811,Z811⟩,(R Z1842 u44 44),Z2753,Z3784⟩,⟨Z1028,(R u57 Z2076 57),(R u128 Z2896 128),Z3923⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1389 u92 92) u123 123),Z2394,(R u128 Z3292 128)⟩,⟨⟨(R u74 Z574 74),Z4095,(R u74 Z574 74),(R u74 Z574 74)⟩,(R Z1603 u96 96),Z2651,Z3616⟩,⟨⟨Z877,Z4160,Z877,Z877⟩,(R u101 Z1889 101),Z2784,Z3829⟩,⟨Z1117,(R Z2164 u122 122),(R u121 Z2942 121),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3961 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,Z2256,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),Z4047,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1472,(R (R Z2461 u44 44) u64 64),Z3328⟩,⟨⟨(R u7 Z714 7),Z4116,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1724,Z2677,Z3708⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),Z2815,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3978 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1221,(R u101 Z2304 101),Z3155⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4063,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1534,Z2541,Z3433⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,Z1765,Z2694,Z3759⟩,⟨Z977,Z2034,Z2865,Z3906⟩⟩,⟨⟨⟨Z185,Z3995,Z185,Z185⟩,(R u121 Z1279 121),Z2371,(R Z3232 u64 64)⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,Z1568,Z2620,Z3575⟩,⟨⟨Z833,Z4148,Z833,Z833⟩,Z1854,Z2760,Z3791⟩,⟨Z1051,(R u121 Z2102 121),(R u57 Z2920 57),Z3927⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4013,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1393 u123 123),Z2408,(R u128 Z3298 128)⟩,⟨⟨(R Z597 u92 92),Z4099,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1611 28),Z2655,Z3645⟩,⟨⟨(R u90 Z892 90),Z4164,(R u90 Z892 90),(R u90 Z892 90)⟩,(R u101 Z1895 101),Z2792,Z3837⟩,⟨(R u7 Z1135 7),(R Z2194 u44 44),(R u57 Z3000 57),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3966 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,Z2261,(R u57 Z3117 57)⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,Z1496,Z2488,Z3339⟩,⟨⟨(R u7 Z725 7),Z4120,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1732,Z2681,Z3716⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z2830,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1234 u96 96),(R u101 Z2320 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z4067 u96 96),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u90 Z1544 90),(R Z2566 u58 58),Z3469⟩,⟨⟨(R Z780 u14 14),Z4136,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1799,(R u37 Z2716 37),Z3763⟩,⟨Z1006,Z2054,(R Z2881 u64 64),(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z189,Z4000,Z189,Z189⟩,Z1341,Z2380,(R Z3236 u64 64)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,Z1590,(R Z2642 u123 123),Z3585⟩,⟨⟨(R u65 Z847 65),Z4152,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1867,Z2767,Z3820⟩,⟨(R Z1075 u69 69),(R (R Z2138 u44 44) u58 58),(R u57 Z2924 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4034,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1402 28),Z2427,(R u128 Z3307 128)⟩,⟨⟨Z631,Z4104,Z631,Z631⟩,(R u28 Z1623 28),Z2660,Z3654⟩,⟨(R u90 Z901 90),(R u101 Z1901 101),Z2796,Z3860⟩,⟨(R u7 Z1148 7),Z2203,(R u57 Z3010 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3970 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1197,Z2266,(R u121 Z3136 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4055,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1500,(R u57 Z2499 57),Z3384⟩,⟨⟨(R u71 Z746 71),Z4124,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1753,Z2686,Z3722⟩,⟨Z954,Z2011,Z2839,Z3886⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R u57 Z1253 57),Z2340,(R u128 Z3188 128)⟩,⟨⟨(R u74 Z488 74),(R Z4071 u96 96),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1554,(R Z2591 u122 122),Z3515⟩,⟨⟨Z802,Z4140,Z802,Z802⟩,Z1818,(R u101 Z2738 101),Z3778⟩,⟨(R Z1021 u92 92),Z2064,(R u128 Z2887 128),Z3918⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,Z1367,Z2386,(R u128 Z3247 128)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,Z1595,Z2647,Z3610⟩,⟨⟨Z859,Z4156,Z859,Z859⟩,(R u37 Z1873 37),Z2772,Z3825⟩,⟨Z1091,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R u57 Z2929 57) u58 58),Z3936⟩⟩,⟨⟨⟨Z334,Z4039,Z334,Z334⟩,(R u28 Z1412 28),Z2437,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R Z651 u69 69),Z4108,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2664,Z3661⟩,⟨(R u90 Z905 90),(R u37 Z1907 37),Z2802,Z3864⟩,⟨(R u71 Z1163 71),(R Z2219 u123 123),(R u57 Z3014 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1172 71),Z2252,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z344 7),Z4044,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1447,(R (R Z2458 u44 44) u64 64),Z3324⟩,⟨⟨(R u7 Z707 7),Z4113,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2674,Z3670⟩,⟨Z913,(R u101 Z1934 101),Z2808,Z3875⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3975 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1209,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4060,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u90 Z1531 90),(R u121 Z2525 121),Z3424⟩,⟨⟨Z764,Z4129,Z764,Z764⟩,Z1760,Z2691,Z3756⟩,⟨Z969,Z2030,Z2858,Z3899⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,(R u121 Z1274 121),Z2361,Z3211⟩,⟨⟨Z512,(R Z4076 u96 96),Z512,Z512⟩,Z1562,Z2616,Z3534⟩,⟨⟨(R u1 Z814 1),Z4145,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1843 u44 44),Z2754,Z3786⟩,⟨Z1032,(R u121 Z2093 121),(R u128 Z2900 128),Z3924⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1390 u92 92) u123 123),Z2401,(R u128 Z3293 128)⟩,⟨⟨(R u74 Z576 74),Z4096,(R u74 Z576 74),(R u74 Z576 74)⟩,(R Z1604 u96 96),Z2652,Z3617⟩,⟨⟨Z880,Z4161,Z880,Z880⟩,(R u101 Z1890 101),Z2788,Z3830⟩,⟨Z1123,Z2170,(R u121 Z2943 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3963 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2257,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z369 71),Z4048,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1475,(R u128 Z2464 128),Z3331⟩,⟨⟨(R u7 Z720 7),Z4117,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,Z2678,Z3710⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z2817,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3979 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1227,(R u101 Z2307 101),Z3158⟩,⟨⟨(R u74 Z479 74),Z4064,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1535,(R Z2562 u58 58),Z3439⟩,⟨⟨Z776,Z4133,Z776,Z776⟩,Z1773,Z2696,Z3760⟩,⟨Z993,Z2048,Z2869,Z3907⟩⟩,⟨⟨⟨Z186,Z3996,Z186,Z186⟩,(R u121 Z1280 121),Z2372,(R Z3233 u64 64)⟩,⟨⟨Z523,Z4082,Z523,Z523⟩,Z1569,Z2630,Z3578⟩,⟨⟨(R u65 Z840 65),Z4149,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1859,Z2764,Z3795⟩,⟨Z1054,(R u121 Z2106 121),(R u57 Z2921 57),Z3928⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4014,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1399 28),Z2409,(R u128 Z3301 128)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,(R u28 Z1612 28),Z2656,Z3651⟩,⟨⟨Z894,Z4165,Z894,Z894⟩,(R u101 Z1896 101),Z2793,Z3854⟩,⟨(R u7 Z1137 7),(R Z2195 u44 44),(R u57 Z3001 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3967 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,Z2262,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z405 1),Z4052,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1497,(R u57 Z2490 57),Z3351⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1749,Z2682,Z3718⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),Z2832,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3984 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1235,Z2329,(R Z3183 u58 58)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4068 u96 96),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u90 Z1545 90),(R Z2567 u58 58),Z3477⟩,⟨⟨Z788,Z4137,Z788,Z788⟩,Z1813,Z2722,Z3764⟩,⟨(R Z1017 u92 92),Z2055,(R Z2883 u64 64),Z3914⟩⟩,⟨⟨⟨Z247,Z4001,Z247,Z247⟩,(R u28 Z1343 28),Z2382,(R u128 Z3239 128)⟩,⟨⟨Z535,Z4087,Z535,Z535⟩,Z1591,(R Z2644 u123 123),Z3587⟩,⟨⟨(R u65 Z849 65),Z4153,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1868,Z2768,Z3821⟩,⟨Z1076,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z2926 57),Z3933⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4035 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1403 28),Z2430,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z635,Z4105,Z635,Z635⟩,(R Z1630 u64 64),Z2661,Z3656⟩,⟨Z902,(R u101 (R Z1904 u69 69) 101),Z2797,Z3861⟩,⟨(R u7 Z1149 7),Z2205,(R u57 Z3011 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3971 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1198,Z2267,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z424 65),Z4056,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1502,(R u57 Z2503 57),Z3385⟩,⟨⟨(R u71 Z748 71),Z4125,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1754,Z2687,Z3739⟩,⟨Z958,Z2023,Z2843,Z3895⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,(R u121 (R u90 Z1265 90) 121),Z2341,Z3193⟩,⟨⟨Z493,(R Z4072 u96 96),Z493,Z493⟩,Z1555,(R Z2592 u122 122),Z3519⟩,⟨⟨(R Z807 u96 96),Z4141,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1819,(R u101 Z2740 101),Z3780⟩,⟨(R Z1022 u92 92),(R u57 Z2067 57),Z2889,Z3919⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4006,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1378,Z2388,Z3252⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,Z1597,Z2648,Z3613⟩,⟨⟨Z864,Z4157,Z864,Z864⟩,(R u37 Z1879 37),Z2773,Z3826⟩,⟨Z1098,Z2145,(R u121 Z2939 121),Z3937⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4040,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 Z1413 28),Z2439,(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R u74 Z685 74),Z4109,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2665,Z3663⟩,⟨Z906,(R u37 Z1908 37),Z2803,Z3866⟩,⟨(R u71 Z1165 71),(R Z2220 u123 123),(R u57 Z3015 57),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),Z2254,Z3105⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1469,(R Z2459 u64 64),Z3325⟩,⟨⟨(R u7 Z710 7),Z4114,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,Z2675,Z3689⟩,⟨Z917,(R u101 Z1937 101),Z2811,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,(R u37 Z2284 37),(R u121 Z3149 121)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4061,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u90 Z1532 90),(R u121 Z2529 121),Z3425⟩,⟨⟨Z765,Z4130,Z765,Z765⟩,Z1761,Z2692,Z3757⟩,⟨Z970,Z2031,Z2859,Z3900⟩⟩,⟨⟨⟨Z183,Z3993,Z183,Z183⟩,(R u121 Z1276 121),Z2367,Z3225⟩,⟨⟨Z514,(R Z4077 u96 96),Z514,Z514⟩,Z1563,Z2618,Z3548⟩,⟨⟨(R u1 Z817 1),Z4146,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1844 u44 44),Z2755,Z3787⟩,⟨(R Z1046 u5 5),(R u121 Z2096 121),Z2908,Z3925⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1391 u92 92) u123 123),Z2404,(R u128 Z3295 128)⟩,⟨⟨Z581,Z4097,Z581,Z581⟩,(R u28 Z1607 28),Z2653,Z3619⟩,⟨⟨Z883,Z4162,Z883,Z883⟩,(R u101 Z1891 101),Z2790,Z3831⟩,⟨Z1125,(R Z2191 u44 44),(R u121 Z2944 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3964 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,Z2258,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z370 71),Z4049,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1494,(R u128 Z2471 128),Z3333⟩,⟨⟨(R u7 Z722 7),Z4118,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1727,Z2679,Z3712⟩,⟨Z938,(R u37 (R u7 Z1973 7) 37),Z2824,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1230 u96 96),(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4065 u96 96),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1536,(R Z2563 u58 58),Z3443⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,Z1787,Z2700,Z3761⟩,⟨Z999,Z2050,Z2878,Z3908⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,(R u90 (R u74 Z1331 74) 90),Z2374,(R Z3234 u64 64)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,Z1571,Z2632,Z3582⟩,⟨⟨(R u65 Z843 65),Z4150,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1865,Z2765,Z3801⟩,⟨(R Z1072 u69 69),Z2112,(R u57 Z2922 57),Z3930⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4015,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u28 Z1400 28),Z2414,(R u128 Z3302 128)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4102,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u28 Z1617 28),Z2658,Z3652⟩,⟨⟨(R u90 Z895 90),Z4166,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u101 Z1898 101),Z2794,Z3858⟩,⟨(R u7 Z1139 7),Z2200,(R u57 Z3002 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3968 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1195,Z2263,(R u57 Z3123 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4053,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1498,(R u57 Z2493 57),Z3372⟩,⟨⟨(R u71 Z742 71),Z4122,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1750,Z2683,Z3719⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),Z2833,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1248 57),Z2330,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4069 u96 96),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1550 u96 96),(R Z2588 u122 122),Z3495⟩,⟨⟨Z797,Z4138,Z797,Z797⟩,Z1814,(R u101 Z2729 101),Z3775⟩,⟨(R Z1018 u92 92),Z2056,(R Z2884 u64 64),Z3915⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4002 u96 96),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u28 Z1346 28),Z2383,(R u128 Z3241 128)⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,Z1592,(R Z2645 u123 123),Z3589⟩,⟨⟨(R u65 Z851 65),Z4154,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1869,Z2770,Z3823⟩,⟨Z1081,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z2927 57),Z3934⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4037,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1404 28),Z2432,(R u128 (R Z3313 u96 96) 128)⟩,⟨⟨Z644,Z4106,Z644,Z644⟩,(R u37 (R u1 Z1666 1) 37),Z2662,Z3658⟩,⟨Z903,Z1905,Z2799,Z3862⟩,⟨(R u71 Z1158 71),Z2211,(R u57 Z3012 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3972 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1200,Z2268,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z428 65),Z4057,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1504,(R u121 Z2516 121),Z3386⟩,⟨⟨(R u71 Z749 71),Z4126,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1755,Z2688,Z3746⟩,⟨Z961,Z2025,Z2850,Z3896⟩⟩,⟨⟨⟨Z164,Z3989,Z164,Z164⟩,(R u121 (R u90 Z1268 90) 121),Z2346,(R u128 Z3199 128)⟩,⟨⟨Z500,(R Z4073 u96 96),Z500,Z500⟩,Z1556,(R Z2593 u122 122),Z3524⟩,⟨⟨(R Z808 u96 96),Z4142,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1831,(R u101 Z2742 101),Z3782⟩,⟨Z1023,(R u57 Z2070 57),(R u128 Z2893 128),Z3920⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4007,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1384,Z2389,(R Z3263 u123 123)⟩,⟨⟨(R u28 Z552 28),Z4092,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1598,Z2649,Z3614⟩,⟨⟨Z868,Z4158,Z868,Z868⟩,(R u37 Z1880 37),Z2780,Z3827⟩,⟨Z1099,(R u74 Z2152 74),(R u121 Z2940 121),Z3938⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1414 28),Z2444,Z3318⟩,⟨⟨(R u74 Z697 74),Z4110,(R u74 Z697 74),(R u74 Z697 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2666,Z3665⟩,⟨(R u90 Z907 90),(R u37 Z1909 37),Z2804,Z3868⟩,⟨(R u71 Z1167 71),(R Z2221 u123 123),Z3052,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3960 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),Z2255,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z367 71),Z4046,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1470,(R (R Z2460 u44 44) u64 64),Z3327⟩,⟨⟨(R u7 Z713 7),Z4115,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1723,Z2676,Z3707⟩,⟨Z924,Z1958,Z2813,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3977 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1220,Z2299,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z477 74),Z4062,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u90 Z1533 90),Z2537,Z3427⟩,⟨⟨Z768,Z4131,Z768,Z768⟩,Z1763,Z2693,Z3758⟩,⟨Z973,Z2033,Z2862,Z3902⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,(R u121 Z1277 121),Z2370,Z3229⟩,⟨⟨Z519,(R Z4078 u96 96),Z519,Z519⟩,Z1566,Z2619,Z3572⟩,⟨⟨(R u1 Z823 1),Z4147,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1853,Z2758,Z3789⟩,⟨(R Z1049 u5 5),(R u121 Z2100 121),(R u57 Z2919 57),Z3926⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1392 u92 92) u123 123),Z2406,(R u128 Z3296 128)⟩,⟨⟨(R u74 Z587 74),Z4098,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1609,Z2654,Z3620⟩,⟨⟨(R Z885 u26 26),Z4163,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u101 Z1892 101),Z2791,Z3833⟩,⟨Z1128,(R Z2193 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3965 u14 14) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,Z2259,(R u57 Z3116 57)⟩,⟨⟨Z386,(R Z4050 u96 96),Z386,Z386⟩,Z1495,Z2483,Z3337⟩,⟨⟨(R u7 Z723 7),Z4119,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,Z2680,Z3713⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z2829,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1232 u96 96),(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u74 Z481 74),(R Z4066 u96 96),(R u74 Z481 74),(R u74 Z481 74)⟩,(R u90 Z1543 90),(R Z2565 u58 58),Z3446⟩,⟨⟨Z778,Z4135,Z778,Z778⟩,Z1788,(R u37 Z2703 37),Z3762⟩,⟨Z1000,Z2053,(R Z2880 u64 64),(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z188,Z3998,Z188,Z188⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2377,(R Z3235 u64 64)⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,Z1574,(R Z2641 u123 123),Z3583⟩,⟨⟨(R u65 Z845 65),Z4151,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1866,Z2766,Z3803⟩,⟨(R Z1073 u69 69),Z2117,(R u57 Z2923 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4016,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u28 Z1401 28),Z2415,(R u128 Z3304 128)⟩,⟨⟨Z628,Z4103,Z628,Z628⟩,(R u28 Z1618 28),Z2659,Z3653⟩,⟨⟨(R u90 Z899 90),Z4167,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u101 Z1899 101),Z2795,Z3859⟩,⟨(R u7 Z1145 7),Z2201,(R u57 Z3003 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3969 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,Z2265,(R u121 Z3132 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4054,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1499,(R u57 Z2497 57),Z3382⟩,⟨⟨(R u71 Z745 71),Z4123,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1751,Z2684,Z3721⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z2837,Z3885⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u57 Z1251 57),Z2335,(R u128 Z3187 128)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4070 u96 96),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1553,(R Z2589 u122 122),Z3501⟩,⟨⟨Z799,Z4139,Z799,Z799⟩,Z1817,(R u101 Z2736 101),Z3776⟩,⟨(R Z1020 u92 92),Z2058,(R Z2885 u64 64),Z3916⟩⟩,⟨⟨⟨Z286,Z4004,Z286,Z286⟩,(R u28 Z1349 28),Z2385,(R u128 Z3246 128)⟩,⟨⟨Z540,Z4089,Z540,Z540⟩,Z1594,(R Z2646 u123 123),Z3596⟩,⟨⟨(R u65 Z853 65),Z4155,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1870,Z2771,Z3824⟩,⟨Z1087,(R (R Z2142 u10 10) u58 58),(R u57 Z2928 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4038,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1411 28),Z2435,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R Z647 u69 69),Z4107,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2663,Z3660⟩,⟨(R u90 Z904 90),(R u37 Z1906 37),Z2800,Z3863⟩,⟨(R u71 Z1161 71),(R Z2217 u123 123),(R u57 Z3013 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3973 u14 14),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1202,Z2269,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z467 74),Z4058,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1509,(R u121 Z2519 121),Z3388⟩,⟨⟨(R u71 Z751 71),Z4127,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1757,Z2689,Z3752⟩,⟨Z964,Z2028,Z2855,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z179,Z3990,Z179,Z179⟩,(R u121 (R u90 Z1270 90) 121),(R Z2353 u14 14),(R u128 Z3200 128)⟩,⟨⟨Z503,(R Z4074 u96 96),Z503,Z503⟩,Z1557,Z2594,Z3525⟩,⟨⟨(R Z810 u96 96),Z4143,(R Z810 u96 96),(R Z810 u96 96)⟩,(R Z1839 u44 44),(R u101 Z2745 101),Z3783⟩,⟨Z1025,(R u57 Z2074 57),(R u128 Z2894 128),Z3922⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4008,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1388 u92 92),Z2392,(R u128 Z3291 128)⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4094,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R Z1600 u96 96),Z2650,Z3615⟩,⟨⟨Z871,Z4159,Z871,Z871⟩,(R u37 (R Z1888 u5 5) 37),Z2783,Z3828⟩,⟨Z1102,(R u74 Z2158 74),(R u121 Z2941 121),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 (R Z1416 u26 26) 28),Z2450,Z3321⟩,⟨⟨Z702,Z4111,Z702,Z702⟩,(R u101 (R u65 Z1698 65) 101),Z2667,Z3666⟩,⟨(R u90 Z908 90),(R u37 Z1910 37),Z2806,Z3873⟩,⟨(R u71 Z1169 71),(R Z2222 u123 123),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3956⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
