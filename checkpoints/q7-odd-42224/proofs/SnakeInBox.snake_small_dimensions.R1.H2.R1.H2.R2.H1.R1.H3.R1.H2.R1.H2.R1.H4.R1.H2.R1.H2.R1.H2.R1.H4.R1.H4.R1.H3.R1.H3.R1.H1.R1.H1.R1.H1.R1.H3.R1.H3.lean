import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 62126769446959) (lf 7047274597) (lf 11274879016)) (node (lf 14027202705) (lf 68723570860061) (lf 13651140118577370775602) (lf 139650862661696)) (node (lf 18143888236565) (lf 55530505183301) (lf 3227943) (lf 18143888236565)) (node (lf 95119098552453) (lf 123709622509721) (lf 3441021) (lf 95119098552453))) (node (node (lf 10000343173) (lf 132504104607917) (lf 132506789404841) (lf 1409124)) (node (lf 86321931657363) (lf 69823350956087) (lf 8389615723) (lf 15033172040)) (node (lf 2214846491) (lf 1925339) (lf 3522871) (lf 2214846491)) (node (lf 57727649128487) (lf 123709890977949) (lf 12214255623) (lf 57727649128487))) (node (node (lf 22541129293829) (lf 11437260579116744491030) (lf 132507057627309) (lf 1015860)) (node (lf 118209782210711) (lf 140200551866551) (lf 140754602934462) (lf 123159664394326)) (node (lf 53330676293661) (lf 1712335) (lf 3293515) (lf 53330676293661)) (node (lf 96218878664867) (lf 1843297) (lf 10200973336) (lf 96218878664867))) (node (node (lf 1433745) (lf 106115288604825) (lf 62129722695729) (lf 12482838586)) (node (lf 7969822190145161576596) (lf 141300197744829) (lf 3416479) (lf 15436054630)) (node (lf 106113677861009) (lf 1761367) (lf 3457381) (lf 106113677861009)) (node (lf 8707655931444491223180) (lf 7181475939) (lf 100066027552796) (lf 8707655931444491223180)))) (node (node (node (lf 1597573) (lf 11216124826914795094032) (lf 7047274569) (lf 11275108392)) (node (lf 1812111379) (lf 68723570810909) (lf 974903) (lf 14362001475)) (node (lf 85837127663781805736230924) (lf 112163408068740) (lf 3457321) (lf 85837127663781805736230924)) (node (lf 30239724216359) (lf 6376087579) (lf 3359103) (lf 30239724216359))) (node (node (lf 11074183301) (lf 132503030800529) (lf 7449976939) (lf 12482723892)) (node (lf 10537345173) (lf 69823216705567) (lf 1711436586065690684) (lf 1015880)) (node (lf 6375596055) (lf 14027432133) (lf 3522875) (lf 6375596055)) (node (lf 10920940892388331913224) (lf 14832738461) (lf 1695751) (lf 10920940892388331913224))) (node (node (lf 92919001325701) (lf 11437512784544503480342) (lf 110621361574202983892762670) (lf 12214362166)) (node (lf 48929945346069) (lf 140200551833759) (lf 141304358904001) (lf 14362312790)) (node (lf 88521357631641) (lf 1712209) (lf 3195219) (lf 88521357631641)) (node (lf 129205167038635) (lf 12986944728738600452128) (lf 10201096216) (lf 129205167038635))) (node (node (lf 3288473613) (lf 94905178115550791936065562) (lf 141303419347177) (lf 12483067962)) (node (lf 1269787) (lf 7121298999747529801888) (lf 3162383) (lf 17046683772)) (node (lf 7084274890716363292816) (lf 122060287959190) (lf 3375473) (lf 7084274890716363292816)) (node (lf 1433647) (lf 13134550210374361710628) (lf 123155772080156) (lf 1433647)))) (node (node (node (lf 1597587) (lf 132503030849709) (lf 62129454227497) (lf 139649252048936)) (node (lf 10403111059) (lf 106115557073053) (lf 7986798679) (lf 1597540)) (node (lf 121506840682637) (lf 48933166948361) (lf 3391797) (lf 121506840682637)) (node (lf 127004935774371) (lf 1810525) (lf 3539327) (lf 127004935774371))) (node (node (lf 188423) (lf 3557187619) (lf 1941613) (lf 589876)) (node (lf 1237015) (lf 140200686117051) (lf 2089087) (lf 15034081376)) (node (lf 12819112095) (lf 13758931085) (lf 3440961) (lf 12819112095)) (node (lf 8560118009301034123428) (lf 105785658223678075989245982) (lf 819207) (lf 8560118009301034123428))) (node (node (lf 95117487743109) (lf 104465954168998) (lf 140203907735783) (lf 117659958689846)) (node (lf 84122774184073) (lf 1581121) (lf 141304291786944) (lf 131956428636256)) (node (lf 123705863954585) (lf 132506252353741) (lf 3293535) (lf 123705863954585)) (node (lf 97318390292645) (lf 123710025113761) (lf 13892780056) (lf 97318390292645))) (node (node (lf 5436219409) (lf 855787295844155546) (lf 9445818464106941382832) (lf 12885491776)) (node (lf 10404368998033204142098) (lf 9445602264933327044768) (lf 3293455) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 5973401673) (lf 3359091) (lf 2886000675)) (node (lf 3154468903) (lf 131407277777095) (lf 139648446742556) (lf 3154468903)))) (node (node (node (lf 1409359877) (lf 106114751766697) (lf 7584161865) (lf 1597612)) (node (lf 29139004497941) (lf 35738356244511) (lf 966744) (lf 17047249022)) (node (lf 8117414157133615939732) (lf 1794253) (lf 3522869) (lf 8117414157133615939732)) (node (lf 127005338427555) (lf 68725987057693) (lf 11275395112) (lf 127005338427555))) (node (node (lf 1368199) (lf 1387141674136125460) (lf 68727060930637) (lf 15033172020)) (node (lf 100615985504407) (lf 140200686117039) (lf 141304358756543) (lf 16107823216)) (node (lf 14966841503) (lf 1695823) (lf 3178821) (lf 14966841503)) (node (lf 8560118009301034107016) (lf 123710025162911) (lf 17046757502) (lf 8560118009301034107016))) (node (node (lf 918820095555379332) (lf 104465886920854) (lf 140203773452463) (lf 131953610063926)) (node (lf 88520954912905) (lf 1441187619047702560) (lf 3227907) (lf 16107044964)) (node (lf 123705863938201) (lf 1080978823360118928) (lf 3514795) (lf 123705863938201)) (node (lf 130303739076749) (lf 9445746397716005126304) (lf 126454038577176) (lf 130303739076749))) (node (node (lf 11879456905) (lf 35738222026805) (lf 974899) (lf 12885721152)) (node (lf 120409073885339) (lf 811075) (lf 3326235) (lf 120409073885339)) (node (lf 55528894275619) (lf 6510288921) (lf 3219847) (lf 55528894275619)) (node (lf 12819226791) (lf 127558852591782) (lf 102265856147496) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 35737416572945) (lf 57731273498665) (lf 13892911144)) (node (lf 7674638256168252833928) (lf 35738221977629) (lf 1040503) (lf 589891)) (node (lf 51129505521691) (lf 55530236715013) (lf 3309863) (lf 51129505521691)) (node (lf 92370051022980) (lf 15101272217) (lf 3473789) (lf 92370051022980))) (node (node (lf 11074084997) (lf 132503030833297) (lf 16108036326) (lf 1409148)) (node (lf 10268876947) (lf 34638576148527) (lf 8389615707) (lf 819272)) (node (lf 2214846487) (lf 1053962173398220994) (lf 3359035) (lf 2214846487)) (node (lf 57727649128485) (lf 14832853149) (lf 12214919222) (lf 57727649128485))) (node (node (lf 40133315338245) (lf 11437512784544503578662) (lf 131957302051020) (lf 17046683700)) (node (lf 6715326495144419672198) (lf 140200551866543) (lf 1153061708313116862) (lf 14362116182)) (node (lf 53330676293657) (lf 1695943) (lf 3342667) (lf 53330676293657)) (node (lf 102816082665643) (lf 53332690051105) (lf 100065759117336) (lf 102816082665643))) (node (node (lf 1433759) (lf 101717040758936) (lf 62129454063665) (lf 13893058618)) (node (lf 7969822186296669536392) (lf 141300197744817) (lf 3449251) (lf 139653412798566)) (node (lf 123705863905425) (lf 52232775720983) (lf 3309933) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 59930430971941) (lf 105563585773596) (lf 8707709976289488486540)))) (node (node (node (lf 1204359) (lf 11216124835161333678096) (lf 7047274537) (lf 126455112319016)) (node (lf 1812127763) (lf 106115557187757) (lf 8523800679) (lf 14362894422)) (node (lf 121506840682651) (lf 963883583311200390) (lf 3309867) (lf 121506840682651)) (node (lf 88859811084653856798556166) (lf 14967087323) (lf 3383707) (lf 88859811084653856798556166))) (node (node (lf 13221798021) (lf 132504104607889) (lf 7315742763) (lf 12885426228)) (node (lf 10268876933) (lf 106115691405495) (lf 1711436586065559612) (lf 17046683720)) (node (lf 6375858207) (lf 14832771277) (lf 3350935) (lf 6375858207)) (node (lf 128104447402149) (lf 1826911) (lf 14362001415) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 105015777091735) (lf 132507192090855) (lf 13087719478)) (node (lf 48930482233367) (lf 9371810785588751483038) (lf 141304358772929) (lf 139652339056726)) (node (lf 106113677910173) (lf 62128917192777) (lf 3277149) (lf 106113677910173)) (node (lf 129205167055019) (lf 12986944727638820388896) (lf 13087473688) (lf 129205167055019))) (node (node (lf 2214731785) (lf 105015911211163) (lf 9445818464107210014896) (lf 12483264570)) (node (lf 32437673631771) (lf 9445602264933595545776) (lf 3211535) (lf 32437673631771)) (node (lf 1335331) (lf 118761685827734) (lf 3408241) (lf 1335331)) (node (lf 3288719403) (lf 13134568226422339960868) (lf 10469802012) (lf 3288719403)))) (node (node (node (lf 1597603) (lf 106114751783081) (lf 7047258185) (lf 1409076)) (node (lf 1220629) (lf 103916332482716) (lf 7986667575) (lf 16107724912)) (node (lf 121508719730837) (lf 745549) (lf 3424565) (lf 121508719730837)) (node (lf 100617059377319) (lf 68725987057755) (lf 10200743943) (lf 100617059377319))) (node (node (lf 319495) (lf 3959873587) (lf 68727060930667) (lf 647220)) (node (lf 47832447000599) (lf 106115691372719) (lf 14093884496544902529118) (lf 819279)) (node (lf 10671579287) (lf 15906611405) (lf 3506497) (lf 10671579287)) (node (lf 8560081976655523119240) (lf 123710025195735) (lf 1106020) (lf 8560081976655523119240))) (node (node (lf 95118293082253) (lf 104465954168982) (lf 132507192058031) (lf 123157516910646)) (node (lf 88520954929289) (lf 35738356260913) (lf 141304291655872) (lf 15033401440)) (node (lf 123708011454623) (lf 132505178579089) (lf 3318163) (lf 123708011454623)) (node (lf 103915460059301) (lf 9445746397716005191888) (lf 117657945423896) (lf 103915460059301))) (node (node (lf 82209907429036952849055752) (lf 103366643761306) (lf 9445818463007429755056) (lf 13893107776)) (node (lf 10404369013426501148690) (lf 9445602263833815416992) (lf 3490065) (lf 10404369013426501148690)) (node (lf 11208532131) (lf 5973401625) (lf 3252619) (lf 11208532131)) (node (lf 7449468971) (lf 130857454854342) (lf 11544100904) (lf 7449468971)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 7584161833) (lf 1409096)) (node (lf 29138736029701) (lf 69823350956091) (lf 7919698008) (lf 647240)) (node (lf 8117414157133615939724) (lf 1925325) (lf 3359031) (lf 8117414157133615939724)) (node (lf 127005875298467) (lf 68725718491165) (lf 1409159) (lf 127005875298467))) (node (node (lf 1630343) (lf 1387137825643986964) (lf 68726792429645) (lf 819252)) (node (lf 118208171548823) (lf 140200686117023) (lf 140203773386943) (lf 1695868)) (node (lf 1318945) (lf 663631) (lf 3195211) (lf 1318945)) (node (lf 1400875) (lf 140202833862815) (lf 85772107743256) (lf 1400875))) (node (node (lf 918828892453707908) (lf 106115288719529) (lf 9372026984762365821102) (lf 12214829110)) (node (lf 101715631349909) (lf 1441187618913386528) (lf 3252619) (lf 1015908)) (node (lf 106113677893777) (lf 12470404365078690807826) (lf 3539297) (lf 106113677893777)) (node (lf 130304812884109) (lf 9445746397715736690848) (lf 131951596797976) (lf 130304812884109))) (node (node (lf 14026940553) (lf 68723839311931) (lf 1007715) (lf 126456722931776)) (node (lf 981871590655615122) (lf 1614019) (lf 3522845) (lf 981871590655615122)) (node (lf 55528894308389) (lf 5973286937) (lf 3375485) (lf 55528894308389)) (node (lf 16040583343) (lf 130857387475110) (lf 105564391079976) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 62126769446953) (lf 7584161895) (lf 117659019165736)) (node (lf 1204243) (lf 68723839311925) (lf 974951) (lf 1597512)) (node (lf 51129237069837) (lf 11953832472922519257092) (lf 3375401) (lf 51129237069837)) (node (lf 1368103) (lf 6376104027) (lf 3506557) (lf 1368103))) (node (node (lf 13221568645) (lf 106114751733905) (lf 15638249640) (lf 17047060606)) (node (lf 10537312403) (lf 69823216705591) (lf 8389615675) (lf 15435874376)) (node (lf 2080595991) (lf 5436448837) (lf 3391803) (lf 2080595991)) (node (lf 10920940892388331929636) (lf 15101305037) (lf 589831) (lf 10920940892388331929636))) (node (node (lf 40134926082057) (lf 11437512784544503578646) (lf 1957999) (lf 102266795671606)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 140203706269886) (lf 126458199326806)) (node (lf 53330676293649) (lf 1827023) (lf 3178833) (lf 53330676293649)) (node (lf 129204361732267) (lf 53332555800609) (lf 102264782405656) (lf 129204361732267))) (node (node (lf 927837191354318982) (lf 94905178124558541550665770) (lf 13577312605488510992464) (lf 117660227125306)) (node (lf 7969822190145161576584) (lf 141300197744801) (lf 3482023) (lf 16107143280)) (node (lf 123708011454617) (lf 122060287959238) (lf 3285391) (lf 123708011454617)) (node (lf 8707709974640019669132) (lf 13134568226422340206660) (lf 10469572636) (lf 8707709974640019669132)))) (node (node (node (lf 1335431) (lf 97318524526761) (lf 7584161893) (lf 131952670539816)) (node (lf 10134659219) (lf 106115557187741) (lf 8523800663) (lf 15033172035)) (node (lf 86322065875085) (lf 1035941177349128326) (lf 3178801) (lf 86322065875085)) (node (lf 88859811120685952352403462) (lf 14832853147) (lf 3408255) (lf 88859811120685952352403462))) (node (node (lf 7231862348606289805445) (lf 3691421747) (lf 7449960491) (lf 548916)) (node (lf 10537312389) (lf 106115691405487) (lf 14020088513050138345532) (lf 14362992726)) (node (lf 10805829787) (lf 15906513101) (lf 3375425) (lf 10805829787)) (node (lf 97318121824393) (lf 69825498701911) (lf 14362402902) (lf 97318121824393))) (node (node (lf 684626317392527492) (lf 105015642742935) (lf 140203907735787) (lf 12214403126)) (node (lf 48930482233365) (lf 9371810785588483047582) (lf 141303419248833) (lf 15033204832)) (node (lf 123705863954589) (lf 101553901350691461298487368) (lf 3211615) (lf 123705863954589)) (node (lf 129205167022243) (lf 123710025212113) (lf 10201137176) (lf 129205167022243))) (node (node (lf 3288473609) (lf 104466222637226) (lf 8892402629997261095088) (lf 139650460008506)) (node (lf 32437539397651) (lf 9445602264933595545760) (lf 3244303) (lf 32437539397651)) (node (lf 2617548835) (lf 1777753) (lf 3482023) (lf 2617548835)) (node (lf 3288719399) (lf 1892455) (lf 126454307012636) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 132503030849705) (lf 7047258153) (lf 12215222326)) (node (lf 29138736029715) (lf 1564735) (lf 7919698008) (lf 1597564)) (node (lf 6936696433977169445004) (lf 12175328519692063703106) (lf 3473717) (lf 6936696433977169445004)) (node (lf 127005338443943) (lf 68725718605853) (lf 10201653272) (lf 127005338443943))) (node (node (lf 1122439) (lf 3691405331) (lf 68726792478821) (lf 1695796)) (node (lf 100615582834835) (lf 106115691372703) (lf 14093884496544902529086) (lf 1695844)) (node (lf 12819095707) (lf 15906480269) (lf 3522881) (lf 12819095707)) (node (lf 8560118005452542083208) (lf 140202833862875) (lf 16107233392) (lf 8560118005452542083208))) (node (node (lf 95118293049477) (lf 101167352037526) (lf 140203907735727) (lf 12214632502)) (node (lf 119307817394327) (lf 35738356162593) (lf 3162371) (lf 139653010145376)) (node (lf 88521223381137) (lf 132506252353681) (lf 3408225) (lf 88521223381137)) (node (lf 130303739125925) (lf 8302034753247350751392) (lf 123155503644696) (lf 130303739125925))) (node (node (lf 10805715085) (lf 104466155389082) (lf 1007735) (lf 117660629778496)) (node (lf 102815008792731) (lf 565315) (lf 3178773) (lf 102815008792731)) (node (lf 93469629776035) (lf 6510288969) (lf 3449251) (lf 93469629776035)) (node (lf 12819243183) (lf 130857454854310) (lf 11274715176) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 132503030833321) (lf 62129453998121) (lf 1695916)) (node (lf 29139004465157) (lf 35738356211759) (lf 852056) (lf 1695816)) (node (lf 8117414155484147122316) (lf 1794243) (lf 3408183) (lf 8117414155484147122316)) (node (lf 127005875364007) (lf 12839366271999406604316) (lf 425991) (lf 127005875364007))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 13429734148749317144652) (lf 15435874356)) (node (lf 118209782161559) (lf 105015911309487) (lf 140754603065566) (lf 17046683727)) (node (lf 53330676293663) (lf 778319) (lf 3244363) (lf 53330676293663)) (node (lf 58827831894059) (lf 9371954918371161129118) (lf 92369177608216) (lf 58827831894059))) (node (node (lf 9961593105864873607174) (lf 106115288719513) (lf 1974385) (lf 139650191573046)) (node (lf 6789122479188201341064) (lf 106115691421881) (lf 3285391) (lf 17046683748)) (node (lf 123705863938193) (lf 1777813) (lf 3391845) (lf 123705863938193)) (node (lf 6936768500368374268044) (lf 9445746396616225063072) (lf 10201563160) (lf 6936768500368374268044))) (node (node (lf 11879587985) (lf 33539064504349) (lf 1007667) (lf 131954281152576)) (node (lf 981886983952621714) (lf 1630403) (lf 3178785) (lf 981886983952621714)) (node (lf 55528894275589) (lf 15101272279) (lf 3391869) (lf 55528894275589)) (node (lf 1450033) (lf 1908841) (lf 11274838056) (lf 1450033))))) (node (node (node (node (lf 1335429) (lf 62126769446929) (lf 62129454243881) (lf 123156577386536)) (node (lf 1543675923) (lf 68723839311901) (lf 974935) (lf 1695811)) (node (lf 85837127663781805736280076) (lf 13758931077) (lf 3408169) (lf 85837127663781805736280076)) (node (lf 30239321546787) (lf 6241869851) (lf 3539325) (lf 30239321546787))) (node (node (lf 13221601413) (lf 132504104607913) (lf 1925227) (lf 12214255668)) (node (lf 86321931657349) (lf 69823216705583) (lf 8523833403) (lf 16107044936)) (node (lf 6375596059) (lf 7315628109) (lf 3440955) (lf 6375596059)) (node (lf 10920940888539839889416) (lf 15101304989) (lf 1105992) (lf 10920940888539839889416))) (node (node (lf 92918464454789) (lf 11437512780695877238806) (lf 69826572574823) (lf 105565330604086)) (node (lf 1253401) (lf 140200551833775) (lf 141304358904033) (lf 131955757547606)) (node (lf 87046200935750735069642768) (lf 1958095) (lf 3211601) (lf 87046200935750735069642768)) (node (lf 102815948431523) (lf 12986944728738600517664) (lf 105563317338136) (lf 102815948431523))) (node (node (lf 1187857) (lf 94905178124558541550665754) (lf 13577312604388730732592) (lf 123157785346106)) (node (lf 7969822190145161560200) (lf 141300197728433) (lf 3547567) (lf 139654083887216)) (node (lf 123708011454609) (lf 999917878962077846) (lf 3309935) (lf 123708011454609)) (node (lf 8707709976289488437388) (lf 13134568226422340206628) (lf 117658213859356) (lf 8707709976289488437388)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 62129454227529) (lf 11275305000)) (node (lf 10403094675) (lf 103916399599773) (lf 8523800631) (lf 819267)) (node (lf 121506572230805) (lf 48933703852101) (lf 3375413) (lf 121506572230805)) (node (lf 100616656707747) (lf 122060556427418) (lf 3441023) (lf 100616656707747))) (node (node (lf 73735) (lf 3959857203) (lf 130857723322538) (lf 1597492)) (node (lf 702645114753925252) (lf 106115691405471) (lf 1711436585126035516) (lf 15033172047)) (node (lf 10805829783) (lf 15906480325) (lf 3408193) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 105784551419033653416149022) (lf 15033171975) (lf 6789194545579406164104))) (node (node (lf 86321394720901) (lf 855785096552431766) (lf 132507192090799) (lf 13893025846)) (node (lf 10330573015638421454856) (lf 9371806279240076607646) (lf 141304291786976) (lf 126458870415456)) (node (lf 106113677910169) (lf 101553901283135817486237712) (lf 3277151) (lf 106113677910169)) (node (lf 1053944579064422562) (lf 123710025212065) (lf 10201194520) (lf 1053944579064422562))) (node (node (lf 3288604689) (lf 104466222637210) (lf 9445818464107209818288) (lf 12885450816)) (node (lf 50031738724379) (lf 9445602264933595480224) (lf 3260687) (lf 50031738724379)) (node (lf 2885984291) (lf 6510288983) (lf 3506545) (lf 2885984291)) (node (lf 4228259887) (lf 61029942616103) (lf 10469998620) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 132504104607919) (lf 57731139051561) (lf 12886310976)) (node (lf 29139004465171) (lf 35738356244535) (lf 966760) (lf 17046683715)) (node (lf 8117288054694580748428) (lf 1679555) (lf 3506485) (lf 8117288054694580748428)) (node (lf 127005875314855) (lf 68725987057741) (lf 11274616839) (lf 127005875314855))) (node (node (lf 1237127) (lf 1387141674136125476) (lf 68727060930661) (lf 14362001460)) (node (lf 118207768879251) (lf 140200686117047) (lf 14093884496544902398014) (lf 15436734566)) (node (lf 14966579351) (lf 8707854109071898083468) (lf 3547567) (lf 14966579351)) (node (lf 8560118009301034123400) (lf 140202833862871) (lf 1106044) (lf 8560118009301034123400))) (node (node (lf 112711552966797) (lf 855785096552431766) (lf 140203773485287) (lf 126456051843126)) (node (lf 119307280507017) (lf 1441187619047702576) (lf 3195139) (lf 15435874404)) (node (lf 106113677893785) (lf 1080987069898670284) (lf 3490145) (lf 106113677893785)) (node (lf 130304007577765) (lf 9445746397716005191840) (lf 10201366552) (lf 130304007577765))) (node (node (lf 10805715081) (lf 1548349) (lf 974947) (lf 123158187999296)) (node (lf 102814874558611) (lf 680003) (lf 3522841) (lf 102814874558611)) (node (lf 1351717) (lf 53332287234073) (lf 3187075) (lf 1351717)) (node (lf 12819226795) (lf 1071984270166769830) (lf 100066832859176) (lf 12819226795)))) (node (node (node (lf 2483200005) (lf 106114751766673) (lf 7047028777) (lf 14362706006)) (node (lf 10182728842672787832836) (lf 35738356211743) (lf 8523849851) (lf 14362001480)) (node (lf 8117414157133615890572) (lf 1925315) (lf 3424567) (lf 8117414157133615890572)) (node (lf 1384489) (lf 15101305051) (lf 1105972) (lf 1384489))) (node (node (lf 13745036271621) (lf 1499191) (lf 132507057873069) (lf 16107044916)) (node (lf 118209782145171) (lf 105015911309471) (lf 140754603065534) (lf 17047347326)) (node (lf 35736342732825) (lf 909391) (lf 3260747) (lf 35736342732825)) (node (lf 1342130966160039970) (lf 9371950412022486253726) (lf 11543969816) (lf 1342130966160039970))) (node (node (lf 1302673) (lf 101717107875993) (lf 62129856946281) (lf 105565599039546)) (node (lf 7969714099905612644488) (lf 106115691421873) (lf 3293443) (lf 131956831289446)) (node (lf 123708011454621) (lf 120960776175764) (lf 3424613) (lf 123708011454621)) (node (lf 8707709976289488486564) (lf 6913040483) (lf 139648178307096) (lf 8707709976289488486564))) (node (node (lf 14027071633) (lf 68723570860085) (lf 811059) (lf 12885917760)) (node (lf 1286173) (lf 1613893) (lf 3211559) (lf 1286173)) (node (lf 95119098552483) (lf 14564384921) (lf 3416479) (lf 95119098552483)) (node (lf 35737416622121) (lf 62129454243941) (lf 13087604776) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcf41d7430585ea0c121a6c33b06990ef621087cc809b0b042624035806a01321acc34106b10d5e1a08356818b00dc06240c3806e030a184c34507790bee17d8308877f0d1c22d430d868a0efa185c2fd0615043e17e830c81b300d406c408f821e023a390c0370e411cb602587f88b17132c1db83d689df13bc02e445f8b16117c3964047808e06ba0efc43103bd1d8e02587629007105420d86d88a6f105439c45298a6e14a2400c415092d1ffe20687388a47162c291474f80fa1d3a240c58b09010846111821100c91ff60e3826c8ff7030412947f98de606e21b3c0bd06cd1fde1b687848feb1dfc34047f3851e15d60e4826c8a2715d428947f18f26037a3f7c4c908a211aa27ec05d09d215dc27e47ed868a0d041ed47eb893e12aa2b2c4890fad13be2b284ee8fd3106c24e47a189061e822bac5750ad91f9e24384890ca11f96220846e8fc7098417947a789121e9a05bc0b706d11dae129825101721daa3f0c19304a11f5624f87d48fbf0e2c1b246e389061b8a3eec2b5056601923a1c2250e851f6e16382c900c91f6602580828faf106c24b40438086126411c84750fab144c2ba84aa8fa702c41d583688fa305fc0e381dc8f9f071c0ba47cd832a114c1fa47cb893e12da3e4c05302aa047a26ac57709aa00023e3c45107e51d4612d875081b301dc01080d900991f1625287c3873212aa3e0c5f105061a023dfc2850d01150e2a183148f7b0de424c47bb86e612623dcc22f04f208e23dbc22d048d1ed604c827d04711ece209849a8adb09fc2b6478b84f61bea11dc23b07cd1d2613d878a8e2709fc38945098e9214223d1c4a90e4a119a2b0c21f041e019211dc23b0ac10dde1bb87a28f6310dc25444f786e21252273c4e709ed1ebe1bd86aa89d713ac02e47ad88261aaa3d5c6dd0f53103424e44e589ca14223d3c41509351e960cb82508f470d2c1e547a18912197229ec53d06291e7e09f82d88f3b0fac2ae85068f3702f41b5479381221e4a3ccc0bd04a51b8e24286e28f2f106424e454b8812126a069c0d3035d14fe0c7825089bb152c18a84dd0a7d1e5602b81e68547062415182428f2704cc07e479186ea12723c7c0bd04a91e361bd849c8f17129414b84a90e1a0b5a3c4c0310066091a1c6c3e708f612a2047c08f071a03ea3c3c161044a098417844f580fa019204fc001013e13542bb84f48f0b120c24c4781817201923bec2a105ad15c62b885228b1316242c5850e842b085403245eb832e0fe22f2c5e50efa104c2f5477d8f021df42f447818f02125a3c1c22b042e01923c0c77f0be2121c24485e70bc20edc24e836d0f0216ec05e83688f030dec2f2477f8906125a3bec49d06ea17923bdc22f04f208da3bcc49f095115d62ba85808eef129c1324775893a126420984830db91dce23d847d0ee30fa438182368ecb107c24e4763843201b23afc48f054a091229dc4a90862078a15fc47d09550af615e806501ea0afc13742bd83860af2270c53b06290af615e826c855f0b0c162806482630edc260406d82fe06ba035c1c704e5010e23c849880830ab4157403f84de09cc0988764802f005c0208762802f005c01f80430b990066244873e802f005c00c875e8037122424c401980da01ac021801b0032138414286a88edf0ae415d80648edb06dc0b981b88ed7064c0324769850a17723b3c2850c451d960fb80648ec7010c30047618e7217da288c7370479138611e851109c214bc16d475f808618c23aec40d0eb7121c24a474789121be22b6c4a5095508ee2b68582802f010c00b8670807b063c12a40178e8e02c402180670036006400e803d002e098410c86850d3a169c318823b07fa1ce4326875100ca053c06e80a3002a05fc0c781ae8e73122424b423b8b4e1a74342821904c206e40db817f0d46005411d80a30e7108ee3a581950c9a08ec3524759856e12fa3abc401092908ee11683df080208ec38183e88eab122419ac22d048501660ee81df066a01623a9c48509290abe15780648ea3064c3a6474f83ea04c4032474d8566093a3a5c213032606da3a4c4e50a2913ee27384fa8e8f010c30d4745890a1cca3a1c21300c915762bf855c8e830a1c257473f86de126239ec40d092d1cee1fe84968e7301940a780dc8e6f1bdc297473587fa1c1a399c405092d157e2ba855e8e6319e40b286cc8e5f089c235472d8b1212d2395c2a5096d1ca602e831509d615e429d47278a3609122bec70d05b5155e2ac85568aab0f1c2be857f0aa91c96385856a8e3f1c7c2c4452189ce1482391c58b0b111c8609980910185147e2ba851e8e3f162c296471d86e61a7a28cc4e70a3115c62c5857a890315c4240471b8096173238cc15302ce019238bc17b046d1c5627185808e2708bc11c47118e1a0b62387c4ab0e1b14bc385c57f0af91c2624284968e0f0db424d451b8a5a136e2c5851a89af000402e84d70af213aa26cc00109b61362382c3e70e071454380c56d0ac11bfe11682388a6b139c29a46fd80020c5426c85730a79138e27185128df7129425446f98802125a37bc57f0a211bd602e820909d215dc28646f387fa126a135c28f04d6078a378c15d029a0192377c401082a1a940cb86008ddb10840cb81b6863f0c7c00a46c18dda1b041b886a08ddb0dbc1ba869e8dd71bac36b84050db11bae20684010dbd) (q (ReplayFast.packedGroup 6 0xaec431446b84520e9c32988610456218c226846b07fa21963c8864c90c70e9c32981c50cb908a6264865d099a194c0e2c78502230dd4326410b8cb6168c327850d02961e0c085811102b60e4443082290c8a08bc2b6827f0b0e146411b8863038a1852431c17703ba1852114c041039609c20e6c22904da07342a9486187520e8c402485f81f209ba027c15b009e047a05bc3b7016d21761bc878489fb0974129414789fa051a3e7c17f0f9d216e220843f1025216607c811c8fcb072421f844b085d124e130804b01b9110e183844285a70d0c1a383f683130b4c0c44443804e110a0e8c28503a1061e0198186860b124c3f242f585ea0c12224c25b08911f1614087c48e7f121c39f47b5845e1ed2023c21b008d211e26488468b37166c3d0410f8076043a0e9c6bf0012074a42bc1c304d91f060b281590f81142628482368b07072413943e9873e0e9400941d5860605f41f441d38d7e004c008852a83a310dc2c1405180a20014015802303a607440ea826f01060cdc08580fa90ab0aac12840478302011a224c4490326084c42a802303610c2e01d830a90ab018401a84488ff71f743fd806490a706441fa4851851e03dc08e484f8bc20a4430a484d806e00e412a484b8362008c0db4849830206e2423c2b908aa12fa422c347068a12f20dec53d037a137a421c19b04a906d6070802101c9060e002800f030501e60d88079036915561cc855490830a24141867e8ee7127c3e1466d8dee1c2c11b847d09590816142820505ad13d609684f48b1f19b414085f08a7307dc0fc817489ab098411282130fba019412bc0b904ad0e6e05e837f06d5010e1cc828901320de40214231872a163a04ec289047a08dc04b809d08fa08c415f84d909520e541cd8772860b135429c83048f77121c3dd483784be02e4072466781ce04bc07145c58cc2104c24e866108261e44333836d06e20dec33285c5106e122424186450cda20fe05e83b706d113c627884de907b121c24486650c8a20ee0cb883984be1e3a41bc66103cf104c24b41cf83ce077421f81ce8a1b056c286483588960fd2286c14b00c9128e1db84c709791286242840b092d0e5e1168236841308742354189853a0a7c274850d03120e4c1cb84a104110626274850d095612bc2518189041110e60a182da8867081c0c4c4390865061e0c4818709ad20ce0ab80a901c120c61c9858f894612aa1e1c49f0a3a147c385858f09560f0c3e5482f85ae0b6c411829d028a1ca23b9c4350a79160e0bd83eb0ee6160a250c20108661ca425084a88aab1554255482d872212aa415c77905421c42414c14107911c5e11687168adf089417944678ade119a413c2050839209632284a50cb5208e14f813d05b108a607b826e842b08a410a4821874a0d441ee481f873e0ed41eb478184ba1f741288253033a1e023f2c3730935088e11183530fc920761db83648afb15f4257481b84420a4417745838e02160c254472589521c942324819886e05ec25488178e2a08da078c26504ce10ac07884f90a850a6614c82d90242099a1f0c3e107c90a8e11982a2902b113425e456384f609fc315443d854a12d218ac43d062a158a26ec6d90d9a131c36e439d89ba0e72105c50d0415204e35d8013001200442b947e986f21fa200ac6b9002600240088014819f1224313402f806200bc0674811882a1272407c2f705f21202292c6030a49201e13c8806901b0a6c25b45258012004c00885248e3f1c7c16c480b852a0ba20c6c4f10319201e3dc829b100d202628481a8900f1cdc16c47cd8c6a1f32402c64f0026002400885528adf155c2b744478916111c25a441d808a10740d447cd8026004400485508f2f0eac1eb442d885a000428581be8ed7123c12147638d9a1054303471d851e014c0ee4433840210cc394469988ae10ba34ac2ab0516097417485610172094a349c21904c20ba2221c02b0886079a348c221099a0bba345c6b106f2174230cc6190d611a1632983790b85192e2ef83790da918be116857f04721bdc28e461986de1ab22ffc64d06f6170a2e5c7af0bbd16d62da871d0b9916d61b8837b0ba516ce2d985d506f61a822d9c37906ea17322cdc4830dc6066c2954599858209b22cac28b041e087c020806501ea09c22bfc22d048915e60f181dd087e004c0048182857b0a3c15e457786ea1e5a00ac5b5002915ce2db85768ab316542b945538b4615622a8c59f0aa515262d685508a8316cc2a4452b8b721502292c5990a5514062cd85248647169c28042fd80760bf2185c3430615043e1a1810e8027004c191400980120c8a008c0110645005634980148aef1a5400a45738b9600522acc64b0029154e31780148aa31a2c00a45498d2200522a0c699002914ae2ff80148a4b186400a45018d0a005218ec31d00290bf617e8014862f0c5c00a44f98a5613e218ac553062901762a9805c8003154c00044f38aa61542278c5730a010d3e2bc834e89c315e427044e98aee13a2276c57f0a4901ce2ac8072869f15241a743158a820c52039c4f300e50176278805c89d313a402e44df89da0172000c4df00011d7e12f876a8eb709843b1474b86de1d6a377c4850df1116e119875e8893096c3a5435b88261bba0c6c0330319062e019818a869f0bdc1ad433b86760d3a19fc33f08910ec619e83b0875f) (ReplayFast.packedGroup 6 0x198c25286b5086e12a42c385190a6a15ec291822f0d0e16a419c82970e921bfc1cb829904ce081c100801f02f2022426b42cd8e8a0762123c2470d7e0b34150864f0d7e0b4c35b81d9080a1dfa166c2470d7e127c0ec82cd0e3e111c35b82d30c9e0d0441542d384920b4c30142cd8c6a091c166864f0d7e076419a8341886e1ad219ac49f03b2092430181f50af61c8c22386b705a7065c16983fd0efd0b3609d82d1059a1ac435f81d908ba0d041a284d10fee0f6a166c6bf091e0f0c1664247866a091a1aec49708321a7219ac347068a0134244864e859b0cd40c281d9092e0ff4202840684e30adc26241fb868a0d1c241848903f61afa124c2710c9e100c1b682490ba20ffc1a1834506cd09c624487d703b309c41a3834103b21ae41b9846d059a1874345821d0806180a166c2710ba2092435c82cd093109c61b98271068e0d040ec86b908da0fac1ae43ff8d5a0dc434e43eb87fe0faa20ec343068a1072138c37304e2193c1a18345003610761b683650c31105e05a825484e3105c1388498882f0d0c1a3848507e61ada203c2d30d6d100e24e83ff882a1ad21f5c6b9059a125a1b9c3730d721ac439d82cd89060b3426386be86e70ff43c8869c86bb180c10e861c839b08cc0e6424986860d141b68373049109c61a1834506da09c20ecc6b903b211a439d82cd8906211435f42ab903a1ab20ecc6b50d720d0c0ec86bf0dde1f1c35b41d983b20b3435a422986da0dcc30c82290ba109c61b38618845305943f641f5850a1de20ecc6b90c0608a435a81f503b109261b286ac8453180c11482478d6a125c209869c8453121424482288483021c12342298d6e065c3274205845a0a843b541fb809a193a0fac42105a5078e3be870d0ef1077e1b8849883b31bbc35b41d18e6e1bfa0d2c24908f20902086c51509c61c042c0838c8217123431b408f8fa612da035c40d0efd011614781c703b207441348229008a1b6c20a8403082a16641024045851e01ac0e381d903a209a41148045042e200c047877f10061b9c2cc87390cb1023e147806b038e07640e882690452011410b8803011e1dfc32185990e72189a047c28f00d6071c0ec81d104d208a4022821710061dfc0e8826903b208a414781c700d60ffc0d2817502ee011410b81e30862200c14a808f0216166408681d78e721952086c10d0e72191a085c6dd021a1a02047c10b055602063d08496808b071c0e881a502ea0ffc13481d904520a3c006806b03fa16540eb874f03ea07ec09a8065042202041f5880302ea05dc14a8045023e0e441d4808f0d32004a047c7f503be023c3bf86dc83bf18fc3738285093e1c3c16b408f886e1dfc1388642808b04d40ba8177012602a4047835d0d32004c19b82ff008a077a1aec4d106ba0f742d9849c87d707640e381d104d208a414786db082a0fac2cc84038efe1ba21f5c1d903a209a41f58228840b1ce432d41a587fe0a540e8826903b208a4147800d038e06140b9819b03ba07940fe843103f604d41088403034a1b642b28654834b10540bd81a50a0a141c26d855d07ce11fc23b82430409100e31d85370c4d0ffe14787fc87d71b6c29b865a859b10543bf42af850a191a0ecc28f03b21ff2134c1910f9d08a600681c7045209a407a81fa84530a3c03581c70c12085c11442698c120a3c10882298c1a10343bf86110b321d820e8c28f03a21ff2102c7d70cb10746102826903a108160ec828f001a1f4410d81f5045207ea0e8c205058207443b081d109421ce432b420583a20aba086c205021a14c2157c6e3092d0ab61d383d484e30a1416b866d0a5d09a60e3828f04da09cc09a81d9001a01ac1088269042d07ee0e3828f04e507660e3800d00d60a3c02b8053002601041578273026a0af4166853903f607642174269838e0034147817f0e3a09cc29c8229826a019210bc1e3088215e20e8c1d1042e1b5c20386d8842f100c20886de83a3182430683ff0c15011602285f50c0218243068285081e085c381823c808b200c02285c10bae07442ed4045845218fc3538285008a202411e42298452141c413863103a21a8a114c6f70aba085c31d82850479085e21b83ea83bf19f42e386710cfe19e42fd8417086e1e7420e41cd854a1daa035c28f01f201aa0ddc41b0f19043620d855f07ce11dc3eb410b856209b2074c0e902be194c0ab85c30c9e168c286885d108e1972074c10b0c2a088407481bb05d2077c02b8055021a073408c410d80aa02940868553038e09c20efc11f015202b405282630fa2154a0ddc0e90c2a088408585a30c9e0104029811b04d603e4220843f100903a608581bb0232185408f80530c8a196c31388250442168c32780e90d22206c11482e881d303a413f822f052a04d413380650a4e148c0fb84e30af608dc254817703bd06ee322810b0c2a196c313827f045e209411085a30c9e024c389850f0e4606ec029826905de0a543b7865d0f42085c24c84b706da1e5a134c4c9055906ee27185810a1e148c110811b01d209a40dd853a855b133410b42298992197432984b10f42125c42e85c304c217dc20a8654839b03e40e68804842f1e8405486850931042e085862683970ab40e5826c8217042c114846b042e0bbc15c886288d721842d1864f10ce0194235843f0c29219e43382210c29219e114810b05de))) (q (q (ReplayFast.packedGroup 6 0xfe612f8197049d0fd60cb84d48787065c26a81b6847708ec254437382c2053c03242098842082219fc0110ab10c9607080e70176012c03241bd80120044009854080030cfc000856681d711d423c826704ca03b407780eb09b206f217ac2150dd90ab612f82ac80870a3c02142bd83360fe2156c84d080e0ffa128c47708f21dc2114c0350b7a177403685db0a0e175a0e9c25f0187065c12a408d809206d4071841d005206ba036c7690b8d010e3e482bc806b08a40368485091200d426580430bc617a432b40438912010c03680350452132c06381d3076e026c32d82510c9a17fc23c80c30bc2195404c84130f5208e432c808d044e108421887ee84a3132c1db809b0186196c14485e083a709443f34035890e01b411480430906031c2dc87a10dc61b2c0cb85cb055a1b741be87a90dce108441a8449078600d441083b303a500d621084490786096c0cb836901820764376884b006a01ec1ed42ad899a1eac37340c386fa057c1d3858a811b0edc1be836908ee11d428a84e30e0216041f284ad05fe0e441af858b011a054c061409b856e1302036c06d04521b8c2f183b706fa043c1b2406d80da1e84063822909121f9c2ff86550f520256327865880db0ab4021806d0cf219c41bd83730f52114433e406d855a01b41fa844508a217b4251850d0cbe11dc23a84790f52142421b837b0b0e160439285a50a32157c11c823707ca026c04a8179064a0bd2286c4510bda188a251c4510bda158a1fac043055a065c286822907ea128c1fe864b0cbf1e34353464b80da0ab402181970a1a08a41fa83fd076e131414a856308f2192c3d485090b0e14d428c82d9019a08e2325c043032e0fd41fe86238f1a1a8a2b1c78d0d51143624380c70d860fc422886c70b6a1ea21f8c30b07f50dce0cb83f50cf210843d4867c868f024c1af42ad8906031c35585cb0ee901b60368485068d01b60368489055d01b6114804309060ce4036862284f309e42b182850cbd09e613c867e80db0d041a2837d0a1a0edc1be8365032e0da405f80c107e21314163840704960dcc10d8047055a0bf403d806c87e30e9c22c83f100ca0dcc10d82ad066a01ec17e817f0365188e24386750c170a1430546198d9209fc332427984f219aa2f1c485090e1b12128c197056e096c128457986f219c42f186788453121411486cf06f21a942f186d68453122406382290d0a19342f18654845315e411484510086108430c46178d861ea4363842108a2185a30cc19707e9185e18583f68c17121c36442298c161b4411486a08bdb17b436c84130d4d182e1bc860b0bda1272306c2c104b1182e36c85e30d4d17b620c840d0d4515e624180c70c961dd43554043890615e40218611090a121c244860b0c0a17dc15b85ed09960edc26184510c4618322f6c619008715e402185ed0996198c24284890c2e0adc3f38657076e0e7c1f4c3e908ae12f21f4c3a506fa0fa4004801105fa0d92331c579008617b42658663056e0ae424487e70b460edc1e1837d07ad198e2bc80430bda185e2658131090e1214362869f037618d22f6c4830dba031c24185cb102117a615b81308b53002400880130a91165620f84150d45010e24286170b2a16a436780430bd916a630b85950bd216a424485790cc6194c2e886d08cc7122402186630bc117a623a84790fd217a43668289103116562d48489090a15e42ca86cf0ca6174436881bb0d41165624283790b2a03fc2d484890af21fa43318659109e03a2331c3790af21744401849c8c6b121c3f385d10d8d185e30b86d28ba3132422887588b53120c063864b0ac10d0e1d483428af316a42bc84870ba21814242860b0c6a193c30646358ba2188e11486008ba317441bd86710ba20dec24384850b5215e4311869f0d4a18d4353864f88a2128a31ac2710d45188e1bd86a88b33121c2cc461d821a08da2d4c5a90c33181c1bc86090bc618022d4c5a90ec61e3435045a986f21d941bc85a88c2f0de42f7460380260c8a2f7c7650d51178e209849c8ba31d942d4c8110d4516663b2869e8b2b204436b4579818e120c30885cb0ac31d94355453b89061b543558539883e1e42286c03700760daa284c4750f6100e601b8039049d141e23a84791031141623a87c283b307643a1421783b2085a1f4c1d907d101160ec804489eb076427a44d583b2135226bc1d90ff512360ec8780842b076410a400983b20022008c1d9002111ae0ec856080270764009446983b21a52223c1d90fb910760ec874e880f07643ed440383b21dba1ffc1d90ebd08460ec821087d707643c143c383b21c6201fc1d9007d0af60ec82bc80830764020406583b201921b9c1d90de10d763828236868f1b84142867a855f0abc32d43458ece185a1a1c0ad060e0d7a1a0c8410bde0a142f143398f7e1ba219ac18103660094010835e85a71f5411b42cd88f214240d442ab8dc2188c3f286e484e311d423c8285103109262f783a90746204a123c29b048d07660ec86ba848f09e416c422988321e320fdc29705ad076611481d90d7e07ec3398345068e1224138864e845312640ec86bf03f619cc1a1836d083a132c11482aa83b30764241835c84530d840fd82290ce507ee12386b503b209ec331840d03f6125a123c2490c060d0c1a382cd0d6e091c327819707f5091e31a81d9048e) (ReplayFast.packedGroup 6 0xb422181c903b908a61d883c880f301e411481b087870a5c3e2870d03190eb62b687150e25085616c851b048d0036000873c8017047403a81188007085410e800b000600342804395845a08bc32243538e2212a2028c26f01ea09b40e1806510be216c108835300a21e5219dc85f00110c4e1d8831306750d76428805702190d661f18778869f104c27b43458906079a1a0c1e70c990cbe141832e867f0ebc1a7854c827f04fc04c8806867302641574331815a047a197c13f0132144416c408f8e46136c253808f08b50c46013835e82170a8408541e1804e0bec19781e0861f0ea41d1810c86071dfc180c40908021a8a17fc6c9017a17720eac233094e07540e6405186320142160c3710581069600081a480a3017c02842cd84b60f0a160c4910a950236001808c855f000431742938002126a138c0010931030e00680c2821b0a3c0864259850e1412128c1610925091e000857e847300043eb40278662009a114c20d00c9080e3eb86e483ff0044004860283ab09940e9c1710315069e02580e6817f02fc1b4419182fe06440d941a589b61c8c047857e833b0dd424c411384da044c139418d82820a1c16c416f875a0dbc1e3410b82820e64085414986ea1e1209ac0a90bc9044e09a80fa821b03dc2c1801082170a1c38887ea820300c401981a4804f009c17d40eb88fa11ec1ae40db8b2a125a050c0f50141010e0218246818705fc0d7820d0436019205bc193035d029e253880c8143052408a409b8816127204bc141050e1552026c5f5050a183a021c7370ef500e605080a70ae500d6000810b0c85000624284890002195c01a85d90bc6043c1cd4001891200d4061803901b6010c3f385c30bee168c1db8381016e193c32c800104c2132c0b2858b07b60cac1ac8061044a1e1c19282f30562044c05582930aa606443ad40018086122432a86470fce00d42e1864d0832036c1c086490b421214241847708ea11e432d82af086e14243d485870b0214642af8239046e07541f2809302f20bfc187835f0f461c941d283a7073e08042f08805012e109c0004043821a065c02188390186036c02183b70136193c01a804d0bb5026e265809a809b00d42e380db0086030c1db85cd0b2617242e7847708ea11e420c85d70bba01b421b85090f5215ec2c3858106da148c28c855f047208dc0ea83e5012605e417f8301061e0d7c3d18725074e081c22285bb098a01340754043821a036c0618487006a174c08086c700860adc26581318f0e0ab2080c19708a20fc2021c0c3090e19d430586890b5600d42e9810d08ee11d423c8043052a0b0441e869f08321b0c36485090af6161c2c085230a6a14642af826704ca0b643dc877b03aa02240b78101013d043606d80390186121c01a85bd0c0a02f41db838106d1036e244810d0caa1224086865301b61932086c131032e043441c80350baa175c0b5c0db0b9904c601c86070072182406d8600821b121c01c8605032e030c3608616808700d424380430ba5036e20987908087121c01c8605032e097c06183f90a7e02d42a482ad008e187a01cc0390086030c0b584cb091200d43f385c3076e0e040b2858b103e0fa201cc043018605ac26582b70262010c06182b7006a121c0b584cb01b6174401c847508f21b2436388190d85036e26582b70262174a01cc25d007209dc08682ed017a036a0b5c48902d6194c244822882d7063402180c3056e05ac02180c303fe18d20b5c0bd09f9043636486190512179c30f815708d102560048013067d010e01a804306da02540b58381021905ae021818d06fe0256021836d0b31010e0618489090e067402180950cea20fc323409580860674061848902d6069c32d865504e202520d3c0c3107e05ae24386c9050a030c24384790d8610540bd8271046e0944363851508a2139424e830b0d3e0c440d3818507f5010e02186770cf210543c886708087074c0ce80c30912010c0b586550ca61054432416b833e030c23a8479017a0b343b186af0d1a16bc36986cd02f60e6c11b82510d42143c28a84e305fe0c0c180852309ca1604255849d07220c441af81a9034e02ac05480a30406061417e85e50c1a09640b580eb8b8a0a5407542cd817a11d416683690bca0eac0a0833906ea15542f7433988f21a8c354817b102e1412166c59501521e442ca847508f21a8c354817b046e094427182ff0b0220b41af404384ee0a1414182af068209e41a285b701520b042ba82490085074e24386c3082a074a114c5390c9907fe20d81d38d8212720cec19f0186121c01a85d3031a193c114418d806a16cc086c7650b99030e2438483006a1e842ef86cb017a074c241818d0185036e12e8373033a1d32061c0c3090600d42ef853b0f821b7420a817b04a20bfc24184870d961e8405e8369079e0d7c06d80ab03fd030e24180350bbe121c36587a1017a043412e82cd01861842166c483031a120c01a85df0f42043412e84870d9602f40da80e103ff120c24386cb0f4202f4051859b04a9043624184870d9600d42ef87a110761844086818d86da1582086c4830dba1a0435e8697006a177c244848508ea11e420a817b06721ba4128823705fe1454271810d09ca160421d8435095612741c8835f014602ac05486ab0a5617c4188816b072a0b340d3853d03fe06320e9c1d30c21)) (q (ReplayFast.packedGroup 6 0x129413d8297092e005c24c81d30a3a136c2c384ed0a5a12ac132826705b20c9c1c3842b078a040c1ce4553876e0d922a7c2870f3d152e24187ca8a8f0844237454582a6059c03245438542032229fc487069d14f61aa83da8a771c1c1ed42a985160aa41758167008101de03b806488d7107442b846a88530c9c214453381f2002a214c429062906a60d486aa8a37031c2e584df8b2a1dfa26cc3a5073e2012208c4d909bd0486208812087f710441fd41d38822074a00bc411002d051e20881468a23104437a409d882202720c3c411030d1436208882e831310440c440f1882203c218ac41106290e76208839c89c3104427045098822150a275c41109d50176208805c89d3104427444df8822137a219c4110865141e1a883dc8a0b16d424a450185da0bcc15a846289ff089438d81b886eb0dd43d944118d36104431943d386a20e941e9407f87ae01fc1e944fd876e2052248c491093513d61db84bc89a710b4238434d891e0d320eac2a503a9122e245854a83e7129c0f94127894e049a069c26101a50b4e13082d2899f098427e447582c211d21acc48f06b104162478104806f096c01b43c18782133a266c3c109a50d5e1e0835686130f0418443db87b613d21eac3d509e90f661ec84f487af0f5c27a43d387a613d21eec3dd09e9058e0b184f482cf059c27a414d829a13d20a8c15109e9054e0a984f487670ecc27a43a1874213d21cfc39f09e905960b284f486fb0df427a4381870213d21aac35509e90f461e884f4879b0f3427a43b9877213d21ddc3bb09e90ed61da84f4876f0edc27a435186a213d21d2c3a509e9131e26384f4874f0e9c27a415982b213d20aec15d09e9132e26684f487070e0c27a448d899613d20afc15f09e91046000849708261aca1f4c41306ea0a4a1d6c0010351053e145814e81d710dc208817b01d50d4e13d81fa8673086c106806481a70dcc0c980d30ea10b4e246840a831703dc0c5403f845e09fc25280010ada0eb4169857b09b6148c39183388017002c01f8118824312943a483e906a604840a344f589ea000431c44f5892e13d436643fb87f6125a27ec161034d13d620986a089e3012c0dc44ef82c210f2273c27f0df5135e20d84bc89ab10841fb44ad80960392251c10f073509f6117827d046d124e020826e891b1144025844688ff111c1784131856e04c2171c26105c6095c0ec447d80021cca23cc25f08a111de05c8064879f0a243b9414f85520f3c0a7846288eb08943ec411380020802066c00f038e01140894037806e033206ac03701a90aa601b82a883e300dc0f843cf806e0f3a028c03700a101e601b807887eb00dc1fa4373806e0dca192c03706490bd601b82f4859b00dc16641d9806e0762235c03709e911a601b84d6887b00dc21e4463806e11aa18ec03706390c7e01b831e862f00dc18b4459806e11a2223c037088d107601b841c880f00dc2034403806e100a1ffc03707fd084601b821087d700dc1f5403f806e00fa020c0370081019601b806481d3191c2f080e90cb1115e2a8827106f60c8a11dc2890dfd01ce11d807288a7214c03944518f4a01ca0c8c19100e5112e421807287eb0fd40394209841201ca17ac2f500e50fe61fc8072857b0af403942cd859a01ca1f8c3f100e511263f2807284d309a40394443906a01ca21ec48d00e50ef61de8072887317ac0394199833201ca0cac19500e5066e0cd8072885b114c039442788b201ca212c45700e5108e2258072832f065c0394421884201ca1f6c3ed08490fde1fb807287e70fcc039441f87da1baa20dc45100e510661f68422821f0fb4087440b8dda01ca01dc2ef05da0864131403788160db401d80370b4e0dc41b585ac881709c42cf41e78002079a039c63d000201cc24b434d894e0ce206ac37301aa1d42154c2f305da087c020422b845e09fc11b41f185da0bcc115804083430004154849683170c3c08c4131899204c2082c4a70e55033617982ed056a0762017c379005e03340c640738d4a104c36b4017894a09ec244849703a6161c25484ab064e0a5c119824504860fec29685330a46099c132812501160e1c0f88171085603c437e84e10e520f0c081810509fe151c00b818b0fae107c0d0834d00e50fee14b82330912090c12284a504f612a40fd82d903da11840d0806f02461bd20e9c2970466122429a85210a5207ec16c824304ca0a640f6806f034213c40e943e984ce15c4254433180aa0cc21f2c43701d507460e8862a879f0bcc175816100810ce60f9801f054a116c0e68777096a021c0b6842c816702cc19c43cb892e0f2600084870c6d08ee0b983f081d71874075847f0475023e152808e86b3129c21e433d83ee10ba189c483040f081c24b42a98a1e15ec1ac8236840f173420985d6840317b424b41278552099c09384b6828f081c1008146855f0dec3d942a786f6126210ac2150c5507ce153826503e612d212cc001100108560008497082619c20e8c0010ce206a620f84968257000424b40c380021ef204bc18f018500be1438379019a10e40f783990f0a050c24c849d0e7e11d412c80970b0e161419e812b09ce155c01783cb00e2118c37a84ef09d21d942a7854506250336297870b04b21262065c17b0351032606480cb019a0aba064c21505b203240e843c787462162016c28f00aa) (ReplayFast.packedGroup 6 0xe9440942318522022a0e4c1c9011508960c283f68447136c29187230699088610684968433111c17541fb84660a5c13d84a5002e0b640fd806f042e099414c83ae842f122429385230a3e15ec1fd42138882022a106c0010b81072e111808a8373131c1db84d6836f05cc24e41b58a8e022a0d6c0350c4d06ae145815f074203e408d80530925064e009800900220bf20c7c513045505ce31d84130c6105763f9808a82a70dec31841518442022a0a6c28b011505161cc8828827b084410b4131873205042be40f184c203c41b982b904260baa078c2ed05e60aec0ec40e58432022a071c37d06c9038609e814509d5023e1be808e81ab05340ae40b9832a06ba027c3a702be02b408c804f01ea072c032408d898e13f2045c08d0c35005e2448297046614b426d82450a5e1c2c29184a504f6005c13384a9095604940458231070e0c9c07840b7800a03f205ac425098902ae1be83b306d21c841c7408d811a185439c84130c41028e11a8240812f132c17682eb02a60faa046c61b0c260eb430985f3000202342df80d103be186a046c6130c360004153405b86e21e12023c4cb0a8a0bc201ec133071d00d612f80470156028c2a88035007a02e407240358c7603441b0804b0c620ab401a834e808f011c1c1825f00b6012c046806501720544070408d80b6012412f81930c2603540c9817f038205d202dc0470706097c0718667016a025c02d825f008e0e0c33380e702c6019405b8612808f03441b7803d0172097c31d804700ca012c09882f50119011e06880470c860dbc243803d017202d437980d106c205cc024830b0c62154414082bc82e7064c12f81b70672184a023c2ad007a04c40cb8046826318ec068836f090e1d5a023c0470c25025e0728550808f02e405a825f0096011c04b855081cb025c309403d81a200f406b83f8807b00f4068819701af0b04318408d8eba18fa01ec08d04be00f406ac4170aa100f612f803c811b097c06b825f011a01240688361006a02ac06e841d0e6a06da068c0d106fe035206bc407008e184a06ac0d10f36034412f878f021e065a069c0d301a202f412f83810f1e064c0cb80d500ca04e4087836681ab012c0b180e481a7034405e84a307f1034631b86c303ce1a7a05bc20d016d01ce180870880c30124424403781aa00da02dc1810c2500de03980d1006e016c25180610302187c160861a81a300dc12f81730eda076415a825680c3018402d84a306460b042a4407380b60184068807301a614ac098841881a7016c01b817f083204c4312407381a2018402d810f073601cc01b80d30a9205fc30f40d38502016a068c07300b600dc20c81310302189402d80370302043c1cd82810c3d018605a80a300c101ce01b81ab04be105c039832302fe186a039c0370302186a030c25f0ea20dcc06e403780c2097c06880d300e6037401b818f01ae028c16640d78946016a039c03701a601cc12f804b035a11fa030c061006d034601b819300e606d201bc07301a600dc12f855503b20b7c12b406180e6034c068805b04be064c0c780d700c2012406e81b5817209343c3806480c30d840da81b901a60344039805b04be0a0403086a7016a089c128847e8373034c068807300b6097c37382270aaa0bc40c78447049a035c12841b581a601cc02d825f037215541788447049a012c0da80e4837301cc069803700b6097c0ec82df0172093c0d68837036b0db4202849081a713a406940d180e60ab415b878680e7016c2428073044a064c129825f05a606d405c80d103b206e41fe84f7044a064c0da807304a602d40c780ab064506d603982250326094c1b9818f04be06d417080a306450b8616982c100b50b4e03982250326094c1b9818f04be0b4c07281b5009611a4051854885a701cc112819304a6063c05a80bd059b02ac2a4425386e6097c267847701c1089612f82e3035e0356025844707fd01ce1c180d500b6097c03981d9044a0b8c05c82ad031e06b406e80d78156035a039c25300e6035412f82e9056e0f02129c07300b6121406a836d04be089c279872d088d035e087839b04a501ce12f82e700b612141b6807301ae1fe2129c0a300c101ce170825f04a501862a48323050214aa02dc25f032e0fd402d8061035d016e02d8061809610f202dc43d02c2018416683fd02ee0fd416984a7032e097c06384790f1e095414a82b7006a0c7c003817f00e611141df831b07e20db407380a900b61f641a485530c420e3417f83e786e21aa21c6c43708ca15a42b587230aba1c2c1f3838d08f612d42c743f1806a1bcc166431f832e097c3c78479056e00d412a80b5087a058403082cd07fa0fd4169831f00521c1c073431f863e0efc1f8455387ea0b4c35386c706e2154a2aac25f035e034c025847e8aa717b424a825f090a121c0cb878f0d8d14761be85528a07122410044f384c2089c17444e984260dca105c4e9041513c6265816505e113b6265872e894f096c0cb8854891700043db43e5881a0f92234c4470fc211a2215c5cb09310f16210819708850ebe0f5851082bb0574032439d876a135a1c4c4f100c90c560a983b907b50a061b8848a83ab08cc25381d504ce140c1c484f3075d08c614b848904661294296852f0a461c2c132823109561ccc39c842b064e100418a4231850208c2081c4890466)))) (q (q (ReplayFast.packedGroup 6 0x136c01083cf0032179434f8231017620ca010c60101ca09841168001004219840a682a9012e07c41454021854a116c0e6812703e60d64082836307de0752007c22d046e1bfc34185a5001e198401082230af5008611586a2801f003c11f86a3060609a40d4400f829a173411f800f0dfe024c191802102ae062a010c5cd047e08b411b8177029a0ff435183030352016413084ff0081003e1fe86a30bda06a4113826100c1001e3188277051209fc2f2866102ae0114054818b06460d0c02a80a1078e00240e48373027a17b2001c0c706f2001c354800307220e7c1d381ff0bca003c33883a10102090404c82890fd6161c28c823b0049003e1bc8003000e0e7c0ff80c70d46003c04080210481003e1bc86a900060e44003839f03fe0e9c2f2800f004b0c04326400f850e0a843f5870d0a9d000e0638241001e0204181800706f2000c06385b506da1aa42ff800f01020094338802b00ea198405581ff009e01140214075845a122404781a10d45013e1bc80070d52031c00185ff001e02040128671005617941d687390ef21a8c1fe84150bda10c4193860080870a3402782fb064602941af402b84ee0a2413f85e50cc2057c0458045057a04341914025850a150a007c0c7000617fc35480070b6a0de41d083b70a3a093c338810f0e420e3c0ff80b5052a090414280c88007031c2da8379000601d40404003818e090435184b10006031c2da800706f2003c071810f0336146c006877f0602180435383fd01b207fa001c0c7000e0904351800303fe008418080808043031c2da8379011a0034353400386da00841af800705f6009401580c704821a8c2da837907660e3c1b480e30266043c00080c70b6a0de40014021818e090400086a30b6a0de41b6800f06d202fc07180c10646043c014802100071cf435381b90102146c3bf860107fa0d6c00181b2801f031c2da800706f20edc1d98081060207fa003c6a9013a19c4007836d018e16d41bc86a3074a001c1a18241050a0034353835107a60f5426387af027603542a1864d017e038c17e810f008a06640e0866102ea05dc0214007818e16d41bc800700eb147408786a3048200340dc86a6800f027433885e5050e031c2da836d001e0da41bc86a3074a0204241873d0d4e0d441ea812f02d201f403a8213066e0c1c1208543027e193433080e3017e001c17e409d818e0db41bc85b5074202041d284830d461cf4353835109960c541ee83eb0a8a0e6c24b400f8d52031c1208379018e16d41db8081093e120c1dc83ab06da1a8c1d286830b4a0a1400681910d4e0844109866106a2001c007873b08da1114259858d0e160cc40fa400f8426127c241800f0966111439d846c801f0a1418c85910b1a1464385809d047a1794049834305c20c5a003c36d06f2031c12083a50632003c00381c7008a179405780fb06be09d40f0829502ee0cba0c8c49f090620341178723034103661b68319073e0ecc1c78369017e04cc1de800300ca0a441aa82fb063a0f541af80d903210c06258851b0efe180418083c50bd90eb61bd83a10a3618042c38519018e0eb412087b50132198437f84a70c990eb6144824087430dec1bc836d091a0e841db851d021e0eb41d7839f074a07fa1d7c48d00fe0f5c2018545084e130a1d6c42509e90e8606385b4873b09043d4439b87fa1004269438d837a104c0ff433d889e0cf21c3c1650fc50e16000848f0c4d0dce16f818103b90ab612881c30279033e00080ce83570ab40d54367873e14921aec39d010105660ac85e4869f012417e41a98c021c5c32640d3879e1792016c0ad0059030e11885e481031b74061823f0f5a0202061c1a90bbe034c0618642835306a4308865d01a21cfc069c6430002034c215434d874e1792069c1a90c22197432180d30002077c35541a98c8600040d4433982be179213ec5c502f609f219ac2610be907c614a82b100820b9412383c1016207c2115c22b09ce0cc61f1877e83e30e0c13084ac817f0df405f4097899607c404b41618ef2127c25a854b070a10a205cc483093e111421684b5052a011a02cc26101ca0a2c0b08373038602e4024805884f713bc13d409b86f2026a193c42309d904a609483b0863f132c1be839f07660f5c2a28365021e0ef214ec29f053a1442187c445044907c6020816703e10bfe068865085eb107423742e78026004400484570ab106ae29982e0811706ac045413d827a022a030c06101150b8e235808a85530aa404542e186ba022a0a7c14f01150336066808a85bf0ce404542d38a02022a0c5c18b011506460c8808a84d309a404542cd8892022a104c209011500ee01d808a857b0cc4045405180a2022a016c02d01150ab6187808a80f301e404542a78b06022a0f0c1e101150436086808a808b01140454291866a022a147c85b0115073e0e7808a85171a4c045428188c6022a13dc459011509ae3e4808a80b3016404541c18382022a107c20f0115076e0ed808a80ab015404541c7838e022a0f2c1e50115015e02b808a84af09ac0454253887e022a0bfc17f0115086e10d808a843b0874045421f843e022a128c28f0115093e1be836880a7014c04540bb816202ec12381d9101509362f6812b0c7d070e0e1808a83bb077404541818302022a122c64701a217ea120c1530b810846108808a846b) (q (ReplayFast.packedGroup 6 0x4ac20480ae8153097427840a7817a052a052c0c50d8502661138421010f02fc0d8407b8016021a00bc0170c7601be000819c80870bb4016c0ad0501005e31d86db00021a3c2d88017005a0b44030800b0bae010c3c280f1092e11740438655038203441b886a2808718ec01680610bae04d41a68383008619a40ac801709ba01f403d806f038e097c0d383fe80df195414b806e80f701f426e863b00c2175c0ac829501320f5403780a50152019403d80df0496039a037c63b045e002c03086db0d1e16c432a81d70242107c08140438c7601842eb8159069a010a02ac1130c75010e09a8054802f18ec36d80010d1e16c401680610016175c0ac834d070604d407c83d707ba0eac19480550cd208bc2528017019a0a6c05384970b221c8c29a85190a520b6416b82370532099403781eb0346010a066c63b007206f4069808f017611f436c40178db618ec01680610bae05641a681350706015433484a5045e0f5c1d583dd00160b44000868f0b620a5409c80170caa0334053810d092e164439181e90a6a14a42ca82d905ae0a64037804380861442066c13902b200e4054806500a601ec3f88116802f1b6c31d802d00c2175c0ac834d026a015433484a5045e002c34785b1047e005c0d4835305b2085c0fd8299028d0156066808d0232009407b8054805b19e419c80c30c760004070802d0bad03861a68383026a03820e3c2390c11036e31d800101b618220e1c0370a0619520adc0e502b5036606c83dc8383165430441bb87b2002423741b98006126a010c1230042009202ac0550a8106c6041847106aa05b2099c2d3026604c41408218835f0bac176820f0a8906ae0b3856e8353195434785b1094a075c25081d30206161c3c541498c1216540eb40af80fa020c166835d01a606f4057814881eb02bc07a4161816a05820cec19d0d4503d604680f504dd066e0298064833318c4064804f0c6e0dc41e4849a832314e4318416d805205b20c5c4870912034432d4181873e08d20bac06102a606da0b6c08300da034a0b4c09b017e0bc20b0c1c304d9057e188802481bb120c36d80dd092d038e0b9849681c303e4013802481bb104c35440d980120f6c237838b01c201da009c42108850026199839f00121dfc129838c8023013c06c4009873e0ccc12981bd03260024009801103fe031429f8548818b013c07140ab8942020a024c04100520d540ed8474805302b40558064800b001402481af0052039c06e8381018905762108197036104de04d80d4807b04dc01e415b84c204b4179415784b611420aac08309a9052e1be804f06d1046e029811a81f304d41a6835e819b02340e380cd01f209ca075c36b026e03aa03cc17700f20b7c0ca83888293072c0324143879a04fe12981b4827704ec239413d811e10bc06981f700ca0d5417a83dc82770fb404140ff81fe05a208ac1150bc9046e08d85e4822f045c2f2411982321792099c14b0bc9014e02985e480ab01542f2413182b61792097c1550bc904b60ab85e482470ea42f240f981f2179207ac0f50bc903de07b85e4823f12c41e0411d89621332086c4b1059503ee25882ce81e312c426840eb89620c22070c4b106190206262808081b312f404040d589820202069c4bf01010326261808081830eec04040bf891a020205dc425010102d61618080815f0b1404040ad85760202055c2b9010102a61638080814b0b2404040a1884e020204ec2b10101026e15b8080813312e4040409788aa0202047c44d0101020e20d808080ef12ec040406d8992020202bc48f011d01461438130809b127c25a404b801603aa022c00b072d00e61da80808067000c3c2402d80061262005c2830bca0a1413b82d104f2011401680390066013402580510492002a028c04501ee03d42b9806500aa070c1b9404b808a00e4029804b04d6055410d8115010603e41958812809b0134142805104721b92028c033005a0b4413c82830bca0a1413b8249008a00e4299826b0016204c07a8057055a0192019c2d104f20a0c2f28285008a09dc000831b06420724153810d01ea15cc02a8373009a04f4101402d850617941688279050a01b404b804500a209dc0d5857300aa047415e83c705c600b41478257006500b6022805104ee06ac2b98055023a0af409686e50132077401681c300ed02662b98181009a06ec354409785a209e414282830492072403685e5074e0e4413b804500a206ac2b986db01320604026809701360aaa04cc14300aa07940ee843104a607f437286a906ee0d2c2078466812f15dc3544051815a02942b9403380a2057419d4031806200cc24585a081271e2412181ed01c1023612885e4810f127c24182a1003e161c2c881610955007e15085350a3214843be82d90dfe0e5c123875500de021c00f812303da05b4208408b8542127c241877d03c6117c296407d898e020203ac001094a08bc407406184e2000e1bd800280b3000424f84810341013e1db808080871294296857b05b20b5c25584e7028e0e4c219402b806e195401586a30292140c020c22709960e1a015c08101e2123426486d90aee1a8a012c11f0bc9008602b85e4801f0e8c2f240078c621dfc00185cd06da001c00784e30b0200942ca8020804b05940ab80d28043000c2e6860104c20db43bf800f09c6160428787230a46) (ReplayFast.packedGroup 6 0x125a023c3990e81002609a8629011a002201ec2d5012500e60018015000a01bc01c873d0077121c24480d10c9900e62068790805b0eac0a2401d811a04d4004401b802a000c0028579033e171c02583750ce1005e1f486708013002400b4015802a00142fa800100a90056001800504b20642008c0cf092d002609780648007002400880a50006002400880bf000a006c1268227003a011c27882f100c6025c06483d1017e089c23780c9009e00e400a813f042616a404a830510090076004801b049a004411380050132121400a849b04c2026408780c50b69006e05a80048007000c008802902ce002405681d9000a02fc00d8099002a0d54242853a8037004404d8005016a0932001c01b002200a405f8009000606ac13b80770072013c056809b052a001400e80af049a0d5402e81cb027e16a405987cc803b004404d800501aa02b40ec8029017e0d5423781cb027e012404a401b802200a405f80090006030c0d540038022026c02787e7001202b40ec800500361cf41268003002a126a00dc2dd04c2026c02787e700ee00a40b3873d007a093200ac3fd0802021a004c01d018e004405f8015003609340a8802d0012032404b8545026e01ea004c011017e00a40b3835507b206ec004813a805b00140278605090e0abc300401b8036001200ac01d005a00ec00880bf002a026c0648005082a016c31f815300e9016e20a8003052500ee002801d009e0f2401d4015800a10540638011017e016c03e80c900fe151403d81510cb200541be83050d8d01fe25080a080fb031c05f80c100720a0403d854507a214dc32c8097036a04fc109880480f7098c178405b800a105400880bf015a00a4140816700b619641aa805d000606ec03ac753010501761aa803900ee072c09f880480b7122401dc415037100b6002807f003b007400880bf00b600b42ee803b0cb5016e05f85f70b7a00ee12e8165007500b600e802d0b86001400880bf041a105409b804f0a0900b60088005005a016c02e807b0c4e01d431f407b80ba059420a80bf070601ec06483d7026e196404784d880f7059405f80c1009e0a04178825d052619441b8864c80eb0544054405d82ca0174313825d02d2087c3a2843c80bb05ec14483e480b7105404d80cf0c4e1cf4149865906da016a016c011000a02fc061805d035e0974016405d85a2026c067873d01d1016e05683eb00b900760088005003a183c2ee816500fa01d41c180bf0f4e016c250807a80b7016c0c083d680b7013c02d407b8176034a03ac641052a027413e850f0f4e136c12380b10296016e1f386c8807b054405f82ef015a00f4014401d802202fc002801d0bea16f40068165070609340a8805d00ce016c06483d7011e0d9a02dc011017e019c06080390a4a016c129813c80cf0e94283405d82ca02fc05680b700510076002807d002210542b2801d04b202fc31f80ab0331005606483d7074a0e7c25080bb0029007620a8489017e0b4414a809d015a00a4140806702ce029c144822d04fa17142878515094a01d426d852309ca1c04133826502021d5412382a301da04940b8805d030e082c28580cb037e007403d40b786aa02dc02780d8814f18fc0558355039604fc0dd80390f9901f611f802c807b0d540e5813f037600e404a403b82d20a040608136805b004419c80c3017e00f4131803b005a0bca01ec01106720382015c25d026500460ba80050022009e2e081e70b990046008802b004e001439e824d007a029c1a0403d80fa087418586f9007a03340aa832d04a6065c1ae88048023001405e8383004e00143ff824d01b6013c062801107a6043c1ae819281b709341858747010610841f940d5815e0932066c083084211c205ec07d0ffe093205bc1630a7902d6067873c80cb023407a816100c902be3f3873c81170854002407b886a0f82025c4870912091201ec0830411009e025807b0b7a0014013807d00fe0932013c04b004e01ec2de800500fe093401e87bb0c0901fe00187a880f70014025807b0bee029c302848700ab015424b407b8e72015620986008097001402a81d10096009a037c20d0e79012e02581750bb9012e20a804b049a01f401e83ca8097012c1ce4055800a105402a403d809e052c1be83d300220b9c1cf803d07ae01fc07f4011811e004202dc08f0182050a013c05b004e16f403085f480b7009c002841504b217040a9849c804f001401580270e7a0932013c38301f204d41a6815900fa141c1eb80e1004e0bec0608039011a02dc08b4055892e00ae1e480a7019d006e00685f4802f03d40b0819b0049001631d806f002e1a8c00280550c7601842eb805b01a1005e02a84df0c11001632a80050bae000c00d40058caa015403d80050996140a002c6550c761b6c02a81490b621a3c03d801700560534334803f07220e0c168873104c2039417883dd07ae070c1aa8351075604e4032810503f21644002851905f60d1c11d407b8db618ec00b828900021a3c2d88679092e007c03d808b0b0e11840fa40a584b602940728168814b026c12d87e10a89015606d80550c7601842eb80d10002077c35140558caa02bc33c80db00aa0264351810f05820292057c63b000202bc03e8200815f015435180af01aa034c027808305821b0a057c68f0b621b6c06d819f08ba07ec334863b016a))) (q (q (ReplayFast.packedGroup 5 0x410e816505e200742e2804104ee0e141c1864d003614fc17f401b80020a542658067093e0d8418f801b100a15ec1298026802b000401b838509960e0c0b280670c6205cc24a802906e218dc18f87cd04a60052014c00509960074130814f0b8a00dc3138233000208740b282f1052a010413b83850706019c24f83df01ae18dc18f87cd04a6006c2bd80278fd60e441eb8139067a03ea00dc5230e4612040938267096e03b4077833e802b108c1044011800a05d4013400d8efe0002004c0dd0001000e3ef80eb06c9000600180010c6205cc3c84001800200243de8002801300240018005001a004412c85c1082a1ce43a586270c6e026c3cc4011801a001420a8221001a001420a800904ba0042006c003000a005401c816b003600140018009001a17d401b80cf06ea18c2006c001001a0934014802d86ea1802014c001073201b40a785c50df200b40c740158012000c0028039002a01b4126806f049a003409680c30bea0a2c09a802900420d5c0298474807300e4110800902560cd201cc009000a104c2e682610c0100560618039002a03942de4039802a04b4021402d84c2108403c805f02d9006e32080050036000a015c0c300550076061815a80370fa4354401585d60bcc09880288013000c004806106f206da004c0150006001400485dd03160dd43544009803600540018005007200ec20985cd082610041fe824d043a002401681ad050e05041268083043a067c2ce803d086210d421d846d06921a0c02385870b0a14d42ab818d1046007416d40478732122424c836f050e20c415f850909c213e42a680470ab605141d8812910460a7c3934047850e20c41e18141073214d427d818d10460b6c0c480690212041c04480f2807b0a1c02880470b0e161429a8557031a208c00ec29503de0074288402d809e00041438399049a1004041841307fa08fc116802d086210d421d83e308da01141a4850f0a2e138c24c84db0aae14c42c0836f0062208c4188683007900b611f824d0106067c02880470af6161c2c284db0a6a155c018818d052a0a7400ec08100e200b2004c401049a067c00e859d035a18b40fd80090c52048c00782cd0f990076209840107fa012c1f1804f043a020c025843108da0d2421d84350016000411f822d00920114418850f0a2e138c26d85570a6200c4411873f0d06040c00e803d89c214342a6803d0451012e025804f80021cfc24c80d10221012e005821d00921e2c257801d872200743304049847e002c000857b0b0e136c28c80310dfe01140bb817d02f20124341809e8093020c2298085014606140aa834f036500ee3c885cd0076) (ReplayFast.packedGroup 4 0x54000800f001a16f4072825b032e04cc08f840b02ba0f140ab802302fe009c22382e50ab20954048811a801f030c00a8001005604b412e8037026a09ec08f815105d20acc22382b500a6009408a800f0f2603f42258183039d000e00a8001000a0e1400183750b49000e0008385040e000400680c305a2005400180e9007217da001c135025a005400080190036000c30786c904c2004a00dc135025a005400085f5066a18dc009c01d06fe047c1de83248007005400c800500060fa434f4003825a030c09a8021002a00041bf815f0722003c001803f0326006c12682cd0bf2004c1308195064900e600e845d023d009e091800f0129005600a800d800a10540064015802a006e002806b000100560008015090601540024015803600441268009002a009c0008483000a00ec1858073084200a401c82a1045a068426d8723040a0c3c026403b8002009c1c1849f000a00a401c82a1045a06940d04039800200141a2864c8053000424180e2804f09dc143815901c1005600280150429006e00880d106c209341858073084210e200ac24d001200440008005099609840a785c5008209dc10e8037002a0e5400d8421004e068426d872300ae073405c830b0449009e00281e70c99006e00284010e7200141ef84cb04c2053c01b8015072a)) (q (ReplayFast.packedGroup 3 0x1e12001c01500020014001800905ee0be433780dd002218b4005825900b217f4116804e801300240008005002604ac03082590826003c189401380020044004803509be17d2007c23f002a013c300400d802a05bc0004009800a1bbc0008483000a2004001800900020034014800f0bf617dc2cb800b03ea007c2c3400f801a00040018175062600a40048015000a005c00a8001001607d42bd858709b600c400f804e801b000c00084830052125c0048005086e0934218841307c618040048001002a047410484450ce2193424182a1008a162402640038006000400a8483000a0dd43414003800200cc03980030186) (ReplayFast.packedGroup 2 0x1c00a80010906001400180dd005e0a1c0a0839906261dcc1ba85850aae003400480d110021802004c001002a0014004848306ea1932004c00101ba000c0858014800f022c008800700520014000801504b200dc241802c800f022c00a8001038a00540008483000a0dd400086a9000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h100 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1191,(R u60 Z2649 60),(R Z3987 u100 100)⟩,⟨(R u71 Z370 71),Z1510,(R (R u57 Z2929 57) u58 58),Z4078⟩,⟨Z653,Z1724,Z3501,Z653⟩,⟨Z902,Z2256,Z3876,Z902⟩⟩,⟨⟨(R u65 Z63 65),Z1223,Z2680,(R (R Z4011 u22 22) u114 114)⟩,⟨Z467,Z1560,(R u57 Z3110 57),(R Z4107 u100 100)⟩,⟨(R u7 Z707 7),(R u101 Z1901 101),Z3579,(R u7 Z707 7)⟩,⟨Z977,Z2359,Z3905,Z977⟩⟩,⟨⟨Z153,(R Z1362 u28 28),Z2795,(R (R Z4032 u90 90) u126 126)⟩,⟨Z538,Z1592,(R (R Z3260 u123 123) u125 125),Z4140⟩,⟨Z774,(R u101 (R u71 Z1988 71) 101),Z3668,Z774⟩,⟨Z1050,Z2435,(R Z3942 u90 90),Z1050⟩⟩,⟨⟨(R u71 Z321 71),Z1437,Z2872,(R Z4053 u100 100)⟩,⟨Z595,Z1636,Z3331,(R Z4160 u126 126)⟩,⟨Z801,Z2170,Z3780,Z801⟩,⟨Z1125,(R u57 Z2493 57),Z3963,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1205 u22 22),(R u60 Z2655 60),(R Z3993 u114 114)⟩,⟨(R u1 Z392 1),Z1519,(R u60 (R u57 Z3003 57) 60),Z4087⟩,⟨Z678,(R (R Z1761 u100 100) u114 114),Z3512,Z678⟩,⟨Z922,(R u37 Z2291 37),Z3880,Z922⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R u37 Z2703 37),(R Z4018 u90 90)⟩,⟨(R u106 Z479 106),Z1569,(R (R Z3180 u58 58) u64 64),(R (R Z4112 u100 100) u126 126)⟩,⟨(R u7 Z723 7),(R u101 Z1932 101),Z3596,(R u7 Z723 7)⟩,⟨(R Z996 u28 28),(R u106 Z2373 106),Z3918,(R Z996 u28 28)⟩⟩,⟨⟨Z181,(R Z1366 u28 28),Z2832,Z4036⟩,⟨Z550,Z1598,Z3299,(R Z4145 u126 126)⟩,⟨Z785,Z2011,Z3699,Z785⟩,⟨Z1058,(R Z2459 u64 64),Z3946,Z1058⟩⟩,⟨⟨(R u7 Z337 7),Z1472,Z2896,(R Z4059 u114 114)⟩,⟨Z599,Z1653,Z3382,(R Z4167 u126 126)⟩,⟨Z805,(R (R Z2219 u105 105) u123 123),Z3826,Z805⟩,⟨Z1129,(R Z2565 u58 58),Z3973,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1212,Z2660,Z3998⟩,⟨(R u65 Z424 65),Z1540,(R u57 Z3013 57),(R Z4092 u114 114)⟩,⟨Z693,Z1833,Z3564,Z693⟩,⟨Z947,Z2329,Z3886,Z947⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1244 57),Z2753,(R (R Z4022 u90 90) u100 100)⟩,⟨Z493,Z1583,Z3211,Z4119⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),Z3616,(R u71 Z739 71)⟩,⟨Z1018,Z2408,(R Z3927 u114 114),Z1018⟩⟩,⟨⟨Z285,(R (R Z1389 u89 89) u123 123),Z2837,Z4042⟩,⟨Z574,Z1606,(R (R Z3312 u124 124) u126 126),Z4149⟩,⟨Z791,Z2051,Z3755,Z791⟩,⟨Z1103,Z2470,Z3950,Z1103⟩⟩,⟨⟨(R u7 Z344 7),(R Z1497 u125 125),Z2910,(R Z4067 u100 100)⟩,⟨(R Z621 u5 5),Z1657,Z3388,(R Z621 u5 5)⟩,⟨(R u1 Z823 1),(R u60 Z2231 60),Z3833,(R u1 Z823 1)⟩,⟨(R u7 Z1141 7),Z2626,Z3979,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1219,(R u60 Z2664 60),(R Z4004 u22 22)⟩,⟨Z452,Z1556,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z4102⟩,⟨Z701,(R u101 Z1891 101),Z3570,Z701⟩,⟨Z956,Z2345,Z3900,Z956⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1311 u28 28) u58 58),Z2767,(R Z4027 u90 90)⟩,⟨Z525,Z1588,Z3247,Z4125⟩,⟨(R u71 Z751 71),Z1958,Z3632,(R u71 Z751 71)⟩,⟨Z1022,Z2415,Z3938,Z1022⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1393 u89 89) u123 123),Z2850,Z4046⟩,⟨Z583,(R (R Z1629 u28 28) u64 64),Z3321,(R Z4154 u114 114)⟩,⟨Z797,(R Z2060 u100 100),Z3763,Z797⟩,⟨Z1121,Z2485,Z3955,Z1121⟩⟩,⟨⟨(R u71 Z366 71),Z1501,(R u57 Z2922 57),(R Z4073 u114 114)⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),Z3449,Z635⟩,⟨Z873,(R u60 Z2242 60),Z3868,Z873⟩,⟨(R u71 Z1172 71),(R (R Z2644 u113 113) u123 123),Z3983,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1199,Z2651,Z3989⟩,⟨Z386,Z1512,(R u60 (R u57 Z3000 57) 60),(R Z4079 u100 100)⟩,⟨Z656,Z1728,Z3505,Z656⟩,⟨(R (R Z914 u90 90) u114 114),(R u106 Z2262 106),Z3877,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1224,(R (R (R Z2694 u100 100) u114 114) u124 124),(R (R Z4015 u22 22) u126 126)⟩,⟨(R u106 Z470 106),Z1564,(R u57 Z3111 57),(R (R Z4108 u100 100) u114 114)⟩,⟨(R u7 Z710 7),(R u101 (R Z1904 u69 69) 101),Z3589,(R u7 Z710 7)⟩,⟨Z983,(R u106 Z2362 106),Z3906,Z983⟩⟩,⟨⟨Z154,(R Z1363 u28 28),(R (R Z2800 u114 114) u126 126),(R Z4033 u90 90)⟩,⟨Z540,Z1594,(R Z3262 u123 123),(R Z4141 u114 114)⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),Z3670,Z777⟩,⟨Z1051,Z2439,Z3943,Z1051⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1444 u90 90) u124 124),Z2878,Z4055⟩,⟨Z596,Z1641,Z3333,Z4161⟩,⟨Z802,Z2177,Z3816,Z802⟩,⟨Z1126,Z2554,Z3965,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1206 u22 22),(R u60 Z2656 60),Z3994⟩,⟨(R u1 Z398 1),Z1528,(R u57 Z3010 57),Z4088⟩,⟨Z682,(R Z1813 u100 100),Z3524,Z682⟩,⟨Z940,(R u101 Z2304 101),Z3881,Z940⟩⟩,⟨⟨(R u65 Z71 65),Z1228,(R u37 Z2710 37),(R Z4019 u90 90)⟩,⟨(R u106 Z481 106),Z1580,(R (R Z3181 u58 58) u64 64),(R Z4113 u100 100)⟩,⟨(R u7 Z725 7),(R u101 Z1933 101),Z3613,(R u7 Z725 7)⟩,⟨Z1000,Z2382,Z3923,Z1000⟩⟩,⟨⟨Z184,Z1373,Z2833,Z4037⟩,⟨Z553,Z1603,Z3300,Z4146⟩,⟨Z787,Z2028,Z3746,Z787⟩,⟨Z1064,(R Z2461 u64 64),Z3947,Z1064⟩⟩,⟨⟨(R u7 Z339 7),Z1487,Z2907,(R Z4063 u126 126)⟩,⟨Z602,Z1654,Z3384,Z602⟩,⟨Z811,(R (R Z2220 u105 105) u123 123),Z3827,Z811⟩,⟨(R u7 Z1132 7),(R Z2567 u58 58),(R Z3974 u114 114),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1213,(R u60 Z2661 60),(R (R Z3999 u22 22) u90 90)⟩,⟨Z440,(R (R Z1551 u90 90) u126 126),(R u57 Z3015 57),Z4096⟩,⟨Z697,(R u37 Z1875 37),Z3566,Z697⟩,⟨Z948,Z2332,Z3895,Z948⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1248 57),Z2755,(R Z4023 u90 90)⟩,⟨Z503,Z1584,(R Z3232 u64 64),(R Z4120 u114 114)⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),Z3618,(R u71 Z742 71)⟩,⟨Z1019,Z2409,(R Z3928 u114 114),Z1019⟩⟩,⟨⟨Z287,(R (R Z1390 u89 89) u123 123),Z2839,Z4043⟩,⟨Z577,Z1608,(R (R Z3313 u124 124) u126 126),(R Z4151 u126 126)⟩,⟨Z794,Z2053,Z3756,Z794⟩,⟨Z1107,Z2482,Z3952,Z1107⟩⟩,⟨⟨Z360,(R (R Z1498 u89 89) u125 125),Z2911,Z4069⟩,⟨(R Z625 u5 5),Z1658,Z3397,(R Z625 u5 5)⟩,⟨(R u65 Z840 65),(R u60 Z2233 60),Z3854,(R u65 Z840 65)⟩,⟨(R u7 Z1145 7),(R (R Z2641 u113 113) u123 123),(R Z3980 u22 22),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,(R u60 Z2665 60),(R (R Z4005 u22 22) u100 100)⟩,⟨Z454,Z1557,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),(R Z4103 u100 100)⟩,⟨Z702,(R u101 Z1892 101),Z3572,Z702⟩,⟨Z958,Z2349,(R Z3902 u22 22),Z958⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1312 u28 28) u58 58),Z2770,(R (R Z4028 u90 90) u114 114)⟩,⟨Z526,Z1589,Z3257,(R Z4129 u126 126)⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),Z3663,Z758⟩,⟨Z1023,Z2418,Z3939,Z1023⟩⟩,⟨⟨(R Z298 u69 69),Z1425,Z2856,(R Z4048 u126 126)⟩,⟨Z584,(R (R Z1632 u28 28) u64 64),Z3322,(R (R Z4156 u114 114) u126 126)⟩,⟨Z798,(R Z2086 u42 42),Z3764,Z798⟩,⟨Z1122,Z2486,Z3956,Z1122⟩⟩,⟨⟨(R u71 Z367 71),Z1504,(R u57 Z2923 57),Z4074⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),Z3458,(R Z647 u69 69)⟩,⟨Z879,(R u60 Z2243 60),Z3873,Z879⟩,⟨(R u71 Z1175 71),(R (R Z2646 u113 113) u123 123),Z3984,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1200,(R u60 Z2652 60),Z3991⟩,⟨Z387,Z1513,(R u60 (R u57 Z3001 57) 60),(R Z4080 u100 100)⟩,⟨Z661,(R Z1734 u42 42),Z3508,Z661⟩,⟨Z917,(R u37 Z2278 37),Z3878,Z917⟩⟩,⟨⟨(R u65 Z65 65),Z1225,(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z4016 u22 22)⟩,⟨(R u106 Z473 106),Z1566,(R u57 Z3112 57),(R Z4109 u100 100)⟩,⟨(R u7 Z716 7),(R u37 Z1906 37),Z3591,(R u7 Z716 7)⟩,⟨(R Z992 u28 28),(R u106 Z2366 106),(R Z3915 u100 100),(R Z992 u28 28)⟩⟩,⟨⟨Z161,(R Z1364 u28 28),Z2806,Z4034⟩,⟨Z545,Z1595,(R (R Z3263 u123 123) u125 125),Z4142⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),Z3689,Z778⟩,⟨Z1053,Z2448,Z3944,Z1053⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1469,(R Z2880 u64 64),Z4057⟩,⟨Z597,Z1642,Z3335,(R Z4163 u126 126)⟩,⟨Z803,(R (R Z2217 u105 105) u123 123),Z3823,Z803⟩,⟨Z1127,(R Z2562 u58 58),(R Z3968 u100 100),Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1209,(R u60 Z2658 60),Z3995⟩,⟨(R u65 Z415 65),Z1529,(R u57 Z3011 57),Z4089⟩,⟨Z683,(R Z1814 u100 100),Z3545,Z683⟩,⟨Z943,(R u101 Z2311 101),Z3882,Z943⟩⟩,⟨⟨Z87,(R u57 Z1239 57),(R u37 Z2716 37),(R Z4020 u90 90)⟩,⟨(R u106 Z484 106),Z1581,(R Z3183 u58 58),Z4117⟩,⟨(R u71 Z733 71),(R u101 Z1934 101),Z3614,(R u71 Z733 71)⟩,⟨Z1002,Z2388,Z3924,Z1002⟩⟩,⟨⟨(R Z189 u100 100),Z1384,Z2834,(R Z4038 u100 100)⟩,⟨Z559,Z1604,Z3310,(R Z4147 u114 114)⟩,⟨Z788,Z2032,Z3752,Z788⟩,⟨Z1067,Z2463,(R Z3948 u100 100),Z1067⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1495 u89 89) u125 125),Z2908,Z4064⟩,⟨Z605,Z1655,Z3385,Z605⟩,⟨(R u1 Z814 1),Z2223,Z3830,(R u1 Z814 1)⟩,⟨(R u7 Z1135 7),Z2594,Z3975,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1215,(R u60 Z2662 60),(R Z4000 u22 22)⟩,⟨Z443,Z1553,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),(R Z4100 u126 126)⟩,⟨Z699,(R u37 (R Z1888 u5 5) 37),Z3568,Z699⟩,⟨Z950,Z2339,Z3896,Z950⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1251 57),Z2758,(R Z4024 u90 90)⟩,⟨Z522,Z1585,(R Z3233 u64 64),(R Z4121 u114 114)⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),Z3619,(R u71 Z745 71)⟩,⟨Z1020,Z2411,Z3932,Z1020⟩⟩,⟨⟨Z290,(R (R Z1391 u89 89) u123 123),Z2841,(R Z4044 u114 114)⟩,⟨Z579,Z1614,Z3317,Z4152⟩,⟨Z795,Z2057,Z3759,Z795⟩,⟨Z1109,Z2483,Z3953,Z1109⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1499 u89 89) u125 125),(R u57 Z2919 57),Z4071⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),Z3412,Z628⟩,⟨(R (R Z859 u89 89) u113 113),(R u60 Z2240 60),Z3861,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1163 71),(R (R Z2642 u113 113) u123 123),(R Z3981 u90 90),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1221,Z2666,(R Z4007 u22 22)⟩,⟨Z457,Z1558,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R Z4104 u100 100)⟩,⟨Z703,(R u101 Z1898 101),Z3574,Z703⟩,⟨Z961,(R Z2351 u42 42),(R Z3903 u90 90),Z961⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),(R Z2776 u22 22),(R Z4029 u90 90)⟩,⟨Z529,Z1590,(R (R Z3258 u123 123) u125 125),Z4130⟩,⟨Z768,(R u37 (R u7 Z1973 7) 37),Z3665,Z768⟩,⟨Z1038,Z2432,Z3940,Z1038⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1426,Z2859,Z4049⟩,⟨Z593,Z1633,Z3324,(R Z4157 u114 114)⟩,⟨Z799,(R u122 (R u106 Z2159 106) 122),Z3776,Z799⟩,⟨Z1123,Z2487,(R Z3958 u126 126),Z1123⟩⟩,⟨⟨(R u71 Z368 71),Z1506,(R u57 Z2925 57),Z4075⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1698 65) 101),Z3469,(R Z651 u69 69)⟩,⟨Z884,(R u106 Z2250 106),Z3874,Z884⟩,⟨Z1182,Z2647,Z3985,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1202,Z2654,Z3992⟩,⟨(R u1 Z389 1),Z1516,(R u60 (R u57 Z3002 57) 60),Z4082⟩,⟨Z676,(R u106 Z1756 106),Z3509,Z676⟩,⟨Z919,(R u37 Z2285 37),Z3879,Z919⟩⟩,⟨⟨(R u65 Z68 65),Z1226,Z2700,(R Z4017 u90 90)⟩,⟨Z477,Z1568,(R u57 Z3118 57),(R Z4110 u100 100)⟩,⟨(R u7 Z720 7),(R u37 Z1913 37),Z3593,(R u7 Z720 7)⟩,⟨(R Z994 u28 28),(R u106 Z2368 106),(R Z3916 u100 100),(R Z994 u28 28)⟩⟩,⟨⟨Z179,(R Z1365 u28 28),Z2811,Z4035⟩,⟨Z546,Z1597,Z3298,Z4143⟩,⟨Z780,(R u101 (R u71 Z2000 71) 101),Z3690,Z780⟩,⟨Z1054,(R Z2458 u64 64),Z3945,Z1054⟩⟩,⟨⟨Z334,Z1470,(R Z2885 u64 64),Z4058⟩,⟨Z598,Z1647,Z3339,Z4164⟩,⟨Z804,(R Z2218 u105 105),Z3824,Z804⟩,⟨Z1128,(R Z2563 u58 58),Z3972,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1210,Z2659,(R Z3997 u126 126)⟩,⟨(R u65 Z418 65),Z1534,(R u57 Z3012 57),(R Z4091 u114 114)⟩,⟨Z685,Z1829,Z3563,Z685⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3883,Z945⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1242 57),(R (R Z2748 u113 113) u125 125),(R Z4021 u90 90)⟩,⟨(R Z487 u90 90),Z1582,(R (R Z3184 u58 58) u64 64),Z4118⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z3615,(R u71 Z736 71)⟩,⟨Z1017,Z2404,Z3925,Z1017⟩⟩,⟨⟨Z284,(R Z1388 u89 89),Z2836,Z4040⟩,⟨(R Z571 u28 28),Z1605,(R (R Z3311 u124 124) u126 126),Z4148⟩,⟨Z790,Z2034,Z3754,Z790⟩,⟨(R Z1075 u69 69),Z2465,Z3949,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1496 u89 89) u125 125),Z2909,Z4065⟩,⟨Z609,Z1656,Z3386,Z609⟩,⟨(R u1 Z817 1),(R u60 Z2229 60),Z3831,(R u1 Z817 1)⟩,⟨(R u7 Z1137 7),Z2601,(R Z3978 u126 126),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨Z35,Z1217,Z2663,(R Z4002 u22 22)⟩,⟨Z446,Z1554,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4101⟩,⟨Z700,(R u101 Z1890 101),Z3569,Z700⟩,⟨Z952,Z2343,Z3899,Z952⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1310 u28 28) u58 58),Z2764,(R Z4026 u90 90)⟩,⟨Z523,Z1586,(R Z3234 u64 64),Z4123⟩,⟨(R u71 Z749 71),Z1957,Z3620,(R u71 Z749 71)⟩,⟨Z1021,Z2414,(R Z3936 u126 126),Z1021⟩⟩,⟨⟨Z293,(R Z1392 u123 123),Z2843,Z4045⟩,⟨Z581,(R (R Z1628 u28 28) u64 64),Z3319,(R Z4153 u114 114)⟩,⟨Z796,(R Z2058 u100 100),Z3762,Z796⟩,⟨Z1115,Z2484,(R Z3954 u114 114),Z1115⟩⟩,⟨⟨(R u71 Z365 71),Z1500,(R u57 Z2920 57),Z4072⟩,⟨Z631,(R u37 (R u1 Z1677 1) 37),Z3439,Z631⟩,⟨Z864,Z2241,Z3866,Z864⟩,⟨(R u71 Z1169 71),(R Z2643 u113 113),Z3982,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1222,(R u60 Z2667 60),(R Z4009 u22 22)⟩,⟨(R Z462 u42 42),Z1559,(R u57 Z3106 57),(R Z4106 u100 100)⟩,⟨Z704,(R u101 Z1899 101),Z3575,Z704⟩,⟨Z970,(R u106 Z2356 106),(R Z3904 u90 90),Z970⟩⟩,⟨⟨Z152,Z1341,Z2783,(R Z4030 u90 90)⟩,⟨Z535,Z1591,(R (R Z3259 u123 123) u125 125),Z4131⟩,⟨Z770,(R u37 (R u7 Z1974 7) 37),Z3666,Z770⟩,⟨(R (R Z1046 u5 5) u22 22),Z2434,(R Z3941 u22 22),(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨(R u71 Z320 71),Z1428,Z2860,Z4050⟩,⟨Z594,Z1634,Z3325,Z4158⟩,⟨Z800,(R u106 (R Z2165 u105 105) 106),Z3778,Z800⟩,⟨Z1124,(R u57 Z2490 57),Z3959,Z1124⟩⟩,⟨⟨(R u71 Z369 71),Z1507,(R u57 Z2927 57),(R Z4077 u126 126)⟩,⟨Z652,Z1712,Z3500,Z652⟩,⟨Z891,(R u106 Z2253 106),Z3875,Z891⟩,⟨Z1187,Z2648,Z3986,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
