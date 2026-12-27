import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2459738 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 12885549120) (lf 286727) (lf 286727)) (lf 3825655833) (lf 139103053766869) (lf 1711436586065690716)) (node (node (lf 2214797335) (lf 131956697071716) (lf 2214797335) (lf 2214797335)) (lf 140200686117051) (lf 13134550210374361710628) (lf 3277079)) (node (lf 123708011454609) (lf 5436416069) (lf 62129722662957) (lf 3424613)) (node (lf 3288719399) (lf 1761491) (lf 132507192107185) (lf 14227767320))) (node (node (node (lf 94568470151309) (lf 16107044931) (lf 94568470151309) (lf 94568470151309)) (lf 35738222026797) (lf 9298167940976408625308) (lf 14093884496544902529118)) (node (lf 85835946946058649289785356) (lf 9371806279240076607646) (lf 135805726941383) (lf 3244331)) (node (lf 15503581351) (lf 1925325) (lf 132507057823917) (lf 3457393)) (node (lf 1450033) (lf 1108007568553951382) (lf 811091) (lf 116558702215196))) (node (node (node (lf 5436088337) (lf 14362992726) (lf 5436088337) (lf 5436088337)) (lf 103916399599773) (lf 9371950412022486253726) (lf 141304359002305)) (node (lf 6375612447) (lf 869299194305052832) (lf 132506789404901) (lf 3473729)) (node (lf 32438747504683) (lf 14832738501) (lf 69826572574827) (lf 3441021)) (node (lf 11879686289) (lf 1794139) (lf 8523800679) (lf 117659287601196))) (node (node (node (lf 115459056910484) (lf 126458065109076) (lf 115459056910484) (lf 115459056910484)) (lf 35738356244511) (lf 9445746397716005126304) (lf 3252619)) (node (lf 1318945) (lf 117111747322053) (lf 16040960235) (lf 3391829)) (node (lf 59927477723173) (lf 62127843385361) (lf 9372026984762365821102) (lf 14362001415)) (node (lf 1343636) (lf 68725718605909) (lf 8389615707) (lf 131953610063926)))) (node (node (node (node (lf 73735) (lf 123158187999296) (lf 73735) (lf 73735)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 1711436585126035516)) (node (node (lf 1270064574955225115) (lf 138553901154406) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 140200686117039) (lf 1062977070778040516) (lf 3195163)) (node (lf 1351717) (lf 936859236700815496) (lf 68726792429645) (lf 3408231)) (node (lf 4228243495) (lf 12544200348022960848916) (lf 141303419347121) (lf 15435874328))) (node (node (node (lf 647199) (lf 13893173320) (lf 647199) (lf 647199)) (lf 68723570860077) (lf 69825364451415) (lf 14093884494345342271550)) (node (lf 85837127663781805736230924) (lf 35738356228129) (lf 9076843046387410583718) (lf 3408183)) (node (lf 11208532105) (lf 128657491869900) (lf 139104127590605) (lf 3252619)) (node (lf 35737416605713) (lf 5839167561) (lf 2056439) (lf 126454307012636))) (node (node (node (lf 11879456905) (lf 15302516836) (lf 11879456905) (lf 11879456905)) (lf 12953559197) (lf 53332555735073) (lf 141304224686305)) (node (lf 6375596055) (lf 1153027620096835744) (lf 16175145191) (lf 3227973)) (node (lf 102816082665643) (lf 8707854109071898083468) (lf 69826438291503) (lf 3359103)) (node (lf 132503030833297) (lf 6376087579) (lf 7986667575) (lf 131952938975276))) (node (node (node (lf 1745045) (lf 123159664394326) (lf 1745045) (lf 1745045)) (lf 69823350956087) (lf 6913040483) (lf 3350935)) (node (lf 35736342732817) (lf 116561924391109) (lf 16040943843) (lf 3178845)) (node (lf 103915728511147) (lf 132506252353741) (lf 62129856946225) (lf 16107044871)) (node (lf 93694038668630720082395158) (lf 53332555702301) (lf 8523833403) (lf 109963645616186)))) (node (node (node (node (lf 9740205138888510980100) (lf 138551351017536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 138001528627387) (lf 139103322218653) (lf 141304224522429)) (node (node (lf 12550643867) (lf 139654889193596) (lf 12550643867) (lf 12550643867)) (lf 140200551866551) (lf 1062977070777794724) (lf 3178785)) (node (lf 15369347237) (lf 647245) (lf 132507057873125) (lf 3309933)) (node (lf 12819243183) (lf 117112082825364) (lf 9445818464107209818288) (lf 94568469331996))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 68723839311901) (lf 123710025195679) (lf 9445881521099734106334)) (node (lf 88521223348365) (lf 11806208975238779568160) (lf 62129454243941) (lf 3359035)) (node (lf 11879620745) (lf 5436448781) (lf 9298240007368016167116) (lf 3449251)) (node (lf 11216124826914795126800) (lf 712777) (lf 2056403) (lf 100067101294636))) (node (node (node (lf 14027202705) (lf 16107823216) (lf 14027202705) (lf 14027202705)) (lf 12684992669) (lf 141302345490641) (lf 1157564759124345056)) (node (lf 12819112095) (lf 1613893) (lf 15638241481) (lf 3244363)) (node (lf 128655344124075) (lf 778319) (lf 132507192090799) (lf 3473791)) (node (lf 132504104607889) (lf 14832853203) (lf 16577781975) (lf 109963377180726))) (node (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 69823216705591) (lf 6913024035) (lf 3547567)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 9224444023324234498218) (lf 3244383)) (node (lf 6936768500368374268044) (lf 132505178546321) (lf 13577312605488510992464) (lf 11543085080)) (node (lf 93696104730988573316399126) (lf 68725718556701) (lf 16980598971) (lf 123157785346106)))) (node (node (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (lf 1126004373065261210) (lf 8265136760400524181660) (lf 1153060609606779068)) (node (lf 981886983952629915) (lf 140200551833759) (lf 108203214782563847118798886) (lf 3227943)) (node (lf 56628540203047) (lf 876635) (lf 130307900350637) (lf 3342703)) (node (lf 16040452267) (lf 6376054807) (lf 974947) (lf 10469531676))) (node (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (lf 139101174472891) (lf 140202699612375) (lf 9445881518900173848766)) (node (lf 1302559) (lf 106115691421873) (lf 7047274569) (lf 3350935)) (node (lf 127554490237064) (lf 14027432133) (lf 9298226494919463764140) (lf 3219847)) (node (lf 12953460911) (lf 696345) (lf 1040503) (lf 109962706092076))) (node (node (node (lf 1728661) (lf 17047347326) (lf 1728661) (lf 1728661)) (lf 9298023808194401632412) (lf 123709890896033) (lf 1157563658807279808)) (node (lf 14966579355) (lf 55531042086981) (lf 7315742763) (lf 3440973)) (node (lf 33538393350181) (lf 1827023) (lf 140203773485287) (lf 10469212167)) (node (lf 12684927125) (lf 16846151899) (lf 206716105719864) (lf 117659958689846))) (node (node (node (lf 14429905047) (lf 131956428636256) (lf 14429905047) (lf 14429905047)) (lf 69823216672799) (lf 128658297356515) (lf 3244303)) (node (lf 123708011454623) (lf 126457663258823) (lf 62129722712109) (lf 3342687)) (node (lf 8707709974640019669132) (lf 14430150867) (lf 13577312604388730732592) (lf 548888)) (node (lf 135252682399894) (lf 105181121531399715324264476) (lf 16846250171) (lf 138550948364346))))) (node (node (node (node (node (lf 1161964990027055108) (lf 13893107776) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 4362543129) (lf 121510733455517) (lf 1711436586065690684)) (node (node (lf 84626873552489231146975240) (lf 138553766936676) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115691372719) (lf 13134568226422339960868) (lf 3293463)) (node (lf 864779649745649808) (lf 114912455614661) (lf 68727060930637) (lf 3457381)) (node (lf 7449485359) (lf 1794259) (lf 132507192074417) (lf 14362001432))) (node (node (node (lf 112160656195725) (lf 16912449603) (lf 112160656195725) (lf 112160656195725)) (lf 35738222026781) (lf 1826911) (lf 14093884496544902529086)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 9076870068535266394310) (lf 3522861)) (node (lf 15503646887) (lf 1794255) (lf 139104396091597) (lf 3482023)) (node (lf 35737416622125) (lf 1108003719927611542) (lf 811059) (lf 117658213859356))) (node (node (node (lf 9731940489) (lf 15033172047) (lf 9731940489) (lf 9731940489)) (lf 139100906021037) (lf 1843297) (lf 141304358904033)) (node (lf 2080595991) (lf 1153027620231151792) (lf 128108608659657) (lf 3522881)) (node (lf 32438613270563) (lf 15906480325) (lf 69826572574823) (lf 3473789)) (node (lf 16174686381) (lf 6376104027) (lf 8523800663) (lf 123156845821996))) (node (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 69823350956091) (lf 1153045214564843680) (lf 3285391)) (node (lf 35736342749213) (lf 125907840344261) (lf 15906726115) (lf 3424597)) (node (lf 90673421238059478307651620) (lf 101553310987325458780586000) (lf 9372022478413690945710) (lf 15033171975)) (node (lf 12617810068) (lf 51133398294557) (lf 8389615675) (lf 138550679928886)))) (node (node (node (node (lf 188423) (lf 125357211287616) (lf 188423) (lf 188423)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 139105067180253)) (node (node (lf 1270064576834289691) (lf 139653412798566) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 140200686117023) (lf 1062977070778040484) (lf 3277083)) (node (lf 55528357404707) (lf 8560226109437932765320) (lf 68726792429613) (lf 3424615)) (node (lf 7449468967) (lf 117112149942421) (lf 9445818464107210014928) (lf 16107044888))) (node (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 141304358985967)) (node (lf 103914654638235) (lf 35738356162593) (lf 9076870068535266164902) (lf 3424567)) (node (lf 15637733541) (lf 1679437) (lf 139104127590573) (lf 3375481)) (node (lf 62126769446957) (lf 712789) (lf 2023651) (lf 131951865233436))) (node (node (node (lf 14026940553) (lf 15435874383) (lf 14026940553) (lf 14026940553)) (lf 16980123837) (lf 123710025212113) (lf 141304224686273)) (node (lf 6375858207) (lf 565315) (lf 15638257865) (lf 3227975)) (node (lf 129205167038635) (lf 1695823) (lf 110620845065368920025317422) (lf 3383707)) (node (lf 12953460881) (lf 6107586587) (lf 17114783975) (lf 138550008840236))) (node (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 69823350956079) (lf 7181475939) (lf 3416479)) (node (lf 53330676293661) (lf 125358017413317) (lf 16846282987) (lf 3244381)) (node (lf 130304007577771) (lf 132505178579089) (lf 62129856913457) (lf 16912449543)) (node (lf 93696104730989123407855654) (lf 68725987057693) (lf 17114833147) (lf 13893058618)))) (node (node (node (node (lf 13490069641) (lf 139650862661696) (lf 13490069641) (lf 13490069641)) (lf 105015911211163) (lf 139103053717709) (lf 139104127525053)) (node (lf 120409073885339) (lf 140200551866543) (lf 1892455) (lf 3277089)) (node (lf 1876133) (lf 745549) (lf 139104396091627) (lf 3211631)) (node (lf 16040468655) (lf 990909030104334484) (lf 9445818464106941382832) (lf 100066027552796))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 68723570745373) (lf 140202833862871) (lf 9445881521099734106302)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 7047274597) (lf 3391803)) (node (lf 96768164659336) (lf 6241755205) (lf 9298240007368016167084) (lf 3473785)) (node (lf 11879702701) (lf 712729) (lf 1859795) (lf 102266124582956))) (node (node (node (lf 7674638256168252833928) (lf 16912449615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980091053) (lf 123710025113761) (lf 1157564759124345024)) (node (lf 14966595743) (lf 55530505183301) (lf 16175145161) (lf 3260747)) (node (lf 1417261) (lf 909391) (lf 140203907735783) (lf 3506559)) (node (lf 3959873587) (lf 16846135515) (lf 16577781943) (lf 12214460470))) (node (node (node (lf 10256777031044749778950) (lf 139652339056726) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 69823216705583) (lf 15504023779) (lf 3178761)) (node (lf 87046201075363972919787536) (lf 98530627489893313900199942) (lf 1941613) (lf 3277151)) (node (lf 8707709976289488486564) (lf 132506252353681) (lf 13577312605488510992432) (lf 12214255640)) (node (lf 105015642742935) (lf 68725718491165) (lf 17114816747) (lf 125356808634426)))) (node (node (node (node (lf 42334217805837) (lf 15033172035) (lf 42334217805837) (lf 42334217805837)) (lf 1126003273486385306) (lf 9298167940976811344028) (lf 1139548160517701820)) (node (lf 1286173) (lf 7084410014100092207262) (lf 108203214755541699262988326) (lf 3309863)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 139104127639725) (lf 3375473)) (node (lf 12819226791) (lf 103367511432038389123694614) (lf 974899) (lf 109961632350236))) (node (node (node (lf 113261375897744) (lf 14227767375) (lf 113261375897744) (lf 113261375897744)) (lf 12685107373) (lf 140202699579551) (lf 9408965512754617893054)) (node (lf 2214846491) (lf 106115691421857) (lf 7584161893) (lf 3375425)) (node (lf 127555161342088) (lf 14832771277) (lf 9298240007367613317292) (lf 3375485)) (node (lf 16174686383) (lf 794697) (lf 974951) (lf 11543371820))) (node (node (node (lf 1269911) (lf 117661971955796) (lf 1269911) (lf 1269911)) (lf 1564735) (lf 1153045214564942032) (lf 3162371)) (node (lf 12819095703) (lf 55531042021381) (lf 7449960547) (lf 3490125)) (node (lf 26941055082509) (lf 1958095) (lf 140203773485231) (lf 11543085063)) (node (lf 12617810068) (lf 14967070875) (lf 2056315) (lf 123157516910646))) (node (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 106115691405495) (lf 1876069) (lf 3260687)) (node (lf 106113677893777) (lf 126458200178887) (lf 68726792478821) (lf 3514795)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 132507192107241) (lf 13422362648)) (node (lf 135252212498582) (lf 123709890978005) (lf 16846119099) (lf 139650460008506))))) (node (node (node (node (node (lf 4630618117) (lf 116561118134336) (lf 4630618117) (lf 4630618117)) (lf 1405158271937331224) (lf 139103053766813) (lf 1711436586065559612)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372703) (lf 130307766132963) (lf 3522841)) (node (lf 2617548835) (lf 110514274869385) (lf 68727060930605) (lf 3539301)) (node (lf 3154468903) (lf 1744981) (lf 141303419347177) (lf 15033171992))) (node (node (node (lf 112161730035853) (lf 17046683715) (lf 112161730035853) (lf 112161730035853)) (lf 68723839311931) (lf 69825498701911) (lf 14093884496544902398014)) (node (lf 85837127663781805736280076) (lf 35738356260921) (lf 9076870068535266394278) (lf 3178801)) (node (lf 126456052433063) (lf 1925327) (lf 139104396091565) (lf 3359091)) (node (lf 62125695688749) (lf 1108007568553853078) (lf 679987) (lf 123155772080156))) (node (node (node (lf 10805715085) (lf 15034081376) (lf 10805715085) (lf 10805715085)) (lf 139100906021021) (lf 6510338141) (lf 141304358904001)) (node (lf 4228112411) (lf 1153027620231151776) (lf 15638257893) (lf 3547567)) (node (lf 58827831877675) (lf 13758931085) (lf 62129856897071) (lf 3506557)) (node (lf 106114751766673) (lf 8255152219) (lf 8523800631) (lf 125355869110316))) (node (node (node (lf 46731190509573) (lf 138552693194836) (lf 46731190509573) (lf 46731190509573)) (lf 35738356211759) (lf 1153045214430625952) (lf 3318163)) (node (lf 35736342749209) (lf 125908377215173) (lf 16846266603) (lf 3490135)) (node (lf 90673421238059478307602444) (lf 123709085556937) (lf 1974385) (lf 15301640199)) (node (lf 1499191) (lf 68725718605853) (lf 8523833451) (lf 139650191573046)))) (node (node (node (node (lf 319495) (lf 126456722931776) (lf 319495) (lf 319495)) (lf 94905178124558541550600218) (lf 139103322218701) (lf 139105067180221)) (node (node (lf 10671595675) (lf 138554572243056) (lf 10671595675) (lf 10671595675)) (lf 105015911309487) (lf 1044961022799544484) (lf 3326235)) (node (lf 55528357404677) (lf 1044949476249747592) (lf 68726792233005) (lf 3457383)) (node (lf 7449600047) (lf 120960574963908) (lf 9445818464107210014896) (lf 16912449560))) (node (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738221912093) (lf 123710025195735) (lf 141304358887615)) (node (lf 121506572230797) (lf 96716463925156082222497824) (lf 9076870067985174806694) (lf 3522871)) (node (lf 11879637129) (lf 5436448837) (lf 130307497500845) (lf 3408249)) (node (lf 62125695672337) (lf 5839167513) (lf 2023635) (lf 138548935098396))) (node (node (node (lf 11879587985) (lf 15436734566) (lf 11879587985) (lf 11879587985)) (lf 106115557073053) (lf 141302345490653) (lf 141304224555201)) (node (lf 10805829787) (lf 581699) (lf 132506789388489) (lf 3342663)) (node (lf 102266259734699) (lf 663631) (lf 132507192090855) (lf 3408255)) (node (lf 16174817457) (lf 104576584825608357357961242) (lf 17114783959) (lf 139649520484396))) (node (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 69823350956063) (lf 6778806307) (lf 3449251)) (node (lf 35736342700049) (lf 125358554316997) (lf 16040943787) (lf 3277149)) (node (lf 130304812916909) (lf 132506252353737) (lf 62129856716849) (lf 17046683655)) (node (lf 93696104730989123407855638) (lf 68725718556749) (lf 16980599019) (lf 116560715481146)))) (node (node (node (node (lf 13422952585) (lf 1695811) (lf 13422952585) (lf 13422952585)) (lf 855787295844155546) (lf 121510330736797) (lf 1153060609606910172)) (node (lf 120409073901723) (lf 140200551866527) (lf 61029942616103) (lf 3162407)) (node (lf 15369347237) (lf 745551) (lf 132507057873069) (lf 3285391)) (node (lf 11745452199) (lf 120960574849172) (lf 9445818463007429755056) (lf 102265050841116))) (node (node (node (lf 1433759) (lf 131954818023496) (lf 1433759) (lf 1433759)) (lf 12953559227) (lf 123710025162911) (lf 9445881521099733975230)) (node (lf 8117414157133615939732) (lf 11806208975238511067168) (lf 57731273498697) (lf 3440955)) (node (lf 127555161342116) (lf 7315628109) (lf 8855504637150434525356) (lf 3539321)) (node (lf 106114751783085) (lf 794709) (lf 137455464104146) (lf 105564659515436))) (node (node (node (lf 1237141) (lf 16913129596) (lf 1237141) (lf 1237141)) (lf 16980091037) (lf 141302345490593) (lf 1157564759124213952)) (node (lf 10671579287) (lf 55531042054213) (lf 1925227) (lf 3293515)) (node (lf 26941055131685) (lf 1712335) (lf 132507192058031) (lf 3539327)) (node (lf 3691405347) (lf 14832853147) (lf 16577650871) (lf 13893025846))) (node (node (node (lf 12282224791) (lf 125359358771296) (lf 12282224791) (lf 12282224791)) (lf 69823216705567) (lf 15772459235) (lf 3162383)) (node (lf 106113677910173) (lf 127008023060679) (lf 62129722712165) (lf 3293535)) (node (lf 8707655931444491223180) (lf 1728595) (lf 13577312605488510795824) (lf 12482723864)) (node (lf 104465886920854) (lf 105180088500219139439820828) (lf 17114816731) (lf 126456320278586)))) (node (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 1126004372998013082) (lf 9298167940976811278492) (lf 1153060608667254972)) (node (lf 51129505521691) (lf 9371810785588751483038) (lf 108203214782563847118569510) (lf 3326247)) (node (lf 10847144907794593103878) (lf 1695949) (lf 139104396091621) (lf 3408241)) (node (lf 16040452263) (lf 1108007568553951430) (lf 1007715) (lf 10469629980))) (node (node (node (lf 1187857) (lf 14228774996) (lf 1187857) (lf 1187857)) (lf 12685107357) (lf 8265145767599913156766) (lf 141304359002353)) (node (lf 2214846487) (lf 141300197744829) (lf 7047258185) (lf 3408193)) (node (lf 127555161325704) (lf 15906513101) (lf 1957999) (lf 3391869)) (node (lf 132504104607919) (lf 794649) (lf 974935) (lf 13892943916))) (node (node (node (lf 1728663) (lf 123159530176596) (lf 1728663) (lf 1728663)) (lf 35738356244535) (lf 1013431976714698912) (lf 3195139)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 7449960491) (lf 3244369)) (node (lf 59926672416805) (lf 1712209) (lf 140203773452463) (lf 1695751)) (node (lf 1540260) (lf 9224371956933029675162) (lf 8523849851) (lf 125356540198966))) (node (node (node (lf 117659959279767) (lf 139653010145376) (lf 117659959279767) (lf 117659959279767)) (lf 106115691405487) (lf 13134568226422340206660) (lf 3293455)) (node (lf 123705863938193) (lf 1646665) (lf 68726792478765) (lf 3375461)) (node (lf 1433647) (lf 1745107) (lf 141303419363565) (lf 647192)) (node (lf 35737953558553) (lf 139103322218715) (lf 2072701) (lf 12885450816))))) (node (node (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 1531963) (lf 123709890928845) (lf 14020088513050138345532)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117047) (lf 130307497435301) (lf 3162395)) (node (lf 2886000675) (lf 1044949476249747652) (lf 62129722466349) (lf 3359079)) (node (lf 7449468971) (lf 6241820741) (lf 132507057856721) (lf 15301640216))) (node (node (node (lf 647185) (lf 13422420040) (lf 647185) (lf 647185)) (lf 33539064438813) (lf 69825498701855) (lf 14093884496544365527102)) (node (lf 85837127663780156267462668) (lf 35738356228145) (lf 8781695141208057757862) (lf 3359031)) (node (lf 11879637157) (lf 1925339) (lf 132507057627309) (lf 3424627)) (node (lf 62126769446959) (lf 9076798001593970114710) (lf 13651140118577370775602) (lf 125354795368476))) (node (node (node (lf 10805715081) (lf 15301640271) (lf 10805715081) (lf 10805715081)) (lf 12953559213) (lf 6510321697) (lf 141304358772929)) (node (lf 6375596059) (lf 1153027620231053472) (lf 132506789404873) (lf 3178821)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 69826572574767) (lf 3539325)) (node (lf 132504104607917) (lf 6241869851) (lf 7986798647) (lf 126455380754476))) (node (node (node (lf 1286293) (lf 139652204838996) (lf 1286293) (lf 1286293)) (lf 35738356211743) (lf 1859683) (lf 3326211)) (node (lf 35736342732825) (lf 125908377247941) (lf 15906726059) (lf 3539291)) (node (lf 97318390292645) (lf 132505178579145) (lf 62129856946281) (lf 15435874311)) (node (lf 34638441930791) (lf 68725987057741) (lf 8523833435) (lf 105565599039546)))) (node (node (node (node (lf 581639) (lf 131954281152576) (lf 581639) (lf 581639)) (lf 105016045559979) (lf 123709890863261) (lf 141304224653501)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 1062975421309026468) (lf 3522845)) (node (lf 1417381) (lf 1044949476249731208) (lf 110016382146554406048989228) (lf 3457387)) (node (lf 11879702699) (lf 120960574963860) (lf 8892402629997261095088) (lf 17046683672))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 68723839311917) (lf 140202833862875) (lf 140203773386943)) (node (lf 121508719730843) (lf 11806208975238779568176) (lf 1908841) (lf 3178809)) (node (lf 15637733513) (lf 6241787981) (lf 139104127393965) (lf 3424633)) (node (lf 62126769446929) (lf 794711) (lf 2056419) (lf 139648446742556))) (node (node (node (lf 14027071633) (lf 16107044943) (lf 14027071633) (lf 14027071633)) (lf 139101174472877) (lf 123710025212065) (lf 141303419248833)) (node (lf 10805829783) (lf 811075) (lf 16175145189) (lf 3195211)) (node (lf 128654538801323) (lf 647239) (lf 140203907735787) (lf 3441023)) (node (lf 16174686353) (lf 14967087323) (lf 17114783927) (lf 105565330604086))) (node (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 34638576148511) (lf 7181492323) (lf 3482023)) (node (lf 53330676293657) (lf 1630279) (lf 15772442795) (lf 3211615)) (node (lf 130304812884133) (lf 123709085524113) (lf 62129722695729) (lf 10469212184)) (node (lf 93696104730989123407757334) (lf 51132995575837) (lf 16980599003) (lf 117660227125306)))) (node (node (node (node (lf 24740957921293) (lf 14227767363) (lf 24740957921293) (lf 24740957921293)) (lf 1126004373065261226) (lf 139103053717661) (lf 1153060609606910140)) (node (lf 14698373275) (lf 140200551833775) (lf 108203214782563847118798918) (lf 3211559)) (node (lf 1368103) (lf 876623) (lf 139104127639781) (lf 3309935)) (node (lf 12819226795) (lf 1761367) (lf 1007735) (lf 105563585773596))) (node (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 106115557187741) (lf 140202833862815) (lf 9445881521099197104318)) (node (lf 8117414155484147122316) (lf 11806208974138999439392) (lf 7584161895) (lf 3522875)) (node (lf 1044931881714614408) (lf 100344827939109294114897932) (lf 9298240007368015970476) (lf 3187075)) (node (lf 132503030849709) (lf 696393) (lf 2023543) (lf 11543273516))) (node (node (node (lf 1269909) (lf 17046683727) (lf 1269909) (lf 1269909)) (lf 139100905906333) (lf 141302345474257) (lf 1157564758318907584)) (node (lf 12819095707) (lf 55530236715013) (lf 7449976939) (lf 3342667)) (node (lf 59926672416811) (lf 1695943) (lf 140203907735727) (lf 196615)) (node (lf 3959840803) (lf 14967070931) (lf 860217) (lf 116560447045686))) (node (node (node (lf 14429708439) (lf 126458870415456) (lf 14429708439) (lf 14429708439)) (lf 69823216672815) (lf 15772475619) (lf 3211535)) (node (lf 123705863954589) (lf 117661570236615) (lf 68727060930667) (lf 3318163)) (node (lf 8707709976289488486540) (lf 5839167571) (lf 13577312605488242360368) (lf 12885426200)) (node (lf 135252682399910) (lf 105181121517887267174711324) (lf 17114816699) (lf 131953878499386)))) (node (node (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 1548349) (lf 9298154428528259072156) (lf 2089087)) (node (lf 51129237069845) (lf 9371810785588483047582) (lf 131407143526599) (lf 3195179)) (node (lf 12282355879) (lf 1794253) (lf 132507057823949) (lf 3441009)) (node (lf 16040583343) (lf 999917328870719638) (lf 1007667) (lf 13892812828))) (node (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 16980091067) (lf 9371954918371161129118) (lf 141304359002337)) (node (lf 4228128799) (lf 141300197728433) (lf 7584161865) (lf 3440961)) (node (lf 1400875) (lf 14027432077) (lf 62129856929895) (lf 3416479)) (node (lf 12953460909) (lf 598041) (lf 974903) (lf 116559775957036))) (node (node (node (lf 1728667) (lf 125358553464916) (lf 1728667) (lf 1728667)) (lf 35738356244527) (lf 1153045214564941984) (lf 3227907)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 109412288176133265261609002) (lf 3342673)) (node (lf 59927477755949) (lf 62127843418129) (lf 8855513644349823500462) (lf 14227767303)) (node (lf 1540244) (lf 1810525) (lf 8389615723) (lf 126456051843126))) (node (node (node (lf 1677910037) (lf 126459138850916) (lf 1677910037) (lf 1677910037)) (lf 106115691405471) (lf 13134568226422340206628) (lf 3326223)) (node (lf 123708011454621) (lf 4899528773) (lf 68727060930661) (lf 3391845)) (node (lf 3288719403) (lf 14698602707) (lf 132507192107217) (lf 1695768)) (node (lf 4362543159) (lf 123709890977949) (lf 68726792364093) (lf 109964048269376))))))
set_option maxRecDepth 524288 in
private def p2459738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c0f04a47844628fa522c07903f5290e08481e0948316fc3f246d18da20c6a51fc0e7056128f6234847c947716ec4454a3989a2122a376c4c509151b4e12d81a10581198e376831b0cc61b4a51bc01f02f5280e2d88a02946b06540a848c18b5e11d4460861482f3090c0a58178946711cc2e882f5098612a2517c1ab0a0a28ba4d8c5e304e217144d886029463131409a4a2f8bc609743018a2d91c20aba515c625135e1812514c47f0b3a180a50cc4011431289e13d8218944b08d40ee4a2381a6013401d4a2185ce0e3250fc069072528661bd839293b7092c4ed49f988e60b94261848c91cb23943cd83bf0edd23964fc89f311c928462a785130b1523963d284af0f3e239450b87a305ea174450c87ab06da0c1c50e8a110652153423b84a294230b845084a1d885a0dfc1ce4a198ba20bd425784bb0f4e28645084a1b87020e7250cc37911fa0b941c6844b060d285e1d9876e942b09a415748fb91f61ac2509c37b071923963d284af0f3e1ea425b84b30f561e9c1b688e50f460bec1d5830705ca1e82472c7a5096e1eac25987a7095e1e7c4728a118f42283e1dc876e941b1a9c39d4a0b837600ea472c37905ca0e344728a098a22281e23a848893f327e44f987a4932b17ac4ca49f993f21762502c4d30b29280e170838c9403092c30c49ff83a206f401d49fd86e200ea4fdc523065127e64fb87af0b6e16ec2de87a90f4610cc3b783bf07721e6c3d082f511f927de2dc85d893eb01340c9803a93e70ef43b749f188d211fa4f7c2fb09960bda4f6c5dd0c0527ae2708561033e066410b462981b20f6c21f46278c52165c31349e98bd208224f3c59b0b3e18924f2c8630c9221724f1c5570376164a371c7310dc527862e2827103d925ae324896a932707fc4c949df80ae077a4eec5d503f1276e320892a93b30bd41d349d78ede27443b849d58226273a4e9c6cf0635274608789cf80ce078a4e6c2551371272e11087f8939321ec11787c2938f0a4c14a803a938b10cc2e686349387105c4e0c379071d09fe13e827e937f03344d5c219043603444d549bd852207e24ddc5b3071d26e603381de936f096c15949b5933a0bb24d9c5ed0bde0ca24d8c625135f246439d493985120a2c01d470792721c1a4d6c27b03f126ae0cb803a935311cc24449a7822a14ac24549a589e6163a4d1c51d0915268622d846501a6040a4cfc10f038604f24cec343068218524cdc10f12b126662f58614932f172c4cac5530c6519be38185d90cde1cca4c9c25d055926462fb821c931f0bd42e883a2931b232415b498b8bba142c30149898d860ada4c3c5ab091526160fc89838b5208624c0c7230e8525fe172848c92fb11a4259848092f70a1c2e7863292f3091c0ee427f84fe00ea4bbc19101a200ea455c35506ae0c32347c6710d1d1bfe45586fe92eb06e401d49738e3a25c639f86fe92df0a0410c496d849607724b5c5250c2d1a0e1bd838e8ccb1994341496985ca123a4b3c2310c1119ae23484810dfe19ac396895292cb17341d048ed897623b24b1c8c9056919b6336872f0bb123b615a86c38d8623b42ec496185ea12a2344c7390d11257e034894a92bb06fc08781328d3f1ce434f495b80d2078a4acc25303b9255e08787c492ab24543c04953896617624a8c4b70bb1253e41e803a929b0db4232494b86fa0182380c7310e01252631f8808928f092c4a2c11303b9250e49f883692831ddc49fc24b122924f60e6858c927707342c949398e961c6a49bc2710c4924d6016831b0cee1ce43674933864e1072498c2d1072124be205838e925b105c30c492b8bd6185a494c1131061249e47082b691a7234c157492586f20e8a491c73d0e39248648c871a923f044c48ec06903c124062f8823f03be015c10c474992021d22385c7310e15246e12581de8d5b19c435649198e961d2248bc21f122b01a40ef49138e621d3a488c4ef08f1243e2f885b4921b1cc4397490b88e61314252490988461882483c3790741241630781dc8d571cc43554903824607dc25484ab08ee067c2b049018e961aea47fc06704b123f61bc839c8e4b169c302872511f71d2c39d48f986fa0e3a47bc3f10c0923d60e9825d03d923ce03581e2905b1dec1d9882c91e30e041d3467f89e60f7c3044669805a19a433f48ef81f2040401d48ed8ce21cd2475c2090c06055c15748e98a42045424548e782a205da472c3fb080e0ca2471c2b111c31af439ec73f0e79237e08981e091bb0dcc23048db870616d246cc3dd00b60e9a46bc4790b6923563a5870691a707ac468c6bb0d4f1d2c35348cd82262332467c05503f5233626781cf027a012c2ca48cb8562232639787310d7d1986001802d0cba1ce433b465f8006198432f48c78e461c0a462c6710d85230e200841306511b8639f86e091830ff42068328917f00bc018829a841f065c107814c917b092c30b48bb864e107a45cc113091522de2f18602916b0c6c36b8667800619a433348b3843e0772458c603115f1764456c73d11571cfc39646a5838616320d8c02d036219d439b86a49153043c0bd48a7848e229608781dc842709041098176914703f407b803a91431324091813a8a8b04642a28498913f0ebc1de8782913b1f7c25b87e091370b941c648998406225e0ff8772912b224c43f84b71101224e25d84b3110d) (q (ReplayFast.packedGroup 6 0x185213ccb5704f12d661b4846093f7149429789fa96af147429489fb90a20ca213cc881109227ea13bc27904ee19da4d9c77f13652d5611180eb05612d4e12582550f2d2d46320864d10f925264a48812969f2d34447864910f92d3631f863d10f12d2e12982550f212d26072826105612d1e4218649109d2cc6295861a819317a40648b30968b02fc060862496870d4c1a88620968317a413985470c452cfe29e84a4967b098c3124b3b84c62c6a59cc28513fd2cde12d82c0966b108c599c5430b82188227ac4f508d611fa598c2750c4910861718420965f0b8c2618488965b24842b94b2b8bda145c30d4b2984c6291a593c2550c312c9616482c5050a06d2591c26b04da19e2590c4e10abd2c7e07780e70f492c763ea832892e725cc2b94b1b8bd22c4a58cc4a3095206742b04b178326157a58ac53d0ae51d262f48263055e1d24589c5c10a86188a588c46909352c3e1ae857894df29bc1d34b0d8f7a27ec3e44b0b90060ca2584c02d0e2e10aa583c10903b92c1617a84a3160716cc1ce4b019232188a330c1410cc12bfe57d879104421e5257ec48d09160d0c1744afb844608b43d94af98b8a07aa57bc5cb0ab2128a57ac5b1071d2bce0d384f712692ac62ee872b0e6a1cb448c88c50e7a2a2c15882af0c0a03041e182dd007e19a437c4a9b8ab211dc27849ef908a0ef43bf4903920621124e9c829077621124c8c7db077a1dca4b7c89f10d20ecc3c24903875e2102416c7d1077e1dca39fc78f0e730efc41c47378bf6025c21683dc8e6320b41d883bf0f051ca63938785077e20ba393c3bd07761dea391c39f0742174417c472188ea16d2387c291132104be09781f68e1b0d1c1a183928df7025c10c46f78bee25ba37ac6090c060f941f985df0da1129e25385ab09551b9e2e989028d730d5c4f742fb86ae0bea17bc35705ed0be61ab82f885e70d3c16682f28d3b1ae434e468d8d721a3218dc6f7063500b637b802c8dcb1bdc37a46998e521a62365c7290d951b1639c89d280071ce400146758e6e19d234ac7370d291a1e39b86868d471b1435145a78e62169a359c73f0d6519f637d867c8db71bec37244df8e46137a36cc7230e411b56391870c8b4f1c9c2d344df8e1e137a1e6c6e707990cde36c83368cfb1b6c19b431b8daa0c6a016c67d005919d633a802c8cf319e40164a6b953e2ac2517c00b14d523be32788ee8d9f0d4c36749eb86b627aa4dfc22f145d254e01b89be8b8f16ec4a945458b8e1512547c4d3151d28462e58a9a82f3146c0bc49f18c7a28424f0c4b313e1152e0e989e08237003408d411d801a047216fc2cb05bd10ae1a9854a85bb0d44215401185960b72004c00900210bce00782f286c70d341b14073801601ca54bc35b152d1976148865c93eb0d6c4fa4a2386b2288a2afc35b0abd10fe1ac843e8ac30d6c2b0444186b2110221ec3590879158e1ad856295270664549462986b218a2578c36f00752bbe1438645058d2bb62a18aeb88d21262574c43308bd25de2e882f5094519ee33d802c922714f431d465d8b9e17dc31d40038cba000a3a5c6b30e7e1d32397c72f1226188a35bc6c50d6d1ac63a586b0809b01344bb4ae78b5e1292572c5a308fd2b8e03c81f895c310cc1b6845a836f07240db803a8d9f0c6c2a586cf0e721c4a56fc9190e552b76211839c95b70eac1dc878295b3175403d81f895af0f4c1e7863495ab0904569c5f90296085a568c54f0c652b3e2ee89f7115a1802566c52109212b2e2fc84e7042d2b2632285530b191a4601686750e6e1a42563c52102221242562c5590c650e961ac835508c50e7e1cf85ad07492b0e2ee86048e2b174417a83a48cf71c5433d4a418b722902560c3b5157f0ee43c24abd8b7a16fc3ec40b3803a02ca55dc5270b212ae626385530b252ade04d841e91df113c08088ef1272155c31b4aa585de2a9255acaa703ed2ace08f81f69563164c2ca834709c20ca2557c53d0c452ab61e883cf07392aae0918a330f0d28ee2dc8a3a95530d0419d8306921314f44844aa7850a0a0c01d4aa585a20c1a551c5b10c6125d60e5897489d7173c31b863506b613ac0fb81230abd2a8614b8299007518e61b784628c6f18e42d4863691770c8445d4a9f86b60d542c94a9d8a1614144404a9b824215742524a9988e6128a210c4cd0911106e210831f08352a1e2398a86952f11cc23a8562952b17542da4a9389da053a548c09101692a3e0e78a8d802604ea545c5dd0c49196e39b865b00051b2639486c895131cbc398871e950f172c2a984a2950b16a429186149507011c00a4a8187020e8253fc5e314fb0fac30246d78dae0c6a53dc069072129e6270859294ef08ec0f14a7589e6186a539c06b071d29c611288b694df16cc2564a6d8e0611fa468c23d03b90ab60fe825d03a60ab446881c494d701bc3304a3d85aa28f24c0c603124615e20e2c0710b9207b20dac1c5036a00ea381c9810e0529a627f860294cf01a44334a6584ba291a461c5eb10b217b452d8867118626cc2d88a2094c717ac42c85ed14b6219c46185b10d0b01a41c746718ce21a1233bc677005900862ca81cf00412986234849694bf095452ec06b03bd296e2f58a5987721e3a52bc05503c129561b3859494a7048c0fb4a51867a0cec30e4a4f80aa077a526c11503c5292e260848a9493) (ReplayFast.packedGroup 6 0x180a57cc27115f124ce190893285d316cc1bd848f0916134417449738a8625ca64ac593067a1632649c70113c132462d7863495a317cc5684c8f839a0b22646c5110915322e2fd80930431313613e8218980309a43ee46918a3e14445b140f18d2203c259fc117167d2f86293851516c52f7e200861497b7173c5f04af18bee17cc2fa8c868a770d5c1ad84a68a6714cc190853a921306bc5ef424d8ba224220dac24d036917261a98bda873717241cd43a5874a2bc232dc2cb0cb52df642b8b7c96ff1e745bf4a7f845629fa5e5c5bf17952f8614c8be0947b149c60044b5896a28f2614c5c51851301e2e78c4c97eb17345fa4a4b88e6292a597c473165d108628f84208e6f0e0439b4b0d93f62c324a9c02f12a529162ea8a4497af17545eb4b57898e301a4fdc51b13f52d4628b8b5692932d444a44a9b8be62a6a57bc47715ed32263de8328990f1fac1944c198bf23062642c3450045320e2d58afc9903052c10d4c7f85ca0e4263ec51b0c2d31ee0e1858e97932f241c6427d843609f40a749618396308a09dc5d30276072c0dc8c708277048c26589610b56048c265813a98f31cf43004c778a0206942b94c7585ca281e2688a0698e7145c30b4c71954e2b6401d4c6f823e0a340fb4c6d85860b140dc8bfe98d726bc58d4c69896a2c421c9c37d072504e6024813898cf0e042da4c658482024405b4139802a04e2631c1fb01b607da630c5f7052218ca62acc5503c1317e3eb81fd10091c1e383857098bb18cc31880df0879316e5c9822f18b32e943b84c5786fa2f4262ac109118d2f461c8838f05a20f7c5e8847c97632ec41c84c5380d22172628c06703c1313e02d870e989b047c14b81f6918f13fc4638c32989713a42da4c498a0a27b2484c2f512ee24241ce45498b8209ac2a48622988f0d0c2ca4c4593721062621c4b1188313fc5cb4c3f84b630f602a81f8987717c411f82189347044c4d14c39845e262a5f4c80503561efa55ac4ff17d230ca09dc13b00262ad261bc81303fa1f9261ac27b058530ce27f8c3188d212c423f41e783ce2c4a617c5c115d930b61ad83590c6130ae27085629853074c13881f0984f11a42588498984b0c741aa835705da0c1a611c0130279308621785f50c69307e2118a2a960317742e0854313da2e5c39d82a71601012609a8049027129f62ee8a7c983b1e7c1944c1b8c9624ea255c5d109960bd42554c198be217ec5b14c178ff608ac3d74b6b8bea17345b54aa386ae0d641ad85cd15460e9a60ac227041513ee2ef84fb0c0530462d0847c970311ac5c04a6d94da262a5f2c5cb18210f961f28be48cb7196c3638010982722b44f646ff8dfe11fa608c55d051218ca607c6990cf130362e6839c9817048c2e981f6932b18f42e58994970b13045c24c0982f605c428a815097ff03ec5ff4c078a9a11dc4bb4c05839a04d2601c54d08ee1292600c1c3146d0c2e094830a97ff03d401d49cf822a273a5fec36d0b252fee10f894493fb2ae45f989fc97f30a1c2e782c505862f844fa4a8789822a1a5fbcbe30c052fd621986430c612fce2a985cb0c62037c3194bf189a6164a5f7c5df09fa180a5f6c4ff13d92fae3d9850b0fe52fa638189ec95e706bc2818af297cf0ce417445a5849226e21cdc071038a16941cd492f80d624ba5d3c4ff174d0d861b08934965b2c4c2a18b2c97cb17843024be38b3a11f25f0c0cf03f106d607d80f5154e06d25eec4f717b92f7e0d38af3126a2f762ef860297b7151c2a0893497b3096c0fb4bd780f223c25eac37911352f4e25885c10a862982576c4b115d92f463818608979f042448e4bcd93da09a44714bcb83fe17625e4c2d108f92f1e11782ae836b06d41614bc580aa0e8a5e1cb130b3a125a527c12303f5179e52781fa8bcb17942f34bc186f20e322f3c5e712692efe23b85b4977b10041c741938b2a162c0c98562977714042b947078e0e125a5dcc0fb176f072c1644bb586f216d25d9c34109212ec61c7834105d526764ce82ea975f133c4d145a78b4e1d025c9c22517252eb61b38348832b06540a74bab81220862505c1cf14152ea62198a1a974f25cc23e4ba5821e08ec0ee4ba386da0c3a578c45f08ca10dc5784abb8b3e188a1b5c1d5000507260e4836b15752e7e1728b9f09192e8621988fc973f16cc1c84b9d924e18225cdc2490f292e662d8839c924318844908570972f27b4491c9230ae52e562ee82690b8a18925c9c21f046226e43ca48c7918e1d0c30144258b8610943104b918c06248c2b84b8f838e091c1644b8d8492077a346c20904161364044868d0dad2e2e03c8381131d2e2612889b8970f0c0c2c54869905e0bd44344b8588e623a2389c42315151b3e13086cf05611a7e34f871308551b3e05d820a84df060c367406f83a601bc1374b838a9e17cc3184b6586a60d3c233847316ca212a5c0c6d108da197a5bfc7590f3224d2388c11512f1143e13886228637143c18d871096fb1db4412893496f703b415b4b79910221d4321888496ef0efc41546638cc60fd25bac3ed0a0618025b9c0410af12dc623984c309152dbe423881d0eca24d25b6c8c9055d2dae1bf85b493b317444ec4b3985922ce41624b6983a607b25b3c0e505612d962dd849684df09bc0f64b6390aa0ca25b0c4230c492d7e07782b096bb20f41944b5b8a3a))) (q (q (ReplayFast.packedGroup 6 0x121e0338ba886c32a642db85ab024a17f42b288150eba0d2c192831d0cba1f5408981ff090e1ef429b85050356122c65784af098a134439587350e5a1ccc458884d10522354462873d0db216742ef85e1178e0adc30485790a8a02fc1978360890f04945d287eb090e32c2654ccc517252a6654c8cb10fd632a43ea865d198b08bc65f4cb1844a32c2654cca91983087c11782310f7a273c3cf4ca9953204945e58735118a07fc65481ab197f2e943de4ca9942a0abc6548858996319743ea812517961cb439e8735118a1cac35885bf03fe20543ae834b0bc6074c12e86cf116232c43024cbd8d62231439e820b055e1b3c30283c712112a66092835706b612bc25b8a99109932ee09284ff0cba1f5440a875d069607fc25d8cb90e561cd439686a7118a25c439e81ed055e0ac45fb8609017a06bc0d38333126932e625d8bca9967150c5cb4c55835614145cb465d8cba21243bf811303c20d5c1ac806917ae20f41d688408cbb2264092865d09fe315442684b11969315662a81230ba6233a62ac1250cba13fc30187410e02315442685d319653156092865d18a932d62dd88b099670d5c1ad81230a7612b42578467148611fa658c20b055e0f1c5794caf824a1764243c4af097e121c4144c7b8a0631be1f98608983714143014a6f86ae0d641ad8a6e971b0d641ad825b04e231bc42c490380b607d2469c35906b617ac2e7863a90a3240c2e68cae8cdf044c5d74125824a21441aa835b171a163c3bf866f040632c2337c9ef0efe19bc42a835b06aa04944288b8d0b16163c0d0864f0c86200c42c8c7b0f7a0d5c1aa83b911a60efc41e87d51052306c183897305ca2122658c1cd100532be422835706b232ba63dc851171a04941aa835b18f532be48183b511fa20f2654c359063a0d6c657466f971a0494428835506b619bc2c54ca78be208fc30b4ca3821e29da643c151021e05ca4adc10f12b530f601c8325029e085a612c23f03bd306e1ac835b04b609a442c86430c6d2ea608a8a7696072c0c2564b8d9976214257cc915043e091c4c587bc83b7043c0ed4aa383a62be254fc06b1719234e1ab835907660ee446941f386ae0d641ad85b70b7216ec2df85bd10b221343ea88410c6e330c55185af03e612b24e9c84111ff17345d441318812116a092c8510262049447f85850386043c09a465d86460c941ac831d06b6178c2ee8c870cba216247fc1c306aa0d6c65d85928bcf0054099412590a204c42f381c306b60d542c984d310520d5c1ac812507620edc469c841107a22ce2ea88fc824b070c1ad83550b26132401c81248bcf214409885210b0a179a455c4930249179e087891d184904c642881310bce2154337c64913dd179e2c28325063a17f42f385388c1f06a449a45e79972121e1ab83550efe0ee44e94131826221441928355063a0d6c2438803039a329c2c98539025625b2243c85102621ef465184f306460c94243884904f21a441178899099e2a7c09681a106ae306c2f38859150e21342dd8cb10bb1179e2dc8ca90bb21f5409188ab109a12e441444878f7a0c9418e847b090e14e22c4c4b30cde2782243c589153e121c09388b28b130a8c279835706b21324269812b109a20a465a8cbf0faa07840348bd7107a0ea44204487953e06840938589198221642dc82a3022e00e401b81dd03c208fc3f5829d04c6121c61e87d4890f07fc2434589824e068408b85b703ba08fc3f5860f0faa07fc12e848783a6234a098c7bd10a20c9418e81310a72044c42a87bd064a0c7429c8ca5100608bc24384cf09e6162454f81a111fe21644f685e70e8e1f5446281f704b61dfc616c203055d23fe61685f703ba23fc0f04caf84b60974578863a8b13162409a4ca5899e044c6024487890e044c65244878b6e16ac2678cb3109a13cc1ab8355194e2a7c40181a1045e226460d85d9097220a41838487195d306e1ac835b0e6a1cb4462873d055e27b412d863710b1274e41e82e5060d2266101877e8bcf07fc654413190a232cc4268ca309e60c8c1928279196a1fac60d880302621f5465f87d504ba074c110846909e618f4324858510b222642f484b31796274c39686bf0d6a32f2098c1310c1e179a660c5eb0c7a30b2307c5d5108218361d9877e8263306c659884d09e600e401b860f0c1a32fc3ea8cc310b20a7466081f51052134c54f8a57026222aa661c5cf1859330601c80370c3e0a740fb85d50762210265fc4b30fd6200c1108039006e0d641ad81e503a607fc12e829b0c6e21642f48bcb0e561cd439686b1118a32f64b88209055e05544f042ad81ce0ab260dc35506b6306c65dc4d3197320a465bc3bf0efd32d611f85f113be086a659c4c90a75328e01c83251946053a658c4b9115620a2657c5bb0bb212e4414897f195b20f4655c3b90efd32a650a88e113d9329e26781cd153d32962c485850269274e1ab83550e0211f4168830713a5328e5d28ca2984b20f41db8c25105129be2e88a6e994700e4192815099431acc3544c9f850231be320863698db19046164bb9846e2ee413f8c6c9513318c637803a92e708bc5e388e11315166e544857283df25cc61841e983de166c0f445a38b4616640f54add91aa24645e98b3305de2b72609cc1313ed24b62f8892c993b13fc2414c9b85c210541c64c998c2e0d1c30c4c978b2e) (ReplayFast.packedGroup 6 0x11cc4d14a6189662982313c35306a2189a5fec22d05612fe64be880c97af03ac11882b093cf263c17a89e68bcb1f2c11287b28b9317242f28622880b186464c8617080a2ee62898b5c975702446408328957706040c18abb03d52c0e48c86a705ea1c544f3c06d0ba207a40f681170b3e279c31184230a7a2c0a469c40111a52e3626189a788e6269a4e9c23111c62b0a005c00b001a07a237fc59d0dfd010602080f08a5714ac4e94b778d32047216ac2d512f914ee0f081130a752dce269837106192d5611f81dc967b0ac4157803f034603c259cc9af187124a64948833097a21fa494c4b9096624a2592c15708fd2be62f48b3c93a717c44e942f185e21e6a059c091016600ea557c5e9155d2b9e07180e90cf12b161218b30954f17c430b427d870201e413e8060954317b45df49c380d6270a2e1c8670b86216a537ca6f0c692a662ae82970c7526762fa899c951317cc5624a6f887600ea52bc5f5087218ea529c5f717551a9626486a4941717d421c863093ff048401d49fd85c612324f7c265034e0aba4e9c2430c2d22863bf88a080a3162c028858c9227244c2ba49239246180a4e3c5c10b8a1f7a228c58d08a2163a4dbc1a10b1d09be26b826e93571cf4561499d887218d24c9c4d317f924e62a9893892f70ee45bb4939899224e235cc4ad0d721292451c3fb114525d62648553094d24e65738bf4925b145c24748ff8be61c82478c4730b6923be31e861891a7104c19440398072220425e8834807312fc25d8830806f0e1401b803891830de464d48a3880e0ca244cc2f511fd0b9e173832890b317dc2da485584ae2cc2428c63d16b521362ab803a90932fe44bd43a586160e92422c85d08221e82420c25b0c6920f62a984a49053102c5ea403380662ee240ac033151104ee019813a900700cc4ba47eb806631c20dac03303691f5601989fc8f7b00cc5ff479f80662c923bfc03314151b9e0198b38865300cc194465d80662a9a026c033009918a60198aa08c1700cc4e344df806624e21adc03311dd06de01981b686b300cc4ff435580662302192c033135509fe019827e864700cc373403b806600ea185c033114509f631483a083e7091449641e7933a0e32098c4ff17210496263836d060d00e643287ad082a100c5b14037882e10042098c1c806700cc0f3885503e616e442c863f13dd00ce656803303ce21544f780370c9a18fc4018859196e20a4185889913ed00de0f3885506aa0d6409840338e6a2314092835506b209f44018033006e1f540ff80390fd6097419187bd17121e7c1118b5505622114070845c864706ac18ec2210eb900e60f38855063a306411f861b03ce215411f81250aca0c9418e8ba5007100de0f38855024a1594192831d133600dc3f58c19047e186c01cc1dd022614d201bc1251006079c42a899b0f7a06ac39a88c50e5624641038221006e0d6c42c85eb198618fc42280ef0efd00ce0f38855024a09f44018735118a1cac48c8323063a00cc41e860b0fd619743de81ab0442137c3ae87d5006e2164661863f0c22311201bc7eb1006049401c80370c3e2cec14e8c0b10991d760ff825d055d137e3f5812510061cd4462872b1232079c42a8039006e16a42f58a5b09be0a7459d82af109a07fc52987d48cbb079c4cd88548c1732fc0a981e710aa08fc18e8c1900720c940ef814f00ae086a019c1e710aa0494401831d082e10243cf884501d6182c0198c19047e1972019c79f03ce2154092803900660c9418e87eb04460d6c0d081ab0f7a094c01188e68c17079c42a84170f3e200c204884501d6049430587eb04460d6c0d5899b0f790d6e0f3885513260acc1ad87d48c17079c42a860b0c26105c3cf88030812211407581250cbb256c3de8c3d035608b44db430b824a12dc25d884d06162122306c6991645137e0f388550bd617c442c82630fd50e9e2a084de86b7096c13188d310b109f639586a703ce21541ac835b074e096c13e88590bd6327c1438c6d0fd61f542e681d310821dfc1abc201038909f61d3861f0c1a21040f38855007200dc192831d04960d5c1508c19174a077c02b827c86af0d5c1ac8bd6874f079c42a83a70cba19344f7465d8cba16a40f388550c2e079c42a81250aca0c9418e8945133614d232ec1e7049621521d3c3a70fd61dfc3ae83b310810e9e40a865d0faa1cac48c86a703ce2154092835706b20d6c0e98b8d0efe08040e281ed108201b41d38a6f0b62213431d8b1b10b1205632e872b0d4e045c3ea81e710aa0c9418e877f040221443f58c190472085c4cd81948ebb1d7440a485183ce21540e98b8d03d520560f38855063a306411c82188ebb0d5c1ac805b11e1197609281e710aa234c42c8a53109a150c39588d503ee045c613884903ce251c42a4545846a24520f3c1e710b20d5c428860d13a514ee1be8bb08697044c62841e7995620f4306884103ce2124089835706b2295c1cf41e78c1a21041bc85b90bba04941a5880306ae0d6425d8af90e761d0446a8919121a27dc1ce85d10baa21343ea854303ce309a185c4c50a760d5c1aa82e5061627e21b0c11103b90d2e654865d0faa0d84424812509fe20543ae834b097616fc0ff8cb911621cd439687330b3e16742ef85e1118a25c439e86d908fa32ec304833304ca099c484893516e60ada1b0ccc106c1)) (q (ReplayFast.packedGroup 6 0x228656084430aca0a9c5d5808d11422e046118cd10bb1308e3ba85e90efa1d5c3958735123223145a086250182088466640c185620abc01f80c0970333444508775044615941538ccb175522862b28bab1142334c3b7460f834608bc30745c98c4e1722581c5c5160501061a6804092d7192461148f18c9225aa0bcc32102f10b3e1678b808167090405944058ba623c20f9c1f3080924e62e68938855b088c15645898b761622174c31f05d1090e1218c9e96e7004c5b94aaf84822aba477c5eb11dd2a662e78a9890b3173c42c4cc58baa3312636c44318d9295e2e68a569417173450549bd8b9e26f2544c5cb15112f8612381da8a4b14945f046918a3a1a42669c067184922864508cd1896e12ec33648a197560a9c66843ef87de0b644504cd1999608b46664ccb811a176439a88c5055e06ac66642a79756098c12d82a6983f103460f407b80f600ea153c5fd054d31660d78bc381d20ada5d5c3b90acf159c3c64b75896e176439587351786231417982b113de1b2c57345678ace2aaa582c5dd0e5624643118735118a0234560844307560abc0c18ab095570ee43c54a2d836600ea2b3c3b90acd273e39d874712322314311856b055d1cbe2ee85d9139e1cba4eac22f035628b41e549cf8bb21cd44628bab1161159e5608443011a273c55585dd0eae1de43be89d50eea08945828ac316ea159c30149d5939e2aac3b7823d18b212ec4ea878698b32aac3b7808d0bb21cb439e83cb14ef1dc40878a7695571774046823106461cec3a38741123223144868623055e15ac2ec49cf84c609a46658aab011a1764396873d0796316404689cf0bb1316610f89d6939f1cb439e83cb011a273c62c4ccb84d2177404683230e8224342ec8aab896e12ec3b9866d876e1e2456d8aab0ef5159e1f08567055e0ac4484856f0cda2d122b3c6bb0d7e246448686230ace17624e7c76f0ee2333c4e74c598bba22c427f87868cdb19b43a74c5587820b72576c4e308f11836362869702390416258854309fe17744f68ab505522e4439d81af034e0d3446a891915da188c006810504d21832624c5291911310e2f685ef1839308e2f8823f0c2e186464c8513183f0ff4194496b84a614944b5861d182310344d94bbb81fa0c92060c0c101e12eae2b482ae97470824591c10702392c4616582cf08f92c162ee873b0e8e2464462862315160abc1588547018206bc0784aaf975617e41944aa5845e3152306c60d0235023610180a280eb134c3bf8a49023e04d2030c075011a0182524c4d30efe308c01d435582260d524cfc555007523de2e88b04914330441c446d583fe1f7a1aac64906a9028e05188968d1306ac5dd4507845a03a40d482b2879708bc6244323846223da166c2cd059e125a051cac10c3e0a8c1e5878d01461e2419181ef8ba6048c63181fb03ee192426488a100aa309414e8031002a0db428340a387961e3456081ef0f161924051878702260d5628e8355175d028e56083cb0f1a07bc3c58649014612cc23483b70ef6134c1b68adb0baa291408b811f0d120c345d182ef05a2126c384870b12e21d3c4be847d021213cc6658aaf0b15141e0fb8c630efe00ec0cf859283df1e344cd877101462b0422184b70a8606ac0f787870226332c0ee85e91636088412a8b2d0eaa1d443b784f30a0e231436a86d9056615dc07483ab076e1dec1b184d10dba122c365846705e6125a0f7c1ab0a022cb40f785e90212332a1e5c3cb0e071e240918a4515b50c8e1db877b09960c8c17a8ada8797028c1e5878b0baf17745608c5b15b617541db877b0bae1e1c08981e100ce1dbc1f88c1f1989175e52284b306da134c2ea8117023e175c2858771133e1a26009803b086a33122ebc46913da1cec3a088d50e02126c552847c8797177405184b716261d3439e85dd18b62c04302850507e21dc45c4876e85bf0f8430242a98a86310a051c0a304c6096c153c77512021e32152c98b0a161c0c4f040a38bba3164152826904c6096c3ba8773054e08f43b783f10c0a1d0438080a30212044c3c3850b13c2302c3c440a3854a1774131877518b20a9c11e876f07e218143a086e30e8e1a3c39d88d5149209a43b9877d0eae0a94154826d04d6098c12d80a90146006400d8017164619dc36486cb0d120f2c1c485d707562b6c1db85d505be0bcc0fb811702462c443c443cb8796022a153c2630eea09a43b982a5054e096c0ee810902261e1c4c5850b0e8e1d04351870102c6278409f8789042a048c4814ccf8eea08ec3b84c5984c631643ba4bfd8f4a2c7c5fe4b3f8d4e24645518b3f0c4533364cd8770999733245aa82030ee93326101878c94ef019c53b436184760d82663c5210b2933161c080790741269629e89a495c7175457149af935e1802661c19911cd330612d8900997f266c3e14cbb98c61dfc0994cb789de053a658c1990ac532be291861c995b019c3b7427d8baa09f238fc71f161d32ae29e858e8c1f2fbc30749d387e2274a202c5f1048a1012654c6c90021327e28d814b02e5326e23a848a98e314bc30d4c6d877a31465608780988b142c5e64c3d8e9a1cf456183df071d2f0e2a188d512322f0a519c117146524b623a892c977b0dec5de41798a36090c0a5817902e607040114c2787be23e260cc1e102262ec24d1c4c913452ffe1758bc09347) (ReplayFast.packedGroup 6 0xb743bf8cab0c410b562678423085a10d4310877f0a7a114428f815d8a220ca2092c2e30cc901963c685dd00821e2c2dc80a3000a314409283b70e761d1c3bd8919118a0db4266815d0ee214840328623055e14f44db406588f601920aec0410f1600143c685b901460edc3bd84cd18a20db40928747118a1cec48c83ab013617743be875708f6110c03289d31516188c157850701c2038c211853d0342068c334845d0b1e1be41a38c55083d0196134877300ca19b2002c0050f0105562dc84bb03562db42ec40e98b7212ec39740058f0e057453680048017189c00585b9055e0ac407480e3157606c2092c5dd064500160208c510ee61e2c0028649024a1dbc2088255164e0416082861c824b314415185b9014601043c580050136049439689710e6a231439586b112d623c43ba8afb0ee217a40e9802d13d211a425982af02aa2c92092c6490bb212cc25e8adb0f121c843bd40058f1a16e405187570ef21df4002876f024a2c14112822f14ee1dd2092c0410f1616e405185d9095e12cc25e8adb0f121dec2e88b5705ea0db45b98a1d024a0ca420783430e060b5435d89190e262c0a381c21f045e1dc40878a3c85ab0ac415780e1034211742c78435133d00162ee80410b7208c41918b050e761764259802d000907be0488bba82bb1c0c5368c510f0e01043c586490b72028c30f82a312d623c43ba87710bd2088456285d90e561cd43968919118a25c431182af0a7a06840f7878902ba264c3bd415d896a057416a4ac5896607bc3c44a918b722c12536c781008229b41318c510eea25ac3c5472185ea2d5c60f872094db1e0413487730e0701943814a4f8a5e1e02519c50b097a22c2487c5d5121d27ae1ef883093af0df444d48d189a2044c0348b9e914308ec48a483186fa1a123f4c38d0e970b8419447378b661a12392c5430d111c861b68b7313411c6611e823b0f211c5e20486e386f21a12370c4090d091b5e08788f28d3b01ac548468b89ce086a340c1d30389199628f849084df27b45618335078609ba2ebc11311a1167e1ef868489fb143427e86d68b3717e43904577821e24722b3c51f091111be237849689b7171459f442b845e1ec21f7c0e10d760ac21c4c06918310dde11e8a5c863301e449242a786fa24ba14fc0690a75095e49787aa848b08bc62241af8a1629b20d3c475191905e62f88ac4820b148c4d940c9844a08bc3ba8ba90ee103062348bd0814f01a461240958b820412045c06911be1e1a007c4b9096620c2006c00f001a126a032c5b90ace1e34045878718b60192045c5b90226175c12d83b715b61dec56c807480cb17743be87570b72023425985d9196a1cb4582850b0e7a098c667832313ad00b60e986a70d62246455189e90c46062c26e81b308561a7438c40058bba2b04221808d008208c44e983f10646038c074873b0e8e1d0448c88c50d1e1b8c3118625142a060c33d802d0cee1bcc345871708560c6426d82dd06ee1c941b5808b00ca0e2400280a680830ee402040738ba6293a020c5b9011a091402086bb0d7e1a9c48685d902f232e425b83b70eea2b6c3c3877b0f1228cc5514041811a15945d582a7048a0fbc3b88041096e12ec3c489a70f0d0106122877511421dcc046856517560a9c5608443012a1dbc1f78757018210444fb872b0e661a9c48c86d91546152c5a08b3b022e03243c48073035e0ad414f84f30c3616bc2d480408183087c12b82af05621eec3d9875b0f6206bc0d381d30bd203c43a580c087df06ac15782210ee909160bc861f011a2b042b28bab012a1dbc208824507de1afc48685d919720edc56d84af096e1e1c3bd878916560bd423985d116310fbe04a876f07de29da039c77d0eae19ec34083ab00e501063ab80410aee14f425284cb0a5f0edc3bd43ef8aca2eac04a876f048a2b04208875702f2187c04682a70be2110c0d582b50c3613cc4f583ef13ee1cac39986d90ae624642a3829e87df12bc25b84bb097e1e243c3877b08e625dc0b5429f93ee1cac39986a70db2090c0208578848702f45a2859f03d902562b282a7011a02540bc83ef04861aec35386b11232002c31383ab076e2dd4297854b168206cc064829e8a5f1fbc3f487f50702279a1f7c2230ee9090e0bc80950aca0a9c04682af056227bc3ba80e302f21594153808d0bd2090c39583ab0bb212dc2b586230eaa1ab435b854b03660a7e34d866500e5090e35386b11232002c3138ae70d322cec0d9c1d30bd22e8c55140958aca2eac046861f012a1afc48685d9097612dc25783b70be2159411f8adb0ef61e243c3811308e62dc44f5897682f322843b940958dc208b410f8565175617c404d88a115821dcc3b88095034e151c0878179183e2cc430d878709e632e425d859a812b15945d586e1045a1dc410f85f1158202540d0810f0486307c30d852f06521cdc0b5c3ab0f0502562b28bab0dc208b43b8821f0be2026c45082a71582023430f82a3056a038c07483ef021e06cc0bc8c1f0c3614bc0b583290436085c04a829e8dc31594153808d055e0ac40d081af034e06ac07183ef8aca2eac11f85f111420a9c56087730eae1de43b8810f03c6090c0318c1f1662186c3c384f30a5e32e425d83290e561cb41e089190dc225c41f785c8934f13144d340c18c4e1ecc3ad85e9018218923a5c74b0d9d)))) (q (q (ReplayFast.packedGroup 6 0x264405b81ef12dd0c961338b6683df02dc18581ef077a1ca43e189c910f223ac0d589bf178e0adc192825b0cca2c7a0f7c30b06f216fc05b83bd0e521f0c4e484d30e2623ac15782b117fa0684284806b064a0e3c11e840314d60dc40f748eb86f21af439e88eb0fe2178c302860307be142c44d887491d70de42e685f70b6a234443a850b0c120f7c39b471386f2173412d89cb0bee18cc2da88d10aa62bea2bac2310bee1e442da809114a6086c1498cb687db0ef443b4325877a1fc20f7c60b14a502de0f7830b05460fb41d240b5816a02dc19243a5876621c20f7c30b0aea07bc1d288d90d3b2af434e88bf01ce038428488990e26228a34ec8bf0d3a1cd446282b703560ecc437469d87661cc443788d1197221aa0f7c21f019208bc11885f70f22102c0f7869c874b0e9446cc3b30f811a2e0e9825d06ad0e9655e868b074a22fc284c1d304ba23ac04081ec874b2af445f85e30546074c12e82b111d61aec35e835700de1ac439e883f0412082c5f786050c0605041e383df0a1a1cc4284836d074a00f44d0468b8d16038407388a308162534398471388161a72132c26503462f1a345c7130d1622fe1d987d88e270ecc39887ef0bee0a54149860b0efe1f5417d8b728d172af4389868b11330ecc3f7468b957a17dc332868b11320ac435f890d0bb20ecc39888d110d612cc4cb886c9133099413388988d1717dc01e81a9056e1afc1d98731121a23442ec868b10d6172c259886c91332fbc44c84f30a16143445183e516de044c26781a7130e124461082e69133180c30485e11132228e1d987a291330ecc1f987608e271d1c3a088c5121a17641d9873106da0e943d188d101ce21ac15b84b303422ae4436457585460fb61f6843306f225942e68ba1125e15d438988a30be6271431888bf01b6067c01d471388660de44b28ae908b6033c5864575886617342fb89c50c6216d414984e9093e157a1f6c43306f225942e68ba11706228c5748a6d08b6033c17c837313fe24e2185c3b910ca0c2c38983b90aea0fb43eb46398b7625422bac3b90f7e0a8c1de885d0c86218c5f483b310b60ee44df87ed0bee141411785cd086615d431d825b178e25ec35f890d179612bc25b88f710c115d61dc88170ebe20ec29e86390e6a1cb439988c50e7a1b644f782b70c0618242ba80e5065f0cbc33646398b9a0ee45e58cb9096e217c430847318cd0c2e18583b90c721c4e1de885c8c730ee41f6c3ed0cfd0c2e1dc88650f7e08bc15187d7077a21741858be9137e1fb438980e101ce1e8411e867f0bee0ee42e68433138a2b3414a894f0c7225ea389c3b90fae0adc35f83b312f6243442d8899179612dc430430b877221743eb85bf10ca1efc117886306161fb42f181d304ba23ac0e281eb10b6045c2e6843312722e0c5a88a4705621e840708713147a2d7417c85f507fe23625a8c6bd0e7a18141ef8a6d12f50c2e1dc886310ba21943df822f061619fe1d9885a861717dc1dc8433138a2fd412d8293052a253c0e7837306161e8407382b10d7a1cf44bd845b0cfe2aba5a1c51919352cfe2a78b5c967b13fc42f4af3856e0f945798c6f12110e96269836d08160e92598c049145a04d2470c25d14fe23845eb4b2586f20e222b3c2e70acd25d60918974963304ac5224b0d809e040a582c3470a6d2c0e48f886295f7153c23c4ae1865e198a428c5eb10a123ae2f1822f0d521a9c359873d0d7623aa34ec23d0d390e964f183a4816f02dc02280b4885710ac3f14acd8526085c0cc863a93f727ec58685130f912b161bf843907412aee1eb8440955f0dc450248d986fe10e446c4a918a2e0ca213ccb5104f2144c4404a7781a20a6a536c64315c128f6321836d0866118a471c29103ed237628f84cd0b15206647186028e27103c5ac430b861623741ff8713103128762918c1c93a70bd444a49cb8fe209743ed49b792021e524d2c10d08fd267e0a98a92932709743f1490387ae16d2426c4ed0332157a40cc54f065119b62f085df0cd91d8641f85088e5f007c4544721836e1642389c30b081e2372381c11502e51a2e32186350c6610dc426466d926a24245bd4665847a294a284c8190ec224d227dc05b04390fb62198cc485bf0b7c27d893507da142430442df8bc20b7a2f2cb430bba214a0ebc1d7028627a2228c1951205107e28e861687c317b42f7832886ab17e434543238bf2320216acc65003e2aba064c5e5045e272a05cc51d194d0196020800518a21e2c032821f01461474324861d1822185a051c78d019208c4656406580ca0014020878b06aa3142032c00500821e2c03287710a4231442dc80a30efa1de43ab878d06462a441db877b06da2b6c2ec84af0bba11ec08881c3159a0b542c782e3118a14f4158862301c21d3439e89ed15860f7c1f083ed08ba0c6c21684d50651019662880410f1616e4051877d0eae1e341918a91076e1dec1b68adb0bb212bc2ee800500ca02e43bf82d5118a0ac40708b4502261d340d3873d13da2b0c27983df09221174171842d06510b562ee87470eaa27b44d2862280cb3144020878b0b72028c22180650efa1d5c3c68323076e1dec1b68adb07561dbc0028b3d118a0b52191c0650ede001413185d70ee90b5626785dd0efa1de422187470eaa27b45618bef05aa13cc28683df07c21b1422e86ef01ee) (q (ReplayFast.packedGroup 6 0x6062f18225115a1cd2078c5e3044a09740e981ff115a1d1c3028603066a02f435486a70d661aec105820905620f1c26c8447013a198a05ec5e3044a07fc2df85d9115a1d1c3018605066a09740e981eb01021aec358820b04120f1c0c2810709b21832040c25d03a607fc2df81eb03da178c11286030c0a0cd43ae82b1030215bc01f8081017a111c0d880f107ca183a456c25d03a607fc2df88c50d5a1adc3ae82b103d608243678181007e303c591489d841623ec301469f8d3e051a449c4d306da17741dc886107be0fec20586050f521d1c07388c5056e0ac40d0826914d61f7c2268cc490d3221c44984ff182511262ec87330db21cb439e850517ba22c430485790bc21124570483d915a1822215c5cb08551bb623986ec874f17a40a283a6868b0d1417646618bd2082c4f480850cc1002e0058788905317cc625863284cf27bc63d876304ce1b823b1cbdd07ca31ec49a890917851c8e00983088e2f1f1433587c68a1f17a42874569832e13c226ac23d0f2d0a9e36486dc84df17dc10b884d0c6507be1b8859280171d8c29f82a30c3e002c0ff8773054e24542e9806911be07841be8bb1021e0e3c1c882e1015e0fec194825908ee07a62fc85b4801714fc3b181e90016102409185d3119e23e20f4c78d0a7e1d8c0f482a70edd07a600581e904b6302a0f4c2310bba14fc2dc81e90c461d3439e89eb158507a629f87630b721de42498231012217642ee877d0eae01a447c83df07f6101c30283290e8e273c26a88c5055e0ac40c1803f01c62c22048c5dd0b721cac39a872d1232231439e8a8b0c460abc4f6856904dd002e29f8763088616e43be87570ee609a4005872b0d4e24640f7877b0e620ec41bc87170f1a1774545862308461c8c048806d0ede07a4118818b15611c5e0f787310a7e1c5c3b141ef8ee614fc005872b0b7209a40f787830e5a1cf44688787107a1e344148c3903a6210e3b88ccf12b520f629f876307df102441841d58ba22ed2005c7730b7214fc2ec83ef0f1a20f43c384bd19721dec36b85dd0a7e09a42dc806911f20f7c515878b0bba09a43b184930a7e1df43ab83df07f6102c203860506521dbc39d874716ae1a9c48c88c50f06002c1588399105209940f481d516ee2b9a41ec53f11a214fc25787630ef61cc425f83790f16044c52581a70a3e0ca41fd868487df14fc3b184090e6e0fbc3c3866f13ae1e2c25f877a87df14fc3b1840904d2124c2dc84bd19721dec3c588f112d619243b88775129a17a4110802d07dd20a613485b90d4e24640f683991515206e0698aba8ec71ca429f861f0e2725bc2e8837905ea263c47e80dd087e0f3c34246d7843e08bc11887710dae1dba37fc78d014e14fe0328780818f09d410580c70c4908e611c8aa688df14fc23746e187ca0abc15880e312111a76075822d056d19ce2948328815f0df437080ae8ce312ec64e466b896619aa107ca9b041e2a22139c4bb0bb1061e1398209030e188a336c5cb1079199618f83270a69167e2f886188aeb0c7c19385388a13235448c8c2f1626045c5ec427d899e331a057c27d12dd002648a806b11f208f410f806100d60f7c20580af0a120024036894a8a1319943c64009872e1cec35380090ee6080c041400983fe16fc00488f50ee910562858a2880c301ac03088f888071bfc458406186fa105420185cf0a120ca421580608a13105420185cf11fe0ca220bc3bd0f110e5e30286090bc62faa030c06b14ba02bc20a84030816105c2e78a9f17620184194894b180e17cc03c803b0b6a0bec1cb8b730cb213a431844ef97f2202a215c5f3177d0fb62fa83dc872f10f41ec832711ad0cbe11285e30bb21cac39a8cbd0e59055e2f1872b0e6a1cb435888c50e7a082436782af02ae180a155c5e30bb222c439587350d62231410486cf055e055e0bf81570361095e08984cf027907be48c86a706f2279a064cc0b024625d43148a45151e0bda05bc5cd1742234417c409186f224ba041c0b70616002404185b70b762af43ef882d06f2132c17a8af7073a2f1421c8391071e0d0458e408388561ec44c886430d3a1f842e6837903562e84497879301ce0adc41686bf05ea243444e85d88013002446c8009016e0c2c117896f0c861a72004c30b0b9a0de4004821f019208bc2ba4009861602dc0048083077a1f0a041c7bb0f6e1d6c2e6864317421f241df87b905ea1f1c25b8bcb0e6a1cb446289710e7a0c944f780830f2220a43e28a6909fe11a43368609066611f2041c0e715e5002618580b7054607bc32c81ef06f217342df83bd0e520efc0048b1f0a1201ac46087f1071e2bc411e84030b6a0ca404884ef04350026475832504ca134c3b1884310360de42e682b1056e096c4e581a90bee19d42da88d10ce6119c43a850b04ae0fb4259858917962f44086810b0e6a018c0048a2f0ce2020a12bc5cd06f216d41cb855310d22bdc39b8a5715520ca20f7c3790c8610cc4b2805b077e10cc1bc85cd0b7e24bc15580e701ca142447282570f3a1e543cc87590e6a1cb439981ab0a0a17dc462873d0db22f1c301860903de099419742ab886617345d085bf05561afc48685d90e260de40d585050b3e2e72389c83511a2274a155c2b1056e096c12e81ab0fee17dc31d8a93043907be12d82ab122502de05b81ef0ccb0ef443d41ef816e) (ReplayFast.packedGroup 6 0x2a7c40482030012304c43e49a3957e21744d187c2854f0cb400882a706c527263c2891d077221724e3c1ab01ce309c5ce44ad8a7a12b2003c4bb0bb222c4396859d12e21cf423e847f0c1231ec37a800707e232a2010c51f05c60d9c0108bac8fab0d643ea47f18192180c2f187f1046a077a126c4cb049927160918a8f0cba222a4dfcb6b05cd19b626084730cd926a62e585530c65269e23985b49347032410f823314ba1e924d0c2e514f524b6111875c90f7154c3184191919232e2064c87b197e032449688750976268440485650f0a080c0d589a30f4a2c7c116872912de0adc35f86c1121a1b640c88cb90d1216ec3ed853d024612aa4d1c7850772217452f887a925b1e141dc885d10f625bc49688d317aa1ca2496c78507722174089887b125a0b9439449918992129a064c7850772217448a806906fa03243ed81e1134220243c2887b04aa1e9411f87f1043e21e40898875005a21f45a78a6313421e141dc885d10f61ca44b7868509a617344698613132100b62df82030bd22ca435d86bf005a24342598bca81931e141dc885d00d221e40f089a70192268a4d3c87b13421e141dc885d122a21e40ec811306fa268c5a685eb0b9e16d423c892f064e153c0288b1918b9268e3c283b910ba02bc43d49a190f6092c48a8997958221723f4c8d30fd113c62f684770a9a13c2202c37d080926562e78c609323153c028498f8b96263a130c26101c60ac24c7c553099201420c8c27310f1014631986310b1a014406f860b032218a414d497784fe08624bac4af09661e224b5c4df0c6905860b081590ae5256e56f89508e1b01a4386453382a614ca4a7c6ed0b9519861138660929b2cf4431459f847e167a249c557051218da1b8c49306e103c624980f09273124c58b4911892632c2426c49312211bb6249884c816f1bb405b47138e2602da0eac1d5016d10ae21580b684df124c13740c9819202da107c20f016d13be24984ee8e2f124c38b466d8cda02da49bc4931641136e26d80b691ef23dc05b492f89262bb2039c073016d24a64d380b69217268c05b4909971a02da478caa1016d225648580b69117302c05b46a58d4a02da444ca99016d221e54480b690ff26a405b4405880a02da35cc6b9016d1c5638a80b6827704ec05b487793b202da126c24d016d12ae25580b690db2f9405b4869970a02da0c9c49303251f563ea80b690c325dc05b484b96ae02da419cc03016d207e52580b6901b265405b47f597e602da3efca87016d1f1e5c580b68f7b2cbc05b47a996e202da3c4cac9016d1d9e57b80b68e8b284405b470f93f202da37cca31016d1bde4c780b68243048405b42f585ea02da2aac555016d15762ae80b68ab3156405b454d8a9a02da24fc49f016d048e09180b68b97172c05b45d18ba202da264c4c9016d131626280b68997132c05b45d38ba602da261c4c3016d131e26380b68abf124c2af44ad895a02da253c4a7016d129625280b6895312a405b44a3894602da379c4931129154e2a980b68943128405b4479892611e223bc477016d11ce23980b685f7124c17d45638926158a17cc49305f1130626080b68dab08d437b467d8a22162a337c589000e11f2333c641140101961dc80648adf12dc65a447589fe22c20a2c5e302890dc60cf8562846f093c63e41bd846e0d0407d87bd04fe06f21a0c2c50592074413f42458b9a137c537402d84e200b2078c3710062134c2c98c2b155d02de387806901e202dc6128888816f11d43878789016e2034078856f11a221fc073824511421f1a122c5fd016e20341a086d50fbe054c1228083111515be41983bf0f1111d62b7886101e20ddc3d442678e5a1cf439a88c50462099a20bc63d13310fbe23a866e81e31fd420b88770e1e02dc40683410fbe03c41f7888886b717a449b41458452306a05bc86910da051444588f1048e1f1c125888906b6221c28282350fea178c10f86030e82243420b88770f120d043ef85bf04020ee42ec8861016e22520a2c8f1048e1f1c125888906b6221c11a87f506821f7c12487a9043e271c20b884b103e1d9c13885050bc6074c4f689b1113a1cec3a38745010a021c35889190d460b744f481d7030e1bbc37986f9028a199c362867b00320fcc0d6835f0cfa001c0b2435b8f120ef443b835b10fe0ee41df886111a220ca47dc5ab19210d6e1a087df040216fc2b288f1046a1fd412588890bc6091c3e3821f11f6244c445835b1211244e2df85e304e200b439d898a86b728f41ad8a6c921328cc41948fb876621b21aacc2500ae0d5462648f58516200a478c56f122a2182475c2331825235e2e68632837b06f416141678b7e0804458414f82ce063c0a748c1846a289c11a89de91270b24162828510050d061a0886d10d30ecc3c443418f120d041dc8860868301a41a0460d8a1622c21a0c3790c1a2a7c0ef8391071e091c1a0802500f217540fc89250cba0ae415d82f906060c140294859845e142c5fb460d8c1a1c3e2b788608c1b1c3c42c860d1239216620b83ef10ed1c3e3c483b910c201a446f878907722184034888b1476105c43b81df03c202bc08787c7043e21fc40683b910c2080c44485dd0a1621a44588929076623e4449886c8c1b0184089810f122a0df412c89bd10b2016c488870e81e3212c40f8767030203c42b7c3b90f11))) (q (q (ReplayFast.packedGroup 6 0x131c1b6845b00120f7c1fd832914d6212c2a6804d107e162c31b85bd09e6215c2ee89af0bc921d61a7879d062e0c54188802b0052009c43a85b70b7216f442b87611706154c505832890eb209c423834f097a0e6c3ce8317062a0c440158029004e0ec43b085d117fe0fec4b283290e562e0c43a4965869e1e741cd885307be0fec1948b8310ae17944fb874d0ea61cf44008ac3043e1b6a3cec369080e116a1a7c34f13dd1c3e38384bb108d1c1e25b8627097e209a313c1130e1d0d3e427839b10a60c5c18a8311005600a4013862710021c1c2db85d10b9a12dc42b834f10f22dbc28287110f751c1e4278379062e0c54188802b0052009c47e879d12ca0be42dd834f13422dba1a7c39b10a60d4c1a7834d0e0d259617a89378d5a209a313c39b10a60de41a883530c4e215c2ee85b90c421d3c486875313ee25443ce85d10739232e17a839c8c4f189c3be479d896e12fc17a88268c4f189c3a9837912ca17341cd8853062e0c54188802b0052009c3ce89370c6a18c406d819f0076013c20383fb08160ca45bf8559046216ec4658950809f117c027845a926f17cc2fa8329077e101c50188268f3b17341bc825b0c6a17cc2fa8329080e1a12313c0e101ce117c205879c8737274c40088dd13de189c4278b470736102449b896f10ae265e2e6843317050e6e46e89d3100227bc1cd843310ae25bc46e89ef073610b43138b47109e0de43be89cb11c71fa447185130c290e6e46e8627168e213c4e989ef0736117c22d804f06da0be41cf80cf132e270c081499791ba189c4278b4708b60db44cb493791ba20ee20689d88c4f0e6c46e89ef0aca189c42b85eb0b9a18fc21986350c62067c49b89990812273a313c9d3100223744f780410c4e20ea4e9c8dd0496193435689d3104d27e6206861c93df27bc41f41e78812116c1b6851d0afe079c2d6863093df0ecc3be49eb86da16524f3c4330ec1272e1df8826932f209c1db883a91e31d3c48685d90ea7080c3be46db991e03e4080877d06b20804161865d0fa51ab61df877c87370e6c4138317062a0c440158029004e0edc1d8883b07761d84313c37908121a121cdc8f1132e20041a8834f0ba2172c2e9883f10ae1f4c0ff862704d21d543a986ad0db60e6c3be48f193ce272c41d8bbd06fa0e44478874a93cf272c034883a93bf186464c89d987fa0ca24cbc997049623744e9c9c7139f20ec4e5c3b90ef927262198630938f238c4d1c4090c31265e32688dd877a1df244ec03b06b215542c942ab844a0aaa370c2310dc1001e27f8006836709c40d94021899a0082306c5e31139159e2ee860c830f17a40c340c78bd2031a121c0bf04850c9618f856684c3088c13041fd83fa0c92338c0d10ce1143e2e2850e86b717141ad484586ce2372249c645092519662678ac68ca31024422408d8b720232221c4430ca119562218654883b110c20e44198886106232bc4430cad118e2218658887f110c21f443d888610f220dc44308350026231800888bb1174004446188c2002222fc45f0011116e22d800888cb119400441018202002207bc0f7001103e607c8008885b10b400443ff87fe00221fec3fd00110fee1fd800888af115c004445988b200221b9c3730011114e229800886df0dbc004436d86da0022227c44f0011112e2258008886b10d4004445588aa002221bc437001110c62188008885f10bc004443388660022226c44d00110da61b48008880f101c004440f881e0022206c40d00110d961b280088c87190c004440b8816002207ec0fd0011104620880088c9f193c004440988120022324c649001118fe31f80088c8f191c00440ff81fe0022326c64d001126161a38bb292ff144c4bac523065125be032883a91c716c42f685ef0fd112a62e882f5095121f608880b690f30d441a9834d0bba248243ac85712321792383c4ff08d21c1a313c2690c4d21761a78353092d20be5f4886289b709c426d4809844a1d723f8c1c114591f0e0228c088f0b06fc394c24705851c4e12389148ce3033c066898484df174417a8bc482730a442e7826e801300243c240c9833a22aa040c0810bb100261dc885d0aee03242fe87850ce2202410183b910ba0024389813904b22452389c7c30f0a0ee442e87130e5104e62fe8061010500263c2867110121f0c43c8203019217f4004887d0b96238c04140098f86002426488790f0a0ee442e882f10ea11cc08987f10271252e2ee85bb0966183243cc8790f871e1433888090192080c3e1894b11be21d42858a430b11252e3c283b918a524ce234893180d22f4243cc87910ea20bc43e87850ce2202410180c90bfa048c041482f81921f0c28587850ce220241dc885d040608bc30f85b90fb612f4389882e90f31e141dc885d02261c3c39447a5822e3012338c9970ce22a7c3d246718ce203243e1850b123e21d23f8c4cd12fd1f6e2ee88b08ce301a43e180c90466026c00487850bfa25bc39488f906f20f7c49983910c120b943a5874110ea15d41e783d5121a33144a587db00ee16fc10083590bb212cc4ba871280131f0c06488790a0a27240848abf10ba01a4089837d10ea268c00488090fe21d0438089310ce1002600487a5134621e455f885d00d203243e185050f0a080c4e34009934621e44e4811310ea12ec55f885d01921f0c28287850bfa) (ReplayFast.packedGroup 6 0x10b443385c31515232e5c487a09187251400246e981f2040401d468784ce32e20c1c865041a00140c180bb09af0ecc4bd83bd10b60db4222c42d08b5060e0c1861510c9060e43285ef017618742fd88650bde176c0c1420d87b22d6a0c1c5b910ca02ec30e823f0fda185413183d90bda00145ae8203165231b435d836912322d8422d40bb8a462ee2044c5dd0b72201440b856b13da181419a80890d762464545862309ae11143314089866a17742dc875f102e0ac4157803f0112188c5a284d703061b12044c3350eaa1adc22383f50cc61ba426c8687041a02ec044456b8bba16e4402875f0e761d1c3a08919118a243431182b1055e17645a2803f030615ac0d847d390c6279430b86191932144c3e948b597121efc1178cd310c9100e2df81ff08062f2a456c3af10b522762858588912b0da41b9803b16ba1544289858c90f70dcc004441f84960f6420f41f383e61e8243ccb8316b921a63278b8e90bb03fc1ff846090af149c28a8b5c8557074c2df85d904ba1cd44628809056200fc15547298c8620140e387290c86137c0808b8e90a722bc53f484f832e00ea423c4d313d51fa62e684330c6913b61b6877f04fa1286185878085ab10dc317828f8efe164a146c5110a3e2d72120c5d30941024e120809282eb087c4028231044a1e843f6809380ce024c16a40e9866a135c18d404390c61fa4146828f007616e430f849f13aa1efc3f888270ba6048c021885f01d2087c11889d10f41010e08884c5112a04dc2b084ed09c2010c0ba48278bba20064ad8b128fd31fa4101888b000a12dc2a18361154a1efa3f4c5b90fd2254444547e98bba1cac48c8b13111517ee12a87a0816b194430c40938bf6024c05a47d387fa2d723ddc22f10d21efa3cfc36d098e0bd43be830708ca2aa4176477d8c9e040407c889c8ec70dec1fd889a8ec31cfc439888f0e9b0de42e882f5073a131c3a6475394c60ef439f83b306da1024439861508b60de4289842d0fd11c3e2e985b48cfb153433e47078b9621ea33cc4230ccf17441bc88ca88930044364867883ab17ac333418d8e6e075205fc22f056e02fc282872d0e661cf436c8c970ae611240c686e08deb197c33940818062158c2c84027804e0202003c027000d1bbe01388ac84cf009c13340bd804e02f20c0c0270301112601384488cc3009c33042ab804e0aaa0abc02702ad1b8601387628db7009c370432f804e0cba27ec02709f91b4601388b485bf009c16f460f804e183a0d8c02703610b3e01382ce8d1b009c3464277804e09da362c02712690c6e013831a8cc7009c33146ad804e1b12334c0270cd119ee013867a8cef009c33b4675804e19d233cc0270da119ce01386788bcb009c37a459786d21192250c12311290f6608983d8891f19344fc43d98b5e0f8429483d9118617c40ee8959043e092c24787ed100a2ebc05b8863105e1d2424fc2030f01123e0ee824b0b5e0f84294848f05c60f64461806508df0edc3ff43d98bda17bc17385af022619cc247430986de0c220dac1b50f3d0f5e1dc87708737044c26f8289050e22ac02443538226255a1a8c0270de21bbc36586c505e611ba1a7c0f900750d361b7810100110c5e219845a862b288c22d4311886e18da183c2f5060d0ae61b68306826313140898afc80c3131408989451116048c15c8134804f009c4e7402b88e6044c262848a805300a439b402791ba009a014c5d105ea212c556874a804f0e6c4298317062a0c440158029004e0d441a9834d069e0184323864f10ae213c2ee85b90e1e248428284ff0f761c445b740618736214c1a78317062a0c440158029004e0d4c1a6880107ae215c321884f0e1e0f642cb85bb0b7a16fc3b087d306f2018453d8b7f093e08c40988846893f0de42158473137d0f661a783d710ae190c427870f10021d4c2ec834f07ae215c321884f062e0c54188802b0052009c1a9834d0e561ccc46a86d907b22dbc383857116ca13cc356811312d2209a1ecc39b10a60d4c1a684ff097615c21ebc801073616e42f2885307ae0c5c18a8311005600a4013877d077e0ecc413876106f20f641c78c3d081608c45bf43d986f209bc46884b3108d0f5e1cd85b911e217921a7c34f10ba247c423839b10a61b6c257870f097a12cc427882706da0f5c2a68593039a1dfc0e18801086e1eec42b8b390bc90f5e43c836d069e0f642c9877f037610c41eb874b061d0f6643c836d069e12842aa849f07ae0c3c3a583d912050f5e1a78013060a00ec1eb80d30652101c232487986da0d3c5b98307061a0b8443a85550a9a00ec218832890eb164c09684a68e9b0db421682f510961d2c18346db869e217448f88470736214c43c884f13de10cc42b85e510ea1d343a9873d10021b6c10f824713161eea43cc34f10ba0e6c429891f108e13fc43c8857086627ba49bc37914f50f5e1e783d7071921d61cd85e515be27da42ec317062a0c440158029004e16e42de89e710ad0d3e1a789368e17044c0d3434f8e160d3c3ce836d05ca133422d8a09107f0fec194470b908e20fc234839b062e0c54188802b0052009c2dd84b310ba1c2c3a785e510ae21d441383b105f21d841bc8c0c90eb0e6c41f85bb108e12cc234885d0e161d3c2f28857069e1e741b6845b00120fec194854f0c6e01345f8483f8736214c1a7879d10ea)) (q (ReplayFast.packedGroup 6 0x24d41b641b5825e0604431801f09e6070c502412f893e060443182510f4216ec044801f09e62e943f6882b09721764395873511aa23140da810f038609f43c085950b22217c5948a470a7a11a4433825b0932173c0978117197506d65d287ed044a178c2dd849f105612e42ec872d0e7a18141ef82510f421cd446288530302218c0448373174a1fb43c08b29148e219c12d85cf180e07e401d8bdb01ba117a0c0c2510f422e943f6801f0ebe205c281849f0b7608944a887350e5a231439e82610dc2097c36d4089803e13cc5d287ed02a61d7c40b87d70b7e02240c0821f04a2091c3d0880503fe23840cc892d034206d41338950836b07fc3af8863055612bc25c859506da20aa0ccc25d03fe16fc0e985e30d761af435f86b10e7a243410481970c0a25445e584d9066a12cc18d41818fae007c0c089451299065e11583e48303043c044801f09e6060425c84b31056217c0e18aaf149a19640bd8067190906062b28ba50fda1d7c0c0880503fe21720c0c785038e043c00f84f301622e3a044c01f174a1fb43af8817013a2014123801f09e602220bbc87d129902760e985e303fe089412e8181017a1bbc35486a70e8e1acc35d86050412082c1588335078e1364223809d0cc50546219839c8113043c3c281bf01620b22011c2531255007e0448ba50fda16ac43285e3003e201411286030e822434011884110c5008e00f8805093e2e943f685ab10ca178c00f8805044a180c0448153027e008c433413f900a0894131856a8047070c0118cb5097220ac63688468047154c352401f803e022409f802310c502c60bd8173008a213a011c1c7048e043c5f0817b171e01140588022827f06fc2d58865048e2e943f682c3059204fc11587a118da03fa09fc25b01120b8c2d58865048e2e943f685e30c061cec3a086b10e0204fc02284df109e1f0c381413f82f605dc0848115027e217c5728208803f16ac4328ba50fda178c044832103320b8c00f835d067e05443d0822b130206840da8805048e239c0bb8197058506d63f685e30c061d04486884082a302240cc82e30b5621941958ba50fda178c0a88805044a127c465856f11521f5a0a8c251003e0d74044819905c606d43eb85bf0f0208042ec87330db215e40d0872e803f02240cc82e3065616ac4328ba50fda05443d083170fae16fc4658805003e08043c0401f803e094417187ed0bc6176439689710e7a18041ef834905a225640df8a3692b3042408a8c9d10bd232e2df81d30ebe205c24f825d065d0c5e0a887a10112066417185ab10ca2e943f685e3036a2014112849f182622c443385bd10b631b4207831682a302241908ba51196054440249578b7e1f5a427c0d1109d0546123810f0f0a06fc0b9819702a1232e5d287ed0b5621942f181990456180c3a0890d011221061718bcb0fae2104454c5d3021e048c6318b31099621264bd878085c712ec25b887d10bd06660448863033222a442484af05c521265d287ed0b5621942f1821f048e2014431808910921654264849f196922a61b3894f06d106664318089109206642c8833f115106661908ba50fda16ac43280891196007c3d0822b190e155c0cc855510ce05cc4f68109022a1d04649885e9197330c0bb48498386218a171c84910be045440f8ac709720b8c4154849897a20ac0e18a548b57094c04485198c2e18742f685ef16ba24d420640898112266c432448588fe2784233870e81132e943f685e301120454290852d0a32218c5ae85ab0fae25e44028225090a04544bc88050a42218c452816d026a048c420c49f0add12162f182250c061cec48c848509a213144158b3b0762219c5b5885a8b57022408a8ba50fda178c2d584af03ba16fc10f8247116207fc402482782ce1e022d5c0890a42218c296851916ba2e942d587810fda178c1008bfb0c060ecc2b7873b10b611cc26d8b6b10cd16ae044852d0a322d742d5882710ce2dac3734827974a1fb4044852110c609c43c085bf0402209c2e8867e8113022445388048f87219c25d8ba50fda178c5f68c130e7614263c0831f90ce08041d9897b0fae216c09d81758baa1422044c08910c6217c5d287ed0bc608940ba88670b72001425d8203116105d60ba8347067a14c442d8c6d062d05d65d287ed044a178c04488630c061d0448685fd02ea217c5ae84e10be632e43eb85cf0c620c7c373c85b0a630ecc3c0431f98da10ca0bac31f064e14c2044c1750fae215c1e0808910ce17d43e188050dce232a3e1c24710911b9e5d287ed0456215c1e081750fae022443385e30c061d1c4628857093e1b9a394c3b110b51b9e2e787810bea0ef4481842f108102265d287ed011208ac4f68747118a0a0c40280050406098c48142838386043c12386e70f0a197414187c281132e943f681530f4206d44028225000a080c1318088836b09440da417590be05d44338c6d0e51253e1dd882a8e53215c2fa8565174a1fb43af842f0e0e12cc3c082010e52217611282aa82eb1e0442b89350b7e217c10081750bb20ecc4bd84d70966216c2e882f5155905d65d287ed04e2043c42b85e30e561cb435389190e7a2a8c2e1860113da045c1ef8175045630143d0858710b924d61de87808e071c0c42f492181261e82481c231147d23c62fb8635042e253c31b48dd8b722a2a2e1c423085e) (ReplayFast.packedGroup 6 0x7c3df84f30a3a21941178183105612e424f87da8307201424f802d100a007c3df851d10ca08bc01984f30c3e03c4146878118da0ecc26b836d10b60ffc1e787a10012039c08180cf01a22f344ee87d6806700cc3c0406f885e1c1a030c4f30fb500ce01680330406080440280610fad00ce0168113016e0a34485801f00de219c3ef85530616282c402803305ed01be016890b10ca044c05b828d09e6007c3df806f100a329408b8123144a06f43eb87ed13da2834551406f8bba16e423987bb13da1cec48c83b312f6135c42d83d1049900ce0168473084200cc2888b5d0bea1fd443687d48067154c3ef84c1170e21fa016c01f0f7e00cc037802d0bfa060c402849f05aa128443342d5845e217c2dc8005187217742b3873b095e12f448c882b077a0db41d9885b05ea0c1c186887505da14f455486210846116a0c1c02d00de217c019801f0f7e060c3c082d510ce16e418f8567097a20ac1de879f0cfd0c7e00f87bf006606f401642d5805a01bc019801f039a17f463684c90f12154c64a85930a720dcc26f8886837b08cc11487a1037a1fb2141c5b90acd060e019806f0f0208043eb89c500e620ac03c8728805b1e04432806f0066159463682d510ce00b414187d3100a17b441d8182805b00cc037886505aa219c264856510be087c1258255047e20143d087ed030600b441d87d708ee15342e9812309490b5626485eb101a1c1c3fa842f05aa1dfc44a42838aca0a0a180c40d10f107ce1fe840d16b902ee07c8435001102d61b68433069a124c1a7800880df1e0401980b503e602ec402806f04021f5c5778c0717b600ec636810080df02ec40281f3006601bc41584d310be12cc23485bb0bb21cac46a831f0b2a164c279853d0b12126408487a4817731b405a861f0f02007c101830b14c607cc019806f105615941b688470fa602ec309842f08b507ce05a878100de20ac42f84b30b7600cc00f87bf03421dfc0e6880504060c2c0f9898901c203bc073836d086e194423041f3844208b40f987ec816b1e04037882b0066217c43380f106021f5c100832d034207344028269016a171c0778962865b31b43c0803300de20ac07883010fae080443384d310be12cc2dd801f0f7e0db405a88470b2620142708371053a087c125856710c903c60e780f08603219c037882b10be12cc2348033003e1efc63680b5100a073432e829d058e0c0407c810900e902d63c0885f096616ec0198565003e1efc10185d90e6a1cb4462873d187221940c180b5107617b43e9431f80de20ac0198c6d06d90c0610f824b035e219216bc4d3039a29aa141c7d30bda17bc05d848f16b908e611488b6842b117c19d8008829f095411f87a114ca1fb206cc3bb086502d612a823f0f422ca43f6406f877e1e02021c10d05ae1202019c85f003e1efc4318501097601bc3f680430fae16fc18080d910ce00cc402882f04d207fc002897306ae23b4432822d01de17c405a4033803e1efc01987a10f020804475801f10ca17c41aa823882730b0c162880312a603342fc8215029e289206cc8630fae0c0425d801f0f7e140409c8283100a1b5414088f105860364401428390c617dc3eb801f0f7e06ac5e581ff0e6a1ccc46286d90d3a0a0c2b987a111e2086429e8c8b01b2235c21e43018ebe205c11f823d046a21943d08805055707fc343413990c617dc3eb84bb003e1efc0978805105e2f2c39a88c502720a0e3eb81ff04b60abc11688b50f4104e63f486e6825f08d4140829c808701bc3f68043025e09ec61a82c50ce2200a097c863100a007c417804300de1fb442f84bb0f7e14040978867000a080c4fb872d0e661cf436c8c390ae621942a18c2500aa01ca097c2910272222a021c06f0fda217c00f821f047e08d44328805105e04bc12d82910086219a097c86311160aa44338995137a1bb4627406f98da01bc10f886310be12ec00f87bf0a020cfc097824b10ca178c0a2873b0e821c0414182ab0fae222c2348c3308fa0434085830103420b1c07c81010f0200ec603831e860312ec3af8981065a0c0432d42ab8bc612ec41342838976140445882ab12ad04be037886310be007c3df8805105e127c141812e867f01bc10f886310be007c3df825b067e20144178357025f219c3c0801f0f7e080c09785fb06150d5e002820302a90cfe10f88630976007c3df8501049621942f181450e760cfc433850918250cfe2f184bb0a0205de14388270fad01be42f8c6d02ee0a74037828b09be200c08082c880df218c14e831b0fae074c12d84bb003e1efc43385e90b721e044dc87a1044e08044fb872b0d4e1ac448c835700de061c58d83170c490c6e32e810111250c5e0e985e90366082c34d83c90dca0b72171c0870da10a7616182c501f2200a0bbcc6d10be218c00f8805105e05dc14e8780855712ec48685d90b76222a14ec01f0f7e080c14188670616298c05a42838442098c0aa417790be007c3df8781025f088425d820301ce0ecc15b885b0d7a1afc360873d121a1b640a289f70bb21a24432886714c616dc29e89c881130c9c20c401f803e13cc044886504a61462044c01f174a0224097871105062532097c12f1009045608a87a8825f04bc00f84f302ee04bc0c08088836b15542a9829c8303043c09184c9038604d2097c8a50302218c09781b5038f))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec3f2878f148208040a78741121a1cfc1de864f111e09cc4a881d0829f051453f864f111d027604e8177054607142fe865514b2219c3c7806b081606f204ec1c514b2219c3f287af013a1fec0a788a10f990996285860883a3189c44241c591221e3c52c8867127e30dc40981770fca245405382550c221fec3d7825d03a6291c35d86bf0d4e24340e2888519720ef45a741c58fca1e3c0e2887314b2219c5ea873882ef29644338177122a0744125889083a329644338177032607f40e8425f86da29aa0fec78f0e7e0ef40de81f386da0fec16b41d182ee29644338915046a1fec2f182470f9a087c3f2878f0402223c282856f02ce12bc25d84bf110a20e40e3c11305ca11cc24641bd87660e3c1bc8872813b089404e419394b2299a0bbc81314b2219c3c78193112205dc1de840882ef204c0c9889114b2219c52f87af02ee1fec3f2878f04ba080452386bb0d7e1a9c486868b10e61e3c39f875317aa223c65c888483271f940bb87fb0f1e29644338b93077a02743d7818380d6102c47c409d8bc609743c7820110ce20943b680e7148e206435e873f076602740cc873d10e6142c3028379110a0f7c44d417794b2219c1bb8ba50f5e1f340538891029f1f943c782011482296443383bd029e1afc48685d90e7e0ecc4688885197212cc3b0414f8fca1e3c1de822d01ce08045208a5910ce0adc0fe8265035606a40a78741121a176439f83b30ec223442598884829f1db4334882517de0f9427e8c6f16f9035e26481231065033e17e8bb08067102430a402d846208bc11287a10f7e121c3f6402189a60ae200fc75f102e007c3df802110c600cc25b85bb019e2014417802d10ca127c05fc5d90e6a231405f8bc6805b033c4028781040600b41ec801f0f7e044c5aa87ed044231b406b87a1029e13cc4bd861509a2326c0f9414f8042007c067882f100a218c01987ed0e92219c25b8c6d01ce0ecc15b885b0d8210cc2e686d9162a18c2067c02d019e251c43240cf98da00844318033003e1efc0168113144a1fb40a287430db21cec48c85e30a0a12dc067814f10ce05dc1ae85790ae2068429e8183009e137c31b41838866114c42d82c70762137c1b7882a82ef116c21986e6829f150c599857108460d7422d40cf805a00844318033096e007c3df8113144a1fb40a285a50f421d0c36c87470d1e1cec48c8bfb0a0a16ec3af83df019e219c2a18b4119662c6c2b881a1035a096c13a82c70cd2237c07086df00c61e0405483bf06620d8a067c02110c600cc00f87bf005a044c51287ed0bc62fec28284b702ee007c2fe8021005a00cc08985a511762c1406782c7089e1e0447d8a3912f5033e49c8311100500ce00f802d004231b401980d7019d04c612087d6819f219443187bf0a0a175c3f685e3045205140678747118a1694402882f1012248c3eb853d0481033e4318473095e12fc4158113016e12343c08343019d036607e803a81af026c1ec8651164d00ce016803308e604c2019c7a118da00b42398021003e1efc2618113016e12343c083430066219c2dc80d707b2251c28b8805105e20ec101822d01ce186415b823f0d761fb448c85e904c6188c29e824110c21f5c156885a81af130c23980cf8a6e1384430867e806700b408980b708e6130c24683430f0231b4010801f0b961d140198537117613842728767048218c418187d7086e1194100803b0616040440240338b96044c05b847307b2145c2da838316b900860c98805093e00b4010851d032620140c18867003e1282010c02d099e00b40c18867019e21944288193006600843eb85cf00a2153c08988cd130a18a456b8b5c819f064c402849f0306219c00f85fd094100ce0c18867005a16bc2fa828d006622e205cc25f0d89025e24483390b1500ce267802c804300cc0c18867032620140a7885b0172008401681ff0b9a10cc1c0839d07420be41b68009019e13b2010c0210f420d2c016402181ae00b404b828d0172026c20d88650306219c0a7885b0b9a064c402801f03fe23843f685f701b220ac2668021167e014206bc0970172026c20d801f0306219c0a7885b0b9a00b45c18b5d0042253a04bc0b90136106c0c18867029e216c2e681e5032617d4505837f0872155c1f6863501ae025c14d40b98306219c0a7885b0b9a07940c9802d0a3a0f64428861704aa02e40de8113099e261402884190aae2b5c14d80db158906f62e683fd08660c020a7c78103ca064c62f88050306219c016801f037a219428e83d90c2e329c3f6868b0d4e1aec0a741bd83ca17f40414193805a00cc0c188670326133c0e6839b058d064e016818310ce064c2678c6d01f200ec249845313c5064e0e8804704ad060e0c1802d0066187c08984cf194a07340c9828d037a20ac17c83b10776216c1bf842d19060e720dec1bd005a187c08984cf030632940e68193051a107c01980f10f0225140f082010492015c02c87d700aa197403a82c703f203e406985a908360f720dec02d0306107c432801f0f7e06f430f8113099e32940e6819309e627b439d86a7144a1fb408b80330b821f6c25c882b15461e043eb8c6d076601d41b680bb10b5064e245858d033a2a5a0c1c183005a0b54266861f0066044c0d381c703250b56019802d0306187c08984cf0922069c5f381928307201401985c1005a) (q (ReplayFast.packedGroup 6 0xa8c5a9891503a21e821accc6d113e0de4487433587c200ca170c3b1076e0bf41df82e08633175418c42e18f022c943c14043897a010a0afc65f0dd505660af815913c107ce11385e9182a075c171419987b2104442a40d981ee03620c1c5ed18e501861b682d680631dc403089170061041e1b78013061902ee21987e9069a137a018c03109f901861dc87be806314643b888d900621ec410081830f9206641b681070f6a193c2df83790e9a0cd405d87cd06b20ddc3e284b303e60c045e0845b0dd20b842168c8911c615443e580610b2107ce0c187c90332041c3da864f03e50dde1b6876317aa13345354353955a270209cc2350271060e3b883bd020e1ed40c187cb049609ce32689c68307136401887b10ee2060c3e685dd02ce13fc46887c483071dc408387b503060ef432341838332041c3da818309be0d3421984a08307060c2d885f50be632243a58199080e0e320c1c4a10b9a0de446b81830c6a13a421c81b38e9629ea0c1c5cd1769051e13984ff09761cb4458897117c5041e27e81b3033213f421087b909421d6c01887b1020e1f140a387cb0f6e1e4415587c903fe16fc1b6874d0966176439a88c5066a1f341348182866b190c21982070f3a0f2422d418380621ec40a387cb03fe240c3b8410787ae1efc28c83d70f7e041c3d9844707ae1efc3b8818317aa2362103c643132d060e17281990306101c6448a07030606642038c89028e1f2c01887b103fe16fc3db875b0a221f2413384d90bb106ce08383770f65060e0c18199877a1dc20c1c3d70f7e1d8c28c414787ae1efc20d810780621ec40c18207020e2bfc3ad87b7018627343e5410780621ec40c1825d03a616fc0ff86bb0d4e07ac48c86b103320cd41a987cd0a1e061c4f48541020e051c350869903650d4e0cc80310f62060c35f890d066a32e43e2875b0f6e030c3e5825d03a616fc0ff86bb0d4e07b403683c700621ec40c186bf121a0cd465c87c503320d4a1e3c5cb07a200c43d885bf0bb212fc56287b90f820ebc1d587630f7d0cd60cc875b0f6e00c43d8818301861f2c12e81d30b7e07fc35d86a703d6246435882a30f920f1c3e685eb0c7a154c383833513f610bc5058486878f074c287818713d21374083869e866b17ac31e898e833300c43d8825d03fe074c0c186bb0d4e1d6c3db80c30f9616fc0f586bf121a24642ec8951096612e424a87c90f8a1ee428787cd0c7a100427e40c383fe16fc12e81d30d761a9c0f686bf121a1af439e86b10bc6089405e820b0c0618140618199078e0cd4346432f8bc609740e981ff0b7e21744588503065d146621087b8830700c43d884fd04ba07fc3b883bd148e060c3c8450986da002227ec3d70f7d13b61dc800489b312ec25b86270f89135e34c867289ab0df450f442187621f0417e8b2487930fec644435186a20b721a9c353016d09ee1ec861883d3193c16281e9058500c61eb803083d303e41ac40f1980e0eb2018c1e90ee200c40fe88d8806307a426a87b90396004c01887c506a60f22018c1e9039600c43df891504961f2c11a87b30bc603c4445821f0ee20ef41d9839b075a1f043e687c906f2175426b40f183d21efc143827b0cba1f343d985e90842087c12582bd0f9612841bc85d509aa1ee41a588d101e21f143e484d794d22b7439d44d5877e1dc2250c8d90ee10d2e09184cb0695100610684cd05ca104c2008a09191112263278846890f0ebc3e0448190060e6a23bc64509261ba42304453822e2bac091418b892e126c0c5811a87270b441c9444786ee1e42210c9150f7d106e05387b283d31dc40f483bf0f7107a61eb87bf083607a220fc4091061106e3b88069077a102447c41e98f6a0f5c3df87710406106c1de806911a207841be8109071e0e441fd82d10e9607a42dd871683d3174c0f4441b87ae1efc48a877104b20fb61be83bd081629ca0f4c47703d10f4628b8c48863f1004509420f8c26083a00bc019002e074c18f43c989a204f21cdc64707350eb6327839b8dd20b1a1c1c65d057a03c21b8cc6b0289035606a83dc869f174c09184cb03ee0d2e142865d10062a3219fc52915210cee5a587ac86630db422e432d8d860ac218fc1d70cc105461bc85cd02a10c6e31886350c52182c0cf8a76862306a40d1867286030db423242ed84d2024216ac36d0b150ae611a8944855b1e043ba83770edd0a6e14d823509a90a6e5cd87e6851b11cc2454275931a23920e8c3b5037b19340de4193839a064c32782c28327193c18d41798c9e24f20a7c52b02f2195c204409d86f61a12044c78f0772219c04e80891122064c0574089829e044c442810f0f9a142c084878f011202741018589024629141d98872829f1e3c1dc891d10cd022640985a5102602740448891029e08d40e885a903be01544d641d191820272044c813013a1e3c49f89470496219c0ef8a5b00b2015403981d1075a21cc2ea85b5125e11e430d8321011107461258949037b0c6c14e414f9026305c0a781bd03a2223a0fec5d50cba2acc3f541d18c9e02743c783b90e7e0ecc433836d10e6245405d81fd038b076403a41bd813a1e3c2b281bd0f9a14141dc873f0766219c43988d106f204ec44286f3126506f63c787130772219a0bbc1231489053e1de878e813b29644338177038a027440985a5122a1ebc12382350f9a) (ReplayFast.packedGroup 6 0x1ddc0ff8773037a07643c0801b0f1e18a453189b500aa01cc49784790c2a13a41db86310ef6112c2288722837b060c011801b14c60414019837d0b6a138c48f870d0a6902ae082878b004600c40ab824b0eee06ac10f801b14c60abc35f890d01561e042048639031a1e0c2de85d909761cc44eb8786815704143c580230062060c0ab824b0eee06ac10f82af0d7e243400d8a630f1e0eac3c184330c6202ac30a883b0c72083a055c01b0f1e10cc0c181570496298c30984e10155055e0c1801b14c61e3c30b8619134620ec3c084e102ae18c42198ada82af17340b540238306006c531878f0046094c28d89de8037002c3bb824b037a060c00587770496055c3c381050f161dcc14e825b04f60f7c2068411081220ec4d9876f0f0208dc30b81d500620d5427084e30eea2c1c11385e90b721d5c3bc82cf0dfa1c14380831b12321a8c16c801b0c4605942b68336859f0edc3bd8c310996218456d427b80161ddc0c1824b053a096c0ab8787020a1e2c25d85b90eae1de4500859f0c3a09ec2ed89b30eea13cc4cd81df065629441a181d3006201a403387810ede0edc3bd831b09ea30c4241847f09960b6c2d0846d059e0c1c0f982e307c61e0c35b842907990c6e11381d30dfa1c1435889190d4630540638187002e021c2e481ad02c909ee084896d0eed060e31f864d0f1e0336005877681571ddc005878f08be116c027833d06520c6c2d683dd019a02ac081415784f6060c41d41058c92030c3c7800b0eee055c082420786da131c3be417f87060d2a082ca01049604120abc0c30f1e002c3bb8649081a20ec4d985131179030e0bf80c3081220ec3c0820713e21e0c1b68156818717ac32486190c920dec2918513065210bc22d85230a260ca421786490aca0dcc2bf863709be030c3bb437b8c9226620bfc64902fe0dec289899886f705fc324856506f62a1420b88ef0652161c061842f08ee1dda1bdc6490bd605fc1bd86310af626621bdc64902fe10bc1948523133105fe20487811076081c3c184d302af0ea43bd40c38f16055c1da85130a460ca4309800b0f1e10bc06141578a26148c194878106f6184c34240c3876e10043bd402783a609740ff82250bc6030c158875d007e055c01382090d9e05fc0d8402783fe16fc35a86b10d561cec013452b844a0cba28ec11313f9143608b812308d2121c4be82d1061d121e37e88d509360bbc18644518c520d6417d843319890d6609184cb0091025e28f8096839307240184319898e2182173c5eb18cd04462dd85bd022102ce52982950165053e0348ca3006104460918a450f0502be2bb803081231cac48c85dd0a9209ac048408b86fa2f3c242400b81161e2c005853f015e0b4418c40af822214fc30f814f03fe1dcc03480ae829f002c29f808b0f16044428e88d30a2610241dd877b18ea1e1c2dc8bcf0cd504463c6808b0f16002c29f81110f0e028c0a7877305ce0c6649b802085cf0b9439882f90631053e045878b02221e1c29f85dd001616e40ff84cf02261c2c0a784f30a3e22c419484b906f626843bd414f891612444c3806905ca0b9c4dd873105f22ab2088c1110a1600c42bb853e8223002c25984690bba14fc36b86030e821c0404acbcf08fd008639882fb113e0082045c00b0a7e022c3c6852b0f0e1b5c04a408b801614fc088877504c62c6c3a886d9011612dc2a1868907b504462b58565001614fc30f82a30be215043b9823f0222195c1ac86190b4a185a088c56b001604443c385410ee614fc0a781ab07b7266c018414f8be214342798469096e150c2b98b2d0e3a096c4b8821704322b2c2bc8450822317c42b5800b096e159429f861f054604440a78409006206ac11f83db14ea1dcc1348b2c87b710242f884b70a1a2cac2798529165a0ca412d848704321cc417c83db1165169627188d28af310242868c7109e6146c194847d05a20c7a2b5c5e90eea177437f45418b7207fc134880082231e2c2a0878d014614fc00583bb0a8612dc3bd8aa505ca13440188111092213cc5808c128a83187c15186570a7e150444f83bb06f21dec44d88d30c2631d22a0c27b0306234a295c91f0a7d148612980308a3b20c429f45198a4200c2286c4090c3513f62dd8a6081e719ec34980f289b30f3c00444ab8bba074c13882290a96328410544a1845209c4304873b0e8e1ac4351801702c9121e1bd889a822b0454018438d8c8e17d4217838c89030ee43c3444791d200c2222c7830772216a210c1110061106e282857288030db4321845a87c31cb439e8735118a1cac48c822f0b7e09a42ee87db11ba285456182b1168a14341e1860e87af074c13889e887a30db422288e287930c0c22d43c7886e120213bc6cb0ce5000e0018276871b0d344b5424f86da131c18341d589e6140430b824f006107460e8876f122a0ee43d041d183a21eb42f187a709fe12ec10f81d50f26059c3b741d589fe12ec3b783b307720efc3d187a10f360de4499813a83a30a8c5a981d10f260f1c472872b12321a9c0e985bf0aca0e343d785eb0c8207544ed8c99122a0f241e882c304b6137c0f58101008e045c20c895d0cc90f460df88030cca106407c43c9858a23d416443c784021dba1c6c1d10f26285c3d1827103a616fc58d850f0a7a1dbc10088e50e561a9c0f5811709560dde1df879a83a3))) (q (q (ReplayFast.packedGroup 6 0x10141be85b5151e01243d384670f36042425e81ae80e71e5c50787a1122a008c0b687ab09921e540de85fd02e21e4c2e9888b024601cc06b80db036a00dc39b84a486770de437b41718b7e07fc12e81d311ca1cac35381ed00da283c3d0876f02560de437b837682db1eac3cc8759067606040798793004e1e52011ca0f0f4224543cb816d0f4e008c27f817101e61e545388741121a071e472819184061dba0b8c0230bfa071c50787a1122a1e5c3cc8759037a06ac0b887930b7e07fc05f402382da1e9c3cb8a0f0f42245410f87ad067608fc0d5879503221e4c2e9888b04b60e2c35f8c2d00450e2e2e98a0f0f421e5c48688e50406008a0c8c1910eb905b63cb8a0f0f42245410f811302da1eb419d8b5507b206ac3ca84050f2607fc3ae88c911c905b60898a0f0f42131414681c7122a1e5c3cc87590bfa0e2c079816d0f2a1be429581230f250e2e08984c508e6283c3d0848d051a0d0c2b28915037a07ec46f838b06f6166a0e3ca0f0f4212bc25d84bf0f4e071c3cd4171941e1e8448a823f0f5a05c428287970152222c3d78211079610143a087a70e0212ec04543978b72177429e85550c46096c1d643839352221c2fa8c1c86f7174450b87a286c30304423429b8536245212cc06904b10d0613f810106810d5639d89190a1d0b3e3c68213877221920e0c77b077220aa0d3c4cf034d06de25984bb0302005a056c2cf042602b404781b703810d2e3eb83b90ee502ce240885e806302cc018415382a619920ccc1990061024e0498030867b1c84018433790ae00c2195cb89006106060c08030816302c4018430b82a60c2a191c153105d0c6e3f88030860f1c4c01842e78f0a00c2171c90900610b860a9857485b7054c1cb427d84fa00c20edc1db00610b665a18030859f0c8c01842b3925200c214ec361006109ee5d4803084b3293401842518a4a00c2123c979006106560a981948477054c57f41b7836e00c211bcad30061084e56a8030841f2574018401d803a00c20b4c169006100960a980248297052c01841fb82a614da0b6c16d006107560a98538837f06fc018414d82a605320e1c52d006105ce0b9803082f705ec01841c1842600c20dec15304b105de28a803082df149c018410f82de00c2079c23b0061033e0e080308183070c018409f821e00c203fc251006100e61238030802f1e2c04f8039101e151400b4039807222343c5807f002e06f43d583b90406039c118886301821f8444580a9174a245412d8211111e00c420285dd153a2062060c78b0772218c01c888d037a1eac101807f002e0794041888f04d2240c35d83bf0766246441a886f0cf2237201cc0390f1502a6148888a80ff01fc3c540a7914e00c203fc0a900fe220423486f3007222342dd8017037a1eac41080a7101e0ee411885d90e5a25c439e8177047600c444e82e1153a043423e85e50c120ccc65440839142020a053c0a7002d02a600b8203101e029e11a8176813f0ee4431407f87722c0a01cc0170772029c43140178f160ef40ea80170fc200e4091888b069620d452283b110dd00e60fd807f106a1fdc0ea80170fc208dc04f891b0e2623441be888d0062220401c8a9d018101fe1df878a802f07ec03481fb041e0df400b80cf1069005e0fd81d503c204241be893f111a24541238031041e2a7444087f70bc609ec0e985bf054606f43d588210ed21a141c883df07f61d2c303873b0e8e1d0435889190d1e1c044f0842b111e09c403f8913002e12840638187040202a401f80f2813f01a40fd407f80fe08043c5407f83aa07ec48a8247006224fc446827b0fee06f43d5809f00fe1e2a04fc54b09561aa404f89aa84f708dc3fb42538c8e0a1c60383c709d508de0de87ab044e08ac018899b111900e601c86f3069d07560ea83bd0f15083e48f81fa83ab07543c58177877205da0eac1d503f72aac43141d58aee06f420f8258837b1e2c1dc83ed10c505de48a886282e32e940184149829200c20b2c1710061046e365869905e6046c24e4157924200c20a1c3790b9a10cc1d0412b8ede01c43d1412990d200c2082c40906f20f42055c6a712322a8c31181170959017600c8c6d0047008c4a04051835612ec4c440238032227c0bb82a3133600c4005878f0bd6006408880230212044c3c382e7148a0eec23c892f022e04ac094877b09d201743c5863d00a1017623484b30356140461887010e3e121a011c019003707840348c6c803304143c5818300361e3c53180230062055c10f824b047e1ddc3ba8143003218cc055877303f2301c445855f00ba20a2055c1050f16006c3c780230062055c10f824b0eee08fc3ba814303fe09740554143835617342e787830ee61d741d586bf0f02243465c873111a21e1a00cc25b0306055c12587770036298c3c78105015607fc3b982970032050c47f89a71076157c30a86310a52058e21783288287016446f401982ae092c3bb825b015607fc3b981050f16006c3c78629037a1e043c38019028601640f041438976044408483b700ba1dec0fd836f002604ac2864019804600c4082878b0f0e140425d801b0f1e055c125877704b602ac0ff87730c5200f40d5823f0eea09543b7821f14c61d5c3bc85b503aa078408484850e0a231435182b302c6059407181410286006437a41d58306055c125825b0156) (ReplayFast.packedGroup 6 0x2c4c17980cb04ed046e1d983bf077a046c31c872b0e5a235448c873d122e053208dc3bf04021f44034891511a2078410f87dd02122ad205dca9f004607942a185dd060e14141198cb31722180c0d681a50e76235448c811b16662c4c36e86f101960d8c18982dc806f0ee41de8647003e00dc1bc85cd02a20be405d838d0be606ca01bc3b30aca04bc3f781630c721cb439e81450072096443584ff0b1200dc08488f30045058e1d983bd0402094c3ec412f877a191c097414d896e16ec2ee88010a86304c5998ac3059a140c1e180cb06a102ee32380ba820b12ec23a40c38bb20ecc25d886a813b0ee433f407190b601c43eb40738032192403983b9003d01ce03983fd013901ce4bf80730c92030c1948369020a13242ca410581860ca441d864903760da418a85968187192403985ed0c2e132432480730a9a13c42c6818f02d208fc0a640818ba20bda039c0730c9208341f7883a80e701cc324808106da030c204830111c6116c082881a8187192400f83b90031020632480c302c60ca4291883b0c3a09541b4852300e620ec324859708b6034c3bf80810205058e03980890c920c842898335003e13b4237415f901613b442f40c38c92030c28985ed1179050e2a88568818725d4125848f065101ce0618073081a105a039c14300e60ca20a1c0c307fa105a061c52300e6030c0b189d90801030e291807302c617ac32481e712f60062039c6490bd6144c039801f0772030a07fc7cf0fae01043f0406b80d6008a078c72d0e7a0f945f789710a1606bc20a860307e604342ce844908f9036e1bc8c7e80df01bc04440bf8816008a05ac0ff004502563c688710d021fe201bc22b116d008e50787a1006e1eac05f80230546036a01bc023054602543d68b5300461eb43258a0f0f4202d430b86190a2600da05ac0230f5a192c50787a10bda310c01b8cae812b0254472872d0e7a02fc3d380b50f5e050c4c5809f01e1050e50789170f4103c604a88e50e5a1cf405f87a7016a1ebc011898b048d02d605a80f1075e1e8a078c5cd0046191450787a101e2050c2dd817902be1e6c5688191183a05c41b38035005e0b5c5018244832317344ce414381e2008c0e685cd0c8a154c2648a0b0286325409183830f2616fc0af4179877602d20afc09511ca1cac353802304b60a04143879516d21e4a078c5cd141e1e841bc806d0742008c32285cd00da03c456881cd141e1e8421c843b183a05c40af8553099232520b8c4d30e960d9c4f1830f002600ea0afc5cd00da283c0af87a081e3008c0e685cd0c8a0254472872b0d4e283c3d0825b0502137c14387950f26074c2df81eb022e03c421c862f0256050c0afc2f91249050e01181cd099232544198c1c8257134c0f740f18b9a241a05ac09511ca1cac3538023141e1e8407887930b7e02d412d82810f2a074c0f6806d028604aa05ac76f016a10cc45140b58046191405f87a7012a239439588d5141e1e8424986370dd214f42a984fd016a1e8c28482f081e3008c0af828701e1057e0e68022816b054405a82f882b3193c1a081e8812b1dbc1de8023012a1ebc3b782010f26301c143839b039a094a04ac023012a193c3d58159017e1e9a0acca0f0f42008c151847b01b7074414d4095812a1eb40b880bf0f4e05643a087010e7624642858a0f0f42008c151829b03a21dbc3d58201039a1e4c06d81e1021227841bd84c901ae0e5c0bc8c9503a905662858a0f0f42008c15182390535025650787a1127e008e3cb81910f2e02fc3d380950f5e05c40e3872d0e7a30e43d689f3004612cc39986d90e4a1eac324815f0e5624642dd8a0f0f42056431285db0bd2268c11f879482b3008c04a87af13e605640708797017e1e9c0b881c70e5a1cf461c87ad09661ccc36c87250f56192450786510846117a0afc797017e1e9c04a87af02e2071c396873d18721eb4131815e82b31e5c0e38735118a056415a8275012a1ebc3cb825b017e1e9c0b881c70e5a1cf461c87ad120208ea0acca0f0f2e02fc3d380950f5e05c40e3872d0e7a30e43d689f30ca225c401184b30b7605640d5832d0f56098c324859f0f29057e12d89b6812b27cc0af8171017e1e9c011846909661e5c50787a1038e1cb44b8873d035e1eb43288094835f08bc1324095836a02520afc3df035e06d41088171017e1e9c011846909661e5c50787990eb2071c3968971032211fc23e866f02160ccc0af83f4842305c405f87a7004611a42598797141e1e641dd81c70e5a25c439e847f08fa0434199801108921b2437583f7045e2fba0dac171017e1e9c28081b50f55071e0e38796835f283c3d083df0dc606ba0dac171017e1e9c279850b082e1eb20d7c7a307620ebc1e2831307820f7c0b880bf0f4e008c23484b30f2e283c3cc8759035e1eac280819111ca1624054872d021a0fe44b886eb195211f20d7c171004602fc3d384b30b761e5c32181af0f5a08bc2858191116106be4cc8513143905c650780af0f4105b6199866281d327b42ee862311ba0f0c07440db941e01a43d040bf941e247c3d040a98b7612dc041c1ab017d01ce31f8032809301a40ed4023941e1e843cb8799122a087c039823f0f5a008c3c981ff11ca0bb43d780830edd008e3cb8a0f0f422454039823f0f5a008c0b687ab0992087c2e980a91116048c3d78211102a)) (q (ReplayFast.packedGroup 6 0x2e2076c4ed00090196032800481d3001440240d987721dda064c093102102f6268851c817308043e740ad8756201a049c073002d01ee06c802280ef197c1884071885e022202fc3cb0356249a02cc86b0fba015e1bc8a94806318fc044402f86d2311a016c68507120fec12f402b8b722be2005c60b01110016636802d0056002c0028089102e1d7c00f86430c7e005c432849f01520a72016c0050112007c321863f10ca127c3f685e3001600b40158017096e16ec40b875f196a176427b85030e6a1cb4462873d005e008c0cb86db18b2098405c402f8056005c3af881701520caa015c031001600140448057005600ba01fc23d004500be23985cb0b6a016413d402b800a02240058031005e007c02b802b093e00fa015c4730b9616d426182e3047e017c61d821b0c5a12940ca85170055015e00f800b00ae21940898905016d015e02b80170fda002c239802f0062205c3af802d00e21cec3a086a7121a02f43eb85310e1e0e0442d40718bc6180c0a284f30229015e00f802f001611cc00280890aa60c644568642805f127c00584c5129e11cc017842115f900be0028089005e015a018c00b000a022415183d90be617d400f8b5d0c5600c4231866d0982147c146887f0672049c2c74031800a022415185f7003e18ac00583d910ca17cc2fa8b5d0fda190c018882b0f7a13cc0e18a7106461d1c462831d026100c600280890bee007c32180170c56002c1ec88650fda205c3af84bf0a5604c2005c00b0062127c02bc005011200fe1858780806b27340114031800a0224636802e80171e0400580fe805f18fc00f400b8406217c0028089102e1d7c15185fd003e002c00b894d08c612ec01787ed0bc60894538832f020a15bc3a087d70b6e16644bd809d0e0211f417a84330e2a0b441ce85b1111201ec0098308805f17f400f82a308c6005c0178005011203cc2fb821900ae076a017c0f3000a022440b875f0c160a4414987d70556008c03380fd0061002e00f800501120ef432140058546187c03885fd003e19543298565000a024c01780ad0fd90016038800b000a217c10185b9045e30e42b3894b0e7612f448c882b013a174417a83810f8e0e743eb8423172900be15180710bfa187c00f86530aca1954049803e80170a8c03885fd0c3e007c3298565005a002c101847b0bba16e440b875f099e044c01785d911621cd427988c5130e00d43eb88df00ce008c61f8902806b17742dc85d90e5a1cf4302872b123209a41f080e8805f0a8c03885fd0c3e007c32984cf0e16044c32a800b005e1f5c1348035097220ac1b6812516ba03b42798491130e0ba41b6809d085a2a041ce8077060a1dfc09b80c90b1d03b6038802d0016080c2ee860310321cec07080e71232008c2e183ff08b900d615185fd0c3e194c239881f0afa25ec18c809c805f044c15180710bfa187c00f8653005e207c2be8240805f0a8c03885fd0c3e007c32984cf0e16044c32a84b9105601d40928035005e2d7421880ed10b617541bf807b074103b61d9800a80e3219403887ed01da219403887ed047e04fc048807301fe005c0a58155045a05ce4dc802282af07ac2d189a506d504fe432807119821fb207fc3db10c903b642f811316a901c6038822104460396195802280e301c4048c3bd001501c643280710306007a038c865003e2794131807110be0d5c1ed40718406007c4f2826300e21d544628b29185a008c0d5819880e3080c03982a3003e279413185e90b72188c59d853d056613142398241035603fc15786bb0d4e136c2a585d100e100fe0a5803f10be002c151801f0c3e17f432985650fda089413185b9102e1d7c01387d7036e17641968735012203b407288c5036230b201fc5fd0296002c151801f0fda17a4112813f0c0a187c32985650caa098c2dc88170ebe11ec07487550e9e23144868b49185a0ac42ec81a1007e25ec25781b106da05f42c78a97088d052e101800a815b0a8c279851914e20014101813e8127005c00f8643011216e403988650bba024c279857d0b0a146419b885f000a080c0568741121a17644bd809d096610b447b40ad8c06180411883df02ad024e0798017003e190c04488c301e6005c00f8643011216e410180930bb225ec04e84af06da030404f858f02f605cc0a58911022a0d141274093802e024c011807310ca080c00f864301121cd4462890304d21f5c4bd801700e6219400f864301121774396873d06da064400282030126008c118860303021812049c0f301260ffc20780ad065106060798735118a0f7c2ff80930046039c48182b704b60684269809f030208dc2c7891102e5064607985b90bba1cb439e872b1232205c00b847b005a1334210848b05b2181409285af01d22d7412d86fa831f190c044411b8ec60b942668a0906520c942d9811a830f169c3014179886602220b8c3b910bd059601c81bf02c905a62aa819b094d058e13c869111190566435867910bd054611a8158829b083c0df8a3502c902ae2d685b30bd202aa063c2710a962a8c06381870a1e0d6c1cc8495062d04be14f897a8237101c51040cb87f602ee2038328806f116c1b283288003000408d803680030ecc1df83bd000200de01b8088800312dc2dd85dd0a86245410f80390a0a32cc30180bb035a069439d800108e2235448c84971666) (ReplayFast.packedGroup 6 0xf7c2ee86010e8224344fb81f5068e057c3278061068e01bc0fa802109e60f7c2ee86010e8224344fb815502bf03a41db83ab02be1ffc194851101d9057e0ae80ed02be2c2c40384b3109507d603783fb03ea193c120c10f01d107d61fd806f03ea21240aa810e83eb0fec00f806f0252043a002c3b9000901be02b81f500dd0876117820f907a1762037c06f06da063c2c9836d031e09d41108223009a00220fac4d300dd03c607885d880df01bc1c280d080df0d1c03785110652063c1fd801e80df01bc0e0806f025e07a61db878083ab20dc1db886482ef05e40c0823a80df0fec1a3806f02ee0ca2037c073068e075427084e500de0be439881d982f2060447e406f831e01ba0cdc17f04f105560468057004213cc1ef819b02aa003c567419b80e6064e097878c82ab193c0e68154811b1324046412980ae01e2068c97b0a5d0236046864f00ae0d1c03981cd00f2052c55b8327025204b2046c05700d201e429d405780e615f4046801f00ae043c0db834709c20ca41e983cf0afe0edc56d819b0382060411b80d102522922087c3b90199015e039834709c2015c0ea811302a201cc1a3857d09c2023419483cf003e14f41ef81dd043e043c1dc8adb0f1a1dd46628ac306aa1dca087c4e100e60d1c02b81d50b02043c0db81b311563292046c4e1068e20fa02bc057011a00e40c9408d80ae1464046419b80120f3c194408d80e613842be8021068e13cc1ef832907f6096400f80b301b20b3c1dc80ed046204440d98609096622ba02bc5190b0213842be857b068e01cc046819d00ae0ca41fd801f01b203b40cd408d825204d2010c08d0af61604039834709c204a409a819d004215f42bf807300ea20fc374814b09b22ada0cdc8ab036504a608981d5013d02360468021068e01cc03a864f039a04a437484590b26133c10781d503360b9a094c079039a193c039812903aa0556267811302590236010834700e60c9c03a864f039a052c0468ab6829702d412482c8811b0084046829e81bb07ac0f4803a811b01d403cc4d306da193c49d40758172225c3bb406f8992064411d82250896037c14740578dd204a2016c18f051601bc1944021868e01cc016802101ae0a64060858104820752010c0dd00e601e4016834700421464288832907a60f541fd825901d2077404d805702aa019406c40578a2214642678581026a267c08f821d04860692010c5bb01ba01cc03c802d068e13cc1ef813d0966008419481d507a60fec06080e900ae14f42bd857d026a047c22982430e1205fc4b88237096a074403a81c080af03a40aa80ed01b1008623484b300e6052c27984e509c2138c0aa85dd0c021d04380847d011a0b440748057004105560c78292827b1e1c101880a825b164c09e837300290376039807902960d1c27983df084611341e7844b0652035c27085bb03b2164c3bf80df0442037421a81f505f604b4186815483b301cc1a38079079e0ca428880d7029613cc1ef84d30b76108c175815502f200820aac5dd0c021cec48c8a8b04b62b8c398414b9992204203cc02d039a064c087814b050a055414c82f903b20f3c11e85d500f20e041d142998992048c09a41d9832600b40a582bb0cba0dcc32780088297073432782c7075a040407c811f00ea179a087c64f03760b1c1d6844f036e088a016c14b0326043c1a38073005a044c0ea402d8296064c1a38073064e00b455b8248805b052c0c9851109c20734327837d03b20a642c3802c85330734327859309a62ec214bc78d054a1e1a0a5c109068e01cc14b83fb017e0ca428880d702ee0a640a58811101608cc152429982fe063c27284e1044a08ec0e8844b04ea0a7a14bc34700e603a404f811303aa1394270808d031e05fc11d817915b5023604680d8852b0a2c11d429382fe08ea107c4d3194a0754541820e85230ee43bd428b830a060c194428986060c7a06ac0dd01a9091619d82450ccd0a1e25d8688850306040bc890680db108c036887684fb131c16a427b87f61a0a13cc1a50449091606e8244803b004c1b7801d00a509de138837084eb1dfc5f8426582ee0cf20dec36d0602134c22d80d300e21dfc53c874a8137026c0de426181361062081c09b0839026604d8102804b026c012407f81360262011c07f004503de07b802281fb03f4011425f881e008a12cc3ff004503d607a8022803b007401140fb81f6008a12ac25500450926124802280cf019c011408f811e008a129c61f0885093e30f82a0848b187c21f42438c3e158a11fc61f0ac108f630f8440811318ec044423b8c62022211bc635011108963198088844718dc0444221886e022210dc647011108462ac8088841b156c04441ef852602220f6c295011107ae145808883d30a2404441e7852e02220e8c2990111073e21c8088838f157404441c3850202220ddc287011106de2ab8088836b153c04441b38aa602220d8c62f0111069614880888333191404441978c7a02220cac641011106462e58088830b17d404441838be602220c0c5cd011105fe2e7808882fb17dc044417b8b8220020b2c5c50485058e165844882ab0a1c0bf413f8bba188a09bc4f9074d04c604f81648257073c0954127839a1222092c4c10cf90456267870a816301340584105818209f207fc47b02c5035e2e980d681e7061459140b98406)))) (q (q (ReplayFast.packedGroup 6 0x20400e4023804601ac0ed401d81b203a4017801d076e07040678179198a0ee40f7822f0a161dcc03a803d002e063c1b680ed0012116c0d080e107be2e7201ec5bf045e07dc1c38146803b0364074802f019e007401e8017013e074408f8a4901a1038e07680d0807b0364074802f019e007404f81d1023e0c6c01d80e5077207bc08884ff097608c41f8860901a21cec3a0801306b22354380813308d211f408b82d109360bbc184401d81d20ee40f787570ef205e40c0877300ea16fc00e8017004e063c3ba817d02e205dc11b803d0a7a06cc12d84b308d21764395872d11aa1cf424c811901fa08c419680e305bd03f607e819f01a100761dc87730eae1de40f784bb055614ac068801d0ee903b61b6813b108d033e22283ab01d1007607680fd019e00720fbc4bb09fe083a06cc0d9039209420e8c1d115b1047e0bf811e839305e466240d98eee072401787cf00ea07dc06c8031031e204410b801681b3036410c8409045609440bc81d907922f02128c0890eed08ae0978776843307dc06c80750f9e1ddc0e4802f1022085c40780d50111085e11985bf0ffa0efc00341f781b202fc3bb806b138202261d98806801705e40c0817d06ba0dbc2b8853d001602220f3c3b901d105c60bc818102fa05dc0b882368393027c48e80d8823f047c0f340d981b203a20cdca63006214844d140bb86da02ec3ce883f08b502ee03880bb013105be13d83290e96101c1ca40d38a7a066a037c06f04a201c422d409986020db4069809900e201140e481b506521d2c0b7834881ab05e414083790f3a07dc194818507f6035422f804f013107de0c181b502ed072613281c9065107d60da8221089609920f7c0190f1907b64b8873d10b1067e0c7836d00121194110807104be008419481b50679066e0be819a81db008c07681ef007505c60cf81ed007505660dd817f15661ba209dc00f08b5046e2d984a88167138c270886080bf17bc5ef402f805e220c02f880b123601a405940c7843e00e411a82da805f00bc3c3406180c21192017c17100be202c01783bd122a193c15e8881018e1f74000888a811f25dc047803a818f017c40580c70fe608d40fa40c7805e017c40583bd0c9e086c08d822b018e00e40fa40c7910208042f1827102f62a74240812f076605644d8402f80be202c0fa82350fe604ec0e982010b7e0ef42f18039043e00bc4408a9d03ee05141d988b10e7621ac09783b90d4e1ac448c82f510be031c0ec402f80be202c1de81f5007204bc02f880b039a17f403c84d3024e13840ea82e1065200bc26a80b282770ef402f880b0fba04bc1dc83b310be21ac1bc81fd02760d341b780010d0a10b416b888083ef220454e856e83eb120448a885e82a704045db413d82a60982054c0671235017e059878704321b8c10b83fb080e0ca4204888307be07d40fb82a30f0e04f412c805f05160e1440e8765025e0ecc435837902f2199c2da80a909d22de40bb405f83ee1e1c07382a3027a085c1fd84070652102444181f503aa0f7c11685b91586017c09783b30e8e1d04440836d10d62314486837912062ca415b85d904d21fcc0d084af0fba17e42c784e915290966151813d0f0e08b412c8ac307661d1c43588c50baa300448142598f0e060410cc3b310d5085e1de878683f305fc0d281f883ef1e1c08dc0b3042e0ef408d41e783ce07da0fac0af016507be0be81ed03e903b60be81ef01d9085e03580b283eb1c64047821883bf0f7c22f41d5804214ca0d8c179046d064e4c987f882cb06d4194415d8366089204ac0950ff20974408415788e6064414681fb0422060c0aac4a302ee0bda0a4c1bb04360b1a076c149042d0246441883701220ee43c640918c4e2192015c0910055012610f80488123024407640ff877a0332076c41f01d9023603580bf138100ae6648193011a03b448b802a810301ac08d402b8b7200ac07f832d04b609a43f1878d15c60e92015c0810b72176439a88c50e5624643c681550ff2098c0158b1b065a2d7c211888d01c202fc198415580d603be01f81de810316e4040832d01fe01ac077408d910603b425d84b3097a005c046883681df1e34077811b817e23e207fc0e70f19023604680d7877a1e32046c74d074a1e32040c25b04d2222c3f14061804200242c883cf047a06c202cc0210b1a115c2c7402180e61594279802100de07d4007876b104603fc128888300b2018440880ed017e033407380810e9a0e92040c22d0b7212cc2c4832d1312042c086826b04da06a437a406182520166039834703ea003c5b184e10aca03fc441825100de008427981d5017e05540398837097a208c3b585b91022176439587350e5a1a9c48c88c512e2016408b80810fc6018406b4081845a09a40ab82af0562141c0d181650ced01862dc84bd0bb21cb44b8872b11aa11a463482ff08f901662dc8073106e12f42ec872d12e20164234847d05a20ec449b887080b313244c880811065003e1a381f5004201bc27983df0bba18043a0890d13ee0164007808d00de016409780cc801f0574007405980c202fc010806f09e60f7c2ee86010e8224344fb81f5068e046c094825909660ca440584e509c608c406680e707662f3402c42598e9a096440383b3019909663a684f30652035c066815f8462039c1d98bcd0fb10186010806f09e6) (q (ReplayFast.packedGroup 6 0x74c02481f0802300bc259802908d200440078031002e140401d803501ad00ee0078011077a00de12483b512a900c61de8199006212cc234878d0a1600d61198c6d113e0de44984031849200c40e5880301ba03d4162403184920b0c01882c88053298c008824b032a003c01a8029015100d60ca8a63117a144c0ca8a631402234c636403181f60372014c915006d008e5e789e0802301840088727001d0046007802f006a00fc11680eb0022159428083bd0ef21d5c01184630f1a013c1558c6d0e861dcc36c8915050e034c04d4023804601ac3b985bf00a10046007802f006a00fc00b80110052142c06b4029805203a401881b300d201c2018c02901d20bf411684690966035c03e8075113e24541be8bd103a20712014c38518d9004600b84d305fa08b40758a63032e0ed4074806b005212cc2dd8011131213cc0d0805f0c2a163420981648053065c53184d3032206cc018823b025601a406f803b005209d40b482890879004611680eb08d212cc2dd85c70b122624196872b0e6a1cb4086815b034606a401e88d50d1e25c41ef83e9001a11f430a801105a2148c28986c700ba19d403180c5014101ae101802300e900f62dd84b308d208b407585c7065a162439587350e5a042c086815b11aa1a3c4b880a5001a2c440628076806b00d401f800f005e00f400b806101ae142c117806f18da01ac03d84690966315a03ec5bb096608bc285889d0b8e32d410e810d0e5a17842ef83e702c607b203dc06b036601c6014889e80df01bc035853a80df0344074402986f20c640148390807b00bc01f800f00c2035c25d8501045e31b4035806f01de0ef401e87750ee604242f188c70246291444f406f845e100c084803c80c3003c1de877680bb2864194404f87d6259a01fc00f0037027c00d403d80d6078201bcc990c2e04f430c403183220572011c17f00b9003e00780230496086c0a980dd14c6086c162807b0446113c30c4027805e12ec00b4023801e00c410d80230f1a0ecc438818102f208dc0c28183004d008e00780310436037401b817900461e3201bc871076607ba019c181036100c6007803102b205240df81cd007e005a018c031001e086c01b8017039a0eb40db8033044605e439840378062003c10d802f00de00f41738233007e1ba402782230a7a071c1068037030208dc2d885db14d21cec46a839d05de13f201bc23304362b6c01b80cb003d013e3748233043605e42278037957a13fc25d8adb003e00dc23480010ee61dd40e985e30472061c3a083750e022f2201fc02f097600c4007821b058e0b140d088030442088c29e841b0e3a1cf40ef80c6807b086c09c4031801e086c06e810100c200c443d8016806300fc0188233005e142c030800f01ba04040f581bb0386086c25d804f005e040401e807f07aa117a027c181009e085400483df06ba18243a186d90ae214f414a4061801e037408081eb100606ec0e1802f043605e4038803f00fe00c401e801706e6018201ec1530a16087c25d803d00fa059c45f407d8bc6226201ec16b007a007a03dc2c5058603e44fa406f843602d412482c480930824105814101e6021426b403f801e086c0f58803029500f603e895e806f064439b81c702421ae2019c1b700f100c600780dd043600e40a9402796c60ee4013840710c9009e01b812e80470d34097401d8322060c1088224801f00bc06c801d001e298c0188073081200cc4d1801709e6087c25d8023033606ac00c820301ce0ecc02882b7004e16ec35e818d12e2022c3ec4027835612ec2df81ff1972014439980e10db22c3c232402394c600c412a89a2801f007401e800f0fc605fc1be8915010202bc04d817d034a07e42da888b109a13ea007c00f004e007401780d9040608c407380af004604bc0608bcf1139008e285801700de06ac4938c96801f009c00e838501b202fc011806b138200fc00b812f031e01ac05f830102de020c1ca8af5137601ec0da85ad001e050c112403f840600bc25d81ab01761af43968bc7018618e412d888b1579008e011801c807b03640138203005e00742df803d009200fc11680e700de063c06a83a480df014400b403f8092007406c8027007a080c01780bf00d6270401f8017031e01bc41b816f09a60db41ca81b5037a162a037c3bf004d00fe0358501097632e4395872d0d4e25c404a803f03c604241c9848280930364013803d0b7e080c00e802301ce04bc04c8049031e0db40378360809300bc00b804909760cb204cc1e5029e064a01ec5bf01b2009c101802f003a0e1404c850b045e00f40738051002e04bc17e80c109662f2c078872d12e22c42060c36d031e06cc13e827503aa088422d40bb845e142c39e86030bc206bc5f78971162205b442c40998b7e080c09782fd004608c400380170182063c07680bb03ea0262003c1470596001a013c01d01b200bc3c680270ee605fc057850b045e0df40418915013605f40d285b51116119c03484b317a1020e05f806b071d009e3ab87790f1a00bc00e838501b216fc0ff80270106005c0c780cf01aa1cc417e80f1096606cc13e81d5106103c611780f0819f0e143bc87570b7e07fc0418017031e02fc03589c10e620db4180816f01ee06d413a40838976020a013c0d90f1a1d5c3bc802f003a020415580271085003e00781bc807b) (ReplayFast.packedGroup 6 0x15c1484037804e03a400f8077006e193c3f68039057e005c0a281350e76045c3538aa2805b06cc264818f00c20db4023805f0059007606e801c80c3020c02981b3031e018414540838322014c0d9818f02a902060c8817905ea286a03fc00f18d901660138058806b014c265803480fb00ac00b400d801a0242000c157000101ee0d3800080ef0ae4000407181b60002037c0bd000101b619f800080c70f640004061812e000202fc1250001017608a800080b713140004059816e0002029c4730001014646f8000809f095c0004049820a0002023c84500010116051800080872bf4000403f994a000201ec947000100de4a2800080631234000402f89160002015c4cf0001009e08980008047134400040138a0a08cc4f6400f923e0002006c47b0001001e3c082010fad0006000809f048e00f400080ae800725840fe40018006000417e829e800700041df81e8800300340018013010208cc0038003001a000400780130bba008c2b280270b7200bc2808a690e762464015812f0766059c1a787d906f209bc126846717a100ae0018007001a0204000877b09960d3c3b9802b0a8a1dd2015c757005e003c00985dd004629a43a186d9005614042b280270e821c04588873b12321ac435385b9136209c40e9804f008a075c3068783010e0e646148031023a06b434b898106be1ab2000c3850026008c023823304520004156400d800600341de805c801b001c00780130bba008c2b280270b7200bc280854308d2010c46a891917a630bc006842516662c4c1798189084e1b3433481ad172e0ef411980368007001c00780230aca00bc2808027002600fc2ee800310561e04024834f0fae059c100821f046608a44fb87ed0e56246405a84cb0b7202742e882f5008a014459b404980061e0400780230aca00bc009803f0bba010c02388d51232087c1198229013a2f4c5998b13016a1fb4177842304b60e7c160805b13060142001c00f00461594009803f01a2004c001821f046608a405a8049099602d41dc8adb0eea174417a80510582041c13f40518396200c0dc84351732023a024c00f002617740118565004e00bc280854308d2010c48c8b1304b60b040d0841b174e1c741c38c788007003c00985dd004616e40178a690e760ee456d89190006132c1a785d105ea01143b9825b04e21dd411a813900921ba422a812102360e72024c00f0026008c01785dd14d21cec48c85b90996011412d8049058214f4401843511ed000e00780130bba00bc01183b90eae1de456d8a690e76000c0ba8772809300bc00780130bba008c534873b1232159401385b918821b4c09f403f8bfa0ed4129801e800f003c00383bf0199001e01f800f0026008c2b280270b7200bc28080cd007a0124028812f0766201c0468233000e1f1c05c4051845e080c6094049870a004c0118565004e003c2a18047154a08cc1d9808d100d00f6120800e804b0efc3c64013802600941df81ee8057008c0078565004e014401740258776004e01e802b0092017c41b87e303de0ee4432837d0766020c43881fd0202072c1b780130d0a014c2038024807b00ac0248023001e159401385b900be20dc02c88650a8a1fe42f4827103de08041d985d902f600f4438405f80560124125864d00b2007c13989428057003c01588110092016420f80e880b301241dc81ee80a3151c63b404f8046003c017846b026d011e00785dd004600bc53487410e0214042a184690962231c1548b9108fa04340d682a6808b17745458623084614f447b4003801e1774011802f14d21cec48c88c705522c4c085810d035a000a021c02f004612c400785430a021bf438d873b186605844f6403590c202cc254819d047d008e00b8035025e008c022864f0086018400f4045806a04bc022800f006a00bc2858023008603a4027874d008e08cc4c58747118a0224101890304b6222c0af404f808603a4022800f006a00bc25980470466262c141874104061c0402740478046010c04080e880870ee401ac045001e008c023864f054600bc0e68151029608cc4c5873b12321dd4028801f00c21dec1d8878306f200d4264839700b21a1201ac00f0b7200bc022823313161d0425e82830ef21d5c380873b12322354358850b0bfa11a414b804308fa042c16982ff006a062c10286950d5d01460118047005e0114007864f039a052c119898b0e7624642dc85dd070a0edc3bd80790a7a188421180e2808b005c011800f0056032402f805100c204bc02240618046193c039800f06da01e4093812905c21384180845b0e9603e45e0823c80af05440e6864f06da081c03c8127138a0b1c02b855508c2037c127405f877201160f78023808a0ed402483bd0f02008c02ec069075e0df40078bb10f06174412282f506a5008e0178233001e29f43a087010a16008a028c01f0c962192027c37d00d207841c8810905a213ba024c3bd009100d6113803480930ed43c08047127e1e32023c0cd001d00d60e9827107ae00d4287403d8e560bd401e4045807600fe07f800e807b2464353827106b6152c055806c807709240b9403589ba07ca014c181030a073c11b4011813e06fc01c82e70592070c06e80b1008a011c09884e70299003e01f802900760044007872709960ebc1de8c6d0f06199c17a8379039e1a1455481028063))) (q (q (ReplayFast.packedGroup 4 0x72016c02d000600a400e402f82f200cc11185af0b061604017402d805a0096018803d004900c6001803d106d00b6016803b000620b400084b70bba01dc05382330a0a09dc0b38774805b00a400180170c9e009c03e807b007e0734096802380460002014c0030e4d007600082f90e620764003401192322cd2003c12f149d000e01e80030f1a003c1094003801e000c008821b003e2b6c0bc834d01ba00a401985af030601bc1944003801e000401d802d002e00c400383b9014e2b6c03b80030eea09dc3b94007800e000c00e4031800212dc4fb872d0e7a004c053402d8022000402e803f00f2008e0ce8242803b2b6c37340118022227a001c023004e000a008cc6d00d201c2000c0010ba6048c4678050801b019c02840018002014c02c800d0322018c46d806c801b0004007807f007a03a4049804108de0004007807f007a03a4049804100e6016401a80ac800301fc006800f000203a4068808115b5000602c805b00a6009c0188343005a086c008800112c200740fd400d806e003c43283b7001900de03f800f00ca00dc3eb87cf00860edc02387d0806f00dc10080cd006e00e4013805300b6003c02f8043804e014c02d800f00ae010a01cc00f000d00de007802700a6016c01b83b7021e00e402fc043008f016401a8ada8073) (ReplayFast.packedGroup 3 0xba000c00300020054009800f000a31b400c804503de00440748adb02f2001c2dd84b70356141431c8989041e22c439980e107be178c36c845d00161dd200ac0010006004c007800518da07bc07480e500222b6c0bc80070eae1de400a878b0c72099c662834a802b063c1b680488027000c3bb800f03cd0046001800f0481000e0128029003a000401680a7007600ac01185dd00060be41db801f002a004c0088730802b005c00a802b800200ec2ee802d014e000c17c802b00261cc400380118e760044459402b8052193c00b4023800604bc3bd40158006009c03d803f039a00ac02780230b26012c00a401d8006)) (q (ReplayFast.packedGroup 1 0x16001800100ea004400d800f01d20eac0e484448003000c0098011001e03a40028c6d15b6001c0bc80010f16063c1b6800908b60084423804d004e) (ReplayFast.packedGroup 0 0x3000a004c000801100d6009c03a81dd00a2003404d805503f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459738 : (runProg 6 (evenMask 217) (s2459738,get4 s2459738 0) p2459738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h44 h58 h60 h64 h73 h76 h84 h90 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2459738 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4068,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u60 Z1404 60),Z2361,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u44 Z553 44),Z4154,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1583,(R Z2565 u58 58),Z3427⟩,⟨Z804,(R u44 Z1829 44),Z2766,Z3778⟩,⟨(R u7 Z1135 7),(R u121 (R u73 Z2106 73) 121),Z2889,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4095,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1502,Z2381,(R Z3232 u64 64)⟩,⟨Z673,Z1605,Z2637,Z3521⟩,⟨(R u84 Z950 84),(R u101 Z1892 101),Z2792,Z3829⟩,⟨Z1182,(R Z2219 u108 108),(R u57 Z2926 57),Z3971⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4117,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1534,Z2434,Z3294⟩,⟨(R u7 Z714 7),(R Z1653 u92 92),Z2674,Z3617⟩,⟨Z1025,(R u101 Z1936 101),Z2808,Z3876⟩,⟨(R u84 Z1220 84),Z2276,(R u57 Z3010 57),Z4009⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z4135,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1556,Z2485,Z3322⟩,⟨Z758,Z1749,(R u101 Z2729 101),Z3708⟩,⟨Z1094,Z2030,Z2856,Z3923⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2335,(R u57 Z3111 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1469,Z2367,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4160,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,Z1588,(R Z2588 u122 122),Z3443⟩,⟨Z864,(R Z1866 u108 108),Z2770,Z3786⟩,⟨(R u7 Z1146 7),(R Z2142 u58 58),Z2900,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1509,Z2394,(R Z3236 u64 64)⟩,⟨Z678,Z1612,Z2644,Z3574⟩,⟨(R u84 Z999 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2796,Z3854⟩,⟨Z1196,(R u44 Z2225 44),(R u121 Z2935 121),Z3975⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4121,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1538 90),Z2450,Z3304⟩,⟨(R u7 Z723 7),(R Z1658 u92 92),(R u84 Z2680 84),Z3635⟩,⟨Z1051,Z1957,Z2824,Z3880⟩,⟨Z1224,(R u37 Z2291 37),(R u57 Z3015 57),Z4013⟩⟩,⟨⟨⟨(R u90 (R u73 Z476 73) 90),Z4140,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1560,(R u57 Z2490 57),Z3328⟩,⟨Z772,(R (R Z1760 u66 66) u97 97),(R u101 Z2738 101),Z3742⟩,⟨Z1104,Z2051,Z2863,Z3931⟩,⟨Z1362,Z2344,(R u57 Z3118 57),Z4053⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z4077,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1477,Z2371,Z3200⟩,⟨⟨(R u73 Z631 73),Z4167,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1592,(R Z2593 u122 122),Z3469⟩,⟨(R u84 Z903 84),(R u37 Z1873 37),Z2780,Z3816⟩,⟨(R u71 Z1163 71),(R (R Z2167 u108 108) u122 122),Z2909,Z3961⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1516,Z2412,Z3258⟩,⟨Z689,(R Z1629 u64 64),Z2648,Z3589⟩,⟨(R u84 Z1008 84),(R u37 Z1909 37),Z2800,Z3861⟩,⟨(R Z1205 u20 20),(R u60 (R u44 Z2231 44) 60),(R u121 Z2940 121),Z4000⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4125,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1543 90),Z2469,(R Z3311 u124 124)⟩,⟨(R u71 Z739 71),Z1712,(R u84 Z2689 84),Z3665⟩,⟨(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1973 7) 37),Z2836,Z3884⟩,⟨Z1228,(R u101 Z2307 101),(R u121 Z3039 121),Z4038⟩⟩,⟨⟨⟨Z503,Z4145,Z503,Z503⟩,Z1566,(R u57 Z2503 57),Z3339⟩,⟨Z780,Z1773,Z2748,Z3753⟩,⟨Z1123,Z2056,(R Z2880 u64 64),(R Z3941 u76 76)⟩,⟨Z1367,Z2348,(R u121 Z3138 121),Z4058⟩⟩⟩,⟨⟨⟨⟨Z264,Z4087,Z264,Z264⟩,(R Z1496 u89 89),Z2377,(R Z3207 u122 122)⟩,⟨(R Z649 u69 69),Z1598,Z2616,Z3501⟩,⟨Z935,(R u37 Z1885 37),Z2786,Z3825⟩,⟨(R u71 Z1171 71),(R u44 Z2177 44),(R u57 Z2920 57),Z3966⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4113,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1530,Z2420,Z3262⟩,⟨Z705,Z1634,(R u60 Z2655 60),Z3613⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z1932 101),Z2804,Z3868⟩,⟨(R u84 Z1213 84),(R u60 (R u44 Z2239 44) 60),(R u60 (R u57 Z3000 57) 60),Z4005⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4131,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1550,Z2476,(R Z3316 u124 124)⟩,⟨(R u71 Z746 71),Z1729,(R u37 Z2710 37),Z3674⟩,⟨Z1087,(R u101 (R u71 Z1999 71) 101),Z2843,Z3897⟩,⟨(R u90 Z1331 90),(R u101 Z2316 101),(R (R u60 (R Z3074 u58 58) 60) u64 64),Z4042⟩⟩,⟨⟨⟨(R u73 Z535 73),Z4149,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1572,(R (R Z2537 u81 81) u97 97),Z3385⟩,⟨Z794,(R (R Z1814 u67 67) u97 97),Z2757,Z3757⟩,⟨Z1127,(R u121 Z2093 121),(R Z2885 u64 64),(R Z3946 u76 76)⟩,⟨(R (R Z1390 u89 89) u92 92),Z2355,(R u121 Z3149 121),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4069,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u60 Z1413 60),Z2362,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z567,Z4156,Z567,Z567⟩,Z1584,(R Z2567 u58 58),Z3428⟩,⟨(R Z805 u76 76),Z1845,Z2767,Z3780⟩,⟨(R u7 Z1139 7),(R u121 (R u73 Z2109 73) 121),Z2892,(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4099,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1503,Z2382,(R Z3233 u64 64)⟩,⟨Z675,Z1606,Z2641,Z3534⟩,⟨(R u84 Z952 84),(R u101 Z1895 101),Z2793,Z3830⟩,⟨Z1184,(R Z2220 u108 108),(R u57 Z2927 57),Z3972⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4118,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1535,Z2435,Z3298⟩,⟨(R u7 Z716 7),(R Z1654 u92 92),Z2676,Z3619⟩,⟨Z1028,(R u101 Z1937 101),Z2811,Z3877⟩,⟨(R u84 Z1221 84),(R u37 Z2278 37),(R u57 Z3011 57),Z4010⟩⟩,⟨⟨⟨Z440,Z4136,Z440,Z440⟩,Z1557,(R Z2486 u108 108),Z3324⟩,⟨Z761,Z1750,(R u101 Z2732 101),Z3710⟩,⟨Z1098,Z2033,Z2858,Z3925⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2336,(R u57 Z3112 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4073,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1470,Z2368,Z3192⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4161,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1589,(R Z2589 u122 122),Z3446⟩,⟨Z871,Z1867,Z2771,Z3787⟩,⟨(R u7 Z1148 7),Z2152,Z2906,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4105,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1510,Z2404,Z3239⟩,⟨Z681,Z1614,Z2645,Z3575⟩,⟨(R u84 Z1000 84),Z1905,Z2797,Z3858⟩,⟨Z1197,(R u60 (R u44 Z2226 44) 60),(R u121 Z2936 121),Z3976⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4122,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1539 90),Z2463,Z3305⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),(R u84 Z2683 84),Z3645⟩,⟨Z1058,Z1958,Z2829,Z3881⟩,⟨(R u84 Z1225 84),(R u37 Z2294 37),(R u121 Z3036 121),Z4015⟩⟩,⟨⟨⟨(R u90 Z485 90),Z4141,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1562,(R u57 Z2493 57),Z3331⟩,⟨Z774,(R (R Z1761 u66 66) u97 97),(R u101 Z2740 101),Z3745⟩,⟨Z1106,Z2053,Z2866,Z3935⟩,⟨Z1363,Z2345,(R u121 Z3132 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u84 Z186 84),Z4078,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1487,Z2372,Z3204⟩,⟨Z635,Z1594,Z2594,Z3472⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 Z1875 37),Z2781,Z3820⟩,⟨(R u71 Z1165 71),(R Z2168 u122 122),Z2910,Z3963⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1520,Z2414,Z3259⟩,⟨Z699,(R Z1630 u64 64),(R u60 Z2649 60),Z3591⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z1910 37),Z2801,Z3862⟩,⟨(R u84 Z1209 84),(R u60 (R u44 Z2233 44) 60),(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨Z386,Z4128,Z386,Z386⟩,(R u90 Z1544 90),Z2470,(R Z3312 u124 124)⟩,⟨(R u71 Z740 71),Z1724,(R u84 Z2692 84),Z3666⟩,⟨Z1076,(R u37 (R u7 Z1974 7) 37),Z2837,Z3885⟩,⟨(R u57 Z1248 57),(R u101 Z2310 101),(R u121 Z3040 121),Z4039⟩⟩,⟨⟨⟨(R Z515 u9 9),Z4146,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1568,(R u121 Z2516 121),Z3351⟩,⟨Z783,Z1787,Z2753,Z3754⟩,⟨Z1124,Z2057,(R Z2881 u64 64),(R Z3943 u76 76)⟩,⟨Z1384,Z2349,(R u121 Z3142 121),Z4059⟩⟩⟩,⟨⟨⟨⟨Z267,Z4089,Z267,Z267⟩,(R Z1498 u89 89),Z2378,(R Z3209 u122 122)⟩,⟨Z652,Z1600,Z2618,Z3505⟩,⟨(R Z938 u20 20),(R u37 (R Z1888 u5 5) 37),Z2788,Z3826⟩,⟨(R u71 Z1172 71),Z2196,(R u57 Z2922 57),Z3968⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4114,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u90 Z1531 90),Z2427,Z3263⟩,⟨(R u7 Z707 7),Z1635,(R u60 Z2658 60),Z3614⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1933 101),Z2805,Z3873⟩,⟨(R u84 Z1215 84),(R u60 (R u44 Z2240 44) 60),(R u60 (R u57 Z3001 57) 60),Z4006⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4132,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1553,(R Z2482 u108 108),Z3317⟩,⟨(R u71 Z748 71),Z1732,(R u37 Z2712 37),Z3677⟩,⟨Z1088,(R u101 (R u71 Z2000 71) 101),Z2847,Z3901⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2317 101),Z3105,Z4043⟩⟩,⟨⟨⟨Z538,Z4151,Z538,Z538⟩,Z1580,Z2541,Z3386⟩,⟨Z798,(R (R Z1817 u67 67) u97 97),Z2758,Z3763⟩,⟨Z1128,(R u121 Z2096 121),Z2886,(R Z3948 u76 76)⟩,⟨(R (R Z1391 u89 89) u92 92),Z2356,(R u121 Z3150 121),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1415 u20 20) u26 26),Z2365,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z602,Z4157,Z602,Z602⟩,Z1585,Z2568,Z3439⟩,⟨(R u1 Z814 1),Z1848,Z2768,Z3783⟩,⟨(R u7 Z1141 7),Z2117,Z2896,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4101,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1504,Z2388,(R Z3234 u64 64)⟩,⟨Z676,Z1607,Z2642,Z3545⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1896 101),Z2794,Z3833⟩,⟨Z1186,(R Z2221 u108 108),(R u57 Z2928 57),Z3973⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4119,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1536,(R u44 Z2436 44),Z3299⟩,⟨(R u7 Z719 7),(R Z1655 u92 92),(R u84 Z2677 84),Z3620⟩,⟨Z1032,(R u101 Z1938 101),Z2813,Z3878⟩,⟨Z1222,(R u37 Z2284 37),(R u57 Z3012 57),Z4011⟩⟩,⟨⟨⟨Z458,Z4138,Z458,Z458⟩,Z1558,(R Z2487 u108 108),Z3326⟩,⟨Z764,Z1752,(R u101 Z2734 101),Z3722⟩,⟨Z1102,Z2048,Z2859,Z3927⟩,⟨Z1341,Z2339,(R u57 Z3116 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1471,Z2369,Z3193⟩,⟨⟨(R u73 Z626 73),Z4163,(R u73 Z626 73),(R u73 Z626 73)⟩,Z1590,(R Z2591 u122 122),Z3449⟩,⟨Z883,(R Z1869 u108 108),Z2773,Z3789⟩,⟨(R u7 Z1149 7),(R (R Z2164 u108 108) u122 122),Z2907,(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4106,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1514,Z2409,Z3246⟩,⟨Z687,Z1627,Z2646,Z3579⟩,⟨(R u84 Z1002 84),(R u37 Z1906 37),Z2798,Z3859⟩,⟨Z1198,(R u44 Z2227 44),(R u121 Z2937 121),Z3978⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4123,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1540,Z2464,Z3306⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),Z2685,Z3651⟩,⟨(R (R Z1070 u69 69) u81 81),(R u37 (R u7 Z1962 7) 37),Z2833,Z3882⟩,⟨(R u84 Z1226 84),Z2299,(R u121 Z3037 121),Z4016⟩⟩,⟨⟨⟨Z493,Z4142,Z493,Z493⟩,Z1563,(R u57 Z2497 57),Z3333⟩,⟨Z775,(R (R Z1763 u66 66) u97 97),(R u101 Z2742 101),Z3746⟩,⟨Z1117,Z2054,Z2869,Z3937⟩,⟨Z1364,Z2346,(R u121 Z3136 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4082,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,(R Z1494 u89 89),Z2373,(R Z3205 u122 122)⟩,⟨Z641,Z1595,Z2601,Z3498⟩,⟨(R u90 Z908 90),(R u37 Z1879 37),Z2783,Z3823⟩,⟨(R u71 Z1167 71),(R (R Z2169 u108 108) u122 122),Z2911,Z3964⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4110,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1527 90),Z2415,Z3260⟩,⟨Z701,(R Z1631 u64 64),Z2650,Z3593⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 Z1913 37),Z2802,Z3864⟩,⟨Z1210,(R u60 (R u44 Z2235 44) 60),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4002⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4129,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u90 Z1545 90),Z2471,(R Z3313 u124 124)⟩,⟨(R u71 Z742 71),Z1726,Z2700,Z3668⟩,⟨Z1077,(R u101 (R u71 Z1988 71) 101),Z2839,Z3886⟩,⟨(R u57 Z1250 57),(R u101 Z2311 101),(R u121 Z3041 121),Z4040⟩⟩,⟨⟨⟨(R u73 Z531 73),Z4147,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1569,(R u121 Z2519 121),Z3382⟩,⟨Z787,Z1799,Z2754,Z3755⟩,⟨Z1125,Z2064,(R Z2883 u64 64),(R Z3944 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2351,(R u121 Z3143 121),Z4060⟩⟩⟩,⟨⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R Z1499 u89 89),Z2379,(R Z3210 u122 122)⟩,⟨Z656,Z1603,Z2619,Z3506⟩,⟨(R Z940 u20 20),(R u101 Z1889 101),Z2790,Z3827⟩,⟨(R u71 Z1174 71),(R Z2217 u108 108),(R u57 Z2923 57),Z3969⟩⟩,⟨⟨⟨Z334,Z4115,Z334,Z334⟩,(R u90 Z1532 90),Z2430,Z3292⟩,⟨(R u7 Z710 7),Z1636,(R u60 Z2661 60),Z3615⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1934 101),Z2806,Z3874⟩,⟨Z1217,(R u60 (R u44 Z2242 44) 60),(R u60 (R u57 Z3002 57) 60),Z4007⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z4133,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1554,(R Z2483 u108 108),Z3319⟩,⟨(R u71 Z749 71),Z1734,(R u37 Z2716 37),Z3691⟩,⟨Z1089,Z2011,Z2850,Z3918⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2325,(R u57 Z3106 57),Z4044⟩⟩,⟨⟨⟨(R (R Z544 u67 67) u76 76),Z4152,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,Z1581,(R Z2562 u58 58),Z3388⟩,⟨Z799,Z1818,Z2762,Z3775⟩,⟨Z1129,(R u121 (R u73 Z2100 73) 121),Z2887,(R Z3949 u76 76)⟩,⟨Z1400,Z2358,Z3158,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1447,Z2366,(R Z3183 u58 58)⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,Z1586,Z2586,Z3441⟩,⟨(R u1 Z823 1),(R Z1865 u108 108),Z2769,Z3784⟩,⟨(R u7 Z1145 7),(R u44 Z2128 44),Z2897,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1508,Z2392,(R Z3235 u64 64)⟩,⟨Z677,Z1611,Z2643,Z3572⟩,⟨(R u84 Z997 84),(R u101 Z1901 101),Z2795,Z3837⟩,⟨Z1191,Z2222,(R (R u57 Z2929 57) u58 58),Z3974⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4120,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1537 90),(R u44 Z2448 44),Z3300⟩,⟨(R u7 Z720 7),(R Z1657 u92 92),Z2679,Z3632⟩,⟨(R Z1046 u5 5),(R u101 Z1939 101),Z2815,Z3879⟩,⟨Z1223,(R u37 Z2285 37),(R u57 Z3014 57),Z4012⟩⟩,⟨⟨⟨(R u90 (R u73 Z472 73) 90),Z4139,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1559,Z2488,Z3327⟩,⟨Z770,Z1755,(R u101 Z2736 101),Z3741⟩,⟨Z1103,Z2049,Z2860,Z3929⟩,⟨Z1346,Z2343,(R u57 Z3117 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4075,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1475,Z2370,Z3199⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,Z1591,(R Z2592 u122 122),Z3458⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z1870 u108 108),Z2776,Z3806⟩,⟨(R u71 Z1158 71),(R (R Z2166 u108 108) u122 122),Z2908,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1515,Z2411,Z3257⟩,⟨Z688,(R Z1628 u64 64),Z2647,Z3581⟩,⟨(R u84 Z1006 84),(R u37 Z1907 37),Z2799,Z3860⟩,⟨Z1202,(R u60 (R u44 Z2229 44) 60),(R u121 Z2939 121),Z3979⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4124,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1541,Z2465,Z3310⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),(R u84 Z2686 84),Z3663⟩,⟨(R (R Z1072 u69 69) u81 81),(R u37 (R u7 Z1971 7) 37),Z2834,Z3883⟩,⟨(R u84 Z1227 84),(R u101 Z2304 101),(R u121 Z3038 121),Z4035⟩⟩,⟨⟨⟨Z499,Z4143,Z499,Z499⟩,Z1565,(R u57 Z2499 57),Z3335⟩,⟨Z777,Z1765,(R u101 Z2745 101),Z3752⟩,⟨Z1120,Z2055,Z2872,(R Z3939 u76 76)⟩,⟨Z1366,Z2347,(R u121 Z3137 121),Z4057⟩⟩⟩,⟨⟨⟨⟨Z261,Z4085,Z261,Z261⟩,(R Z1495 u89 89),Z2374,(R Z3206 u122 122)⟩,⟨(R u73 Z644 73),Z1597,Z2615,Z3500⟩,⟨Z917,(R u37 Z1880 37),Z2784,Z3824⟩,⟨(R u71 Z1169 71),Z2170,(R u57 Z2919 57),Z3965⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4112,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1529,Z2418,Z3261⟩,⟨Z703,(R Z1632 u64 64),(R u60 Z2652 60),Z3596⟩,⟨(R u84 Z1019 84),Z1931,Z2803,Z3866⟩,⟨Z1212,(R u60 (R u44 Z2237 44) 60),Z2999,Z4003⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4130,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1546,Z2475,(R Z3315 u124 124)⟩,⟨(R u71 Z745 71),Z1728,(R u37 Z2703 37),Z3670⟩,⟨Z1080,(R u101 (R u71 Z1997 71) 101),Z2841,(R Z3895 u76 76)⟩,⟨(R u57 Z1253 57),(R u101 Z2313 101),(R u60 (R u44 Z3072 44) 60),Z4041⟩⟩,⟨⟨⟨(R u73 Z532 73),Z4148,(R u73 Z532 73),(R u73 Z532 73)⟩,Z1571,(R u121 Z2525 121),Z3384⟩,⟨Z788,(R (R Z1813 u67 67) u97 97),Z2755,Z3756⟩,⟨Z1126,(R u57 Z2067 57),(R Z2884 u64 64),(R Z3945 u76 76)⟩,⟨(R (R Z1389 u89 89) u92 92),Z2354,(R u121 Z3144 121),Z4061⟩⟩⟩,⟨⟨⟨⟨Z293,Z4093,Z293,Z293⟩,Z1500,Z2380,Z3211⟩,⟨Z659,Z1604,Z2632,Z3519⟩,⟨(R u84 Z948 84),(R u101 Z1891 101),Z2791,Z3828⟩,⟨(R u71 Z1175 71),(R Z2218 u108 108),(R u57 Z2925 57),Z3970⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 Z1533 90),Z2432,Z3293⟩,⟨(R u7 Z713 7),Z1647,(R u60 Z2664 60),Z3616⟩,⟨Z1023,(R u101 Z1935 101),Z2807,Z3875⟩,⟨(R u84 Z1219 84),(R u60 (R u44 Z2243 44) 60),(R u60 (R u57 Z3003 57) 60),Z4008⟩⟩,⟨⟨⟨(R u73 (R u65 Z431 65) 73),Z4134,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1555,(R Z2484 u108 108),Z3321⟩,⟨(R u71 Z751 71),Z1735,Z2722,Z3696⟩,⟨Z1091,Z2027,Z2855,Z3921⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2329,(R u57 Z3110 57),Z4045⟩⟩,⟨⟨⟨(R u44 Z550 44),Z4153,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1582,(R Z2563 u58 58),Z3390⟩,⟨Z800,(R u44 Z1820 44),Z2764,Z3776⟩,⟨(R u7 Z1132 7),(R u121 Z2102 121),Z2888,(R Z3950 u76 76)⟩,⟨(R u60 Z1401 60),Z2359,Z3178,Z4067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459738 ok2459738)
