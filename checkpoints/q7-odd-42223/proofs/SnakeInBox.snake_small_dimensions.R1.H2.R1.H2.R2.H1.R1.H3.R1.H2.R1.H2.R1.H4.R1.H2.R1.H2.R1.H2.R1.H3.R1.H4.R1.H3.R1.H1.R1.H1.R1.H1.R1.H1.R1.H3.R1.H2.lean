import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912908412) (lf 286725) (lf 286725)) (lf 7449468967) (lf 9003002018649834406036) (lf 1859795)) (node (node (lf 3288473609) (lf 13893173320) (lf 3288473609) (lf 3288473609)) (lf 549473243359428634) (lf 123709890928797) (lf 9445881521099197104318)) (node (lf 13745371906056) (lf 680003) (lf 59930162520101) (lf 3195211)) (node (lf 15235113123) (lf 1794243) (lf 13429720636300764741676) (lf 94568200896536))) (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 132504104607919) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 3422740499) (lf 15436734566) (lf 3422740499) (lf 3422740499)) (lf 16980123805) (lf 69825364451415) (lf 3195139)) (node (lf 981886983952621714) (lf 117111747322053) (lf 495453140528414758) (lf 3342687)) (node (lf 125906229436549) (lf 15906611405) (lf 139104127393965) (lf 139648178307096))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 6376104027) (lf 17114816731)) (node (node (lf 86321931657349) (lf 16107880534) (lf 86321931657349) (lf 86321931657349)) (lf 69823350956063) (lf 53332690051105) (lf 3326223)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 132506789404901) (lf 1474567)) (node (lf 1908913) (lf 12396644407632502292496) (lf 140203773485287) (lf 1966236))) (node (node (node (lf 647199) (lf 14227767363) (lf 647199) (lf 647199)) (lf 30239925518358) (lf 68725987057755) (lf 2089087)) (node (lf 47832447049751) (lf 7084410014100092207262) (lf 9445746397716005126304) (lf 3326247)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 14227767303)) (node (lf 59926672416811) (lf 14430150867) (lf 811091) (lf 138550008840236)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 1761367) (lf 16980549861)) (node (node (lf 5436219409) (lf 125357748158536) (lf 5436219409) (lf 5436219409)) (lf 12953542837) (lf 139103053717709) (lf 141304359002337)) (node (lf 10268876937) (lf 1728707) (lf 468429893160960036) (lf 3342667)) (node (lf 55528357404677) (lf 1679437) (lf 139104127639781) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 109963645616186) (lf 10000375941) (lf 10000375941)) (lf 12953460881) (lf 119311441764505) (lf 8389615707)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 16979959965) (lf 105785658223678075989245982) (lf 3293443)) (node (lf 2214846491) (lf 125908377247941) (lf 131407143297191) (lf 3285391)) (node (lf 10846928735012479320070) (lf 647239) (lf 9298240007367613317292) (lf 12483526714))) (node (node (node (lf 9740205138888510980100) (lf 116561118134336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12550824099) (lf 6376087635) (lf 2072701)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 69823216672815) (lf 53332488618016) (lf 3227927)) (node (lf 14966579351) (lf 57729259970569) (lf 16175145191) (lf 12482723847)) (node (lf 10994736874783114616866) (lf 123709085524113) (lf 9372022478413690945710) (lf 100067101294636))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 1499317) (lf 68725987057741) (lf 69827176546366)) (node (lf 118207768879251) (lf 35738356162593) (lf 6913040483) (lf 3178801)) (node (lf 123708011454621) (lf 745549) (lf 15906726059) (lf 15033171975)) (node (lf 486415151055323148) (lf 14430134419) (lf 2023669) (lf 12886376512)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 51682885550102) (lf 16443547829)) (node (node (lf 14027071633) (lf 14228774996) (lf 14027071633) (lf 14027071633)) (lf 16980074677) (lf 8265136760400524181660) (lf 141304358772929)) (node (lf 120407060603027) (lf 55530505183301) (lf 9003074085041039229092) (lf 3178845)) (node (lf 15369281699) (lf 6241755205) (lf 132507057823949) (lf 10201194520))) (node (node (node (lf 13221798021) (lf 117660227125306) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 123709622493337) (lf 8523833403)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 35738356244535) (lf 140202833862871) (lf 3227913)) (node (lf 2080595991) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 3187075)) (node (lf 15503515811) (lf 1695943) (lf 13503516619794991923246) (lf 13423050824))) (node (node (node (lf 13490069641) (lf 126456722931776) (lf 13490069641) (lf 13490069641)) (lf 99517816152213) (lf 14832853203) (lf 8389607516)) (node (node (lf 6641530511650192507012) (lf 126459138850916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 140200686117047) (lf 123710025179345) (lf 3326235)) (node (lf 53330676293663) (lf 468418346611146760) (lf 15638241481) (lf 548871)) (node (lf 129205167038635) (lf 1728595) (lf 9445818464107210014896) (lf 13087637548))) (node (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 1581237) (lf 12839492372788973043788) (lf 140204578824415)) (node (lf 118209782210711) (lf 35738289045536) (lf 15504023779) (lf 3277119)) (node (lf 7084274890716363292816) (lf 876635) (lf 1941613) (lf 15435874311)) (node (lf 8707655931444491223180) (lf 50583239802948) (lf 2007219) (lf 1474639)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 1369121227842879504) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 1543675923) (lf 15034081376) (lf 1543675923) (lf 1543675923)) (lf 12953493677) (lf 53332690034719) (lf 1157564759124345056)) (node (lf 120409073901723) (lf 55531042086981) (lf 9003074085041038983332) (lf 3342685)) (node (lf 12148056197) (lf 15906513101) (lf 132507057627309) (lf 123155503644696))) (node (node (node (lf 581639) (lf 16107651130) (lf 581639) (lf 581639)) (lf 3959840803) (lf 977398781112287384) (lf 16980599019)) (node (node (lf 117108257235091) (lf 139652204838996) (lf 117108257235091) (lf 117108257235091)) (lf 35738356211759) (lf 140202699579551) (lf 3211535)) (node (lf 10805829787) (lf 98531217821735768159698950) (lf 7047274597) (lf 1277959)) (node (lf 1450151) (lf 53331750395977) (lf 132507192090799) (lf 14362574934))) (node (node (node (lf 112710479126669) (lf 13422362691) (lf 112710479126669) (lf 112710479126669)) (lf 30239992635415) (lf 14967070875) (lf 17249050861)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 140200551866543) (lf 123709622460577) (lf 3309861)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 7315742763) (lf 13422878792)) (node (lf 1053937981860438178) (lf 6107619411) (lf 9445818463007429755056) (lf 117659287601196))) (node (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 139103053766869) (lf 140203773386943)) (node (lf 1253401) (lf 17248559281) (lf 15504007331) (lf 3227973)) (node (lf 6644097059) (lf 1794253) (lf 68726792429645) (lf 16912539772)) (node (lf 4228259887) (lf 119311307530437) (lf 2023603) (lf 15033860192))))) (node (node (node (node (node (lf 286739) (lf 17047126142) (lf 286739) (lf 286739)) (lf 7449600047) (lf 9002984002601856041108) (lf 1859763)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 12819325099) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 17593863946248) (lf 811075) (lf 55531981545509) (lf 3244363)) (node (lf 8338730055520019054755) (lf 1925315) (lf 132507057873125) (lf 12080840728))) (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 16174686381) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 5570224147) (lf 1966159) (lf 5570224147) (lf 5570224147)) (lf 12148121757) (lf 69825364418591) (lf 3227907)) (node (lf 10805813403) (lf 125907840344261) (lf 468430992672604198) (lf 3178861)) (node (lf 1368103) (lf 8707854109071898083468) (lf 9298240007368016167084) (lf 11544002604))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 6241869907) (lf 17114816699)) (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 34638576148527) (lf 53332622934096) (lf 3195157)) (node (lf 12819095707) (lf 1646665) (lf 128108608659657) (lf 1474695)) (node (lf 1044931881714614408) (lf 132505178579145) (lf 140203773452463) (lf 16912711804))) (node (node (node (lf 647215) (lf 14228676692) (lf 647215) (lf 647215)) (lf 34088551759894) (lf 68725718605909) (lf 69827243663423)) (node (lf 84023517438318590189256710) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 3195179)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 16040960235) (lf 14228185172)) (node (lf 59926403964965) (lf 14698586323) (lf 811059) (lf 139649520484396)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 51682885648454) (lf 16980549845)) (node (node (lf 2951695242168969035784) (lf 16107765832) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953542813) (lf 121510330736797) (lf 141304359002305)) (node (lf 7969714099905612644488) (lf 1859779) (lf 486445941139210276) (lf 3178833)) (node (lf 1315075282931302404) (lf 5436448837) (lf 130307900350637) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 12482895930) (lf 13221601413) (lf 13221601413)) (lf 16174817457) (lf 123709622509769) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 17046683727) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864793395117523100) (lf 123710025195735) (lf 3350935)) (node (lf 2214846487) (lf 117111747289221) (lf 9076870068535266394310) (lf 3309935)) (node (lf 10847144907794593103878) (lf 778319) (lf 1957999) (lf 12886179904))) (node (node (node (lf 10268778629) (lf 117660629778496) (lf 10268778629) (lf 10268778629)) (lf 12550824083) (lf 8255168603) (lf 68727732019293)) (node (node (lf 117108525670533) (lf 16107962464) (lf 117108525670533) (lf 117108525670533)) (lf 96114251527134608856825886) (lf 123710025212121) (lf 3277079)) (node (lf 14966841503) (lf 468418346611163204) (lf 15638257865) (lf 12483354682)) (node (lf 10994736881380318601250) (lf 132505178546321) (lf 132507192107217) (lf 102266124582956))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 12282405017) (lf 68725718556749) (lf 69827176415294)) (node (lf 118208171548823) (lf 35738289045536) (lf 7181475939) (lf 3260721)) (node (lf 123705863905425) (lf 745551) (lf 16040943843) (lf 15033491552)) (node (lf 11879686315) (lf 14698569875) (lf 2056437) (lf 1474627)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 122610110881991) (lf 16443416757)) (node (node (lf 14027202705) (lf 14362001487) (lf 14027202705) (lf 14027202705)) (lf 12550774941) (lf 1826911) (lf 141304224686305)) (node (lf 120409073885339) (lf 55531042054213) (lf 8707908163813707907236) (lf 3195229)) (node (lf 125906229436579) (lf 7315497029) (lf 132507057823917) (lf 13892780056))) (node (node (node (lf 73735) (lf 123157785346106) (lf 73735) (lf 73735)) (lf 3959873587) (lf 119311307448473) (lf 8255266875)) (node (node (lf 1243006692703223812) (lf 125358553464916) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 35738356244527) (lf 123710025162911) (lf 3178765)) (node (lf 4228112407) (lf 1630279) (lf 9076870068535266164902) (lf 3219847)) (node (lf 15503581351) (lf 1827023) (lf 13503584176538449985582) (lf 1278031))) (node (node (node (lf 13490135177) (lf 16107700288) (lf 13490135177) (lf 13490135177)) (lf 1482901) (lf 16846135515) (lf 68727664902236)) (node (node (lf 1237015) (lf 16107995236) (lf 1237015) (lf 1237015)) (lf 140200686117039) (lf 141302345490641) (lf 3178785)) (node (lf 35736342700049) (lf 114912455614661) (lf 16175145161) (lf 1105987)) (node (lf 129204361715875) (lf 5839167571) (lf 8892402629997261095088) (lf 11543371820))) (node (node (node (lf 1695903) (lf 1966147) (lf 1695903) (lf 1695903)) (lf 1482905) (lf 123709890978005) (lf 140204578824383)) (node (lf 6715326495144419672198) (lf 35738289045536) (lf 15772459235) (lf 3350935)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 68726792478821) (lf 1966087)) (node (lf 1433647) (lf 50583239802900) (lf 2056439) (lf 1695924)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 132503030849709) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 3422724115) (lf 15301640271) (lf 3422724115) (lf 3422724115)) (lf 12953493661) (lf 69825498701911) (lf 1157564759124213952)) (node (lf 120409073868947) (lf 55531042021381) (lf 1892455) (lf 3211615)) (node (lf 15369412773) (lf 14832738501) (lf 139104127590605) (lf 125354526933016))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 12282405043) (lf 1008925627905540248) (lf 16980599003)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 35738356211743) (lf 9371954918371161129118) (lf 3244303)) (node (lf 10805829783) (lf 127008023060679) (lf 57731273498697) (lf 1278087)) (node (lf 11879637129) (lf 53331750395921) (lf 140203907735783) (lf 15033663584))) (node (node (node (lf 774704907479523460) (lf 13423370312) (lf 774704907479523460) (lf 774704907479523460)) (lf 34638307581975) (lf 9224371956933029675162) (lf 17249050845)) (node (node (lf 47830836387863) (lf 16913399932) (lf 47830836387863) (lf 47830836387863)) (lf 140200551866527) (lf 9445746397716005191888) (lf 3211559)) (node (lf 10625756950164884619280) (lf 7969930299079227113608) (lf 7449960547) (lf 1695751)) (node (lf 1053944579064430763) (lf 5839151123) (lf 1007715) (lf 123156845821996))) (node (node (node (lf 2214731789) (lf 17046683715) (lf 2214731789) (lf 2214731789)) (lf 279255615845777434) (lf 121510733455517) (lf 9445881521099734106334)) (node (lf 18143619768341) (lf 1597507) (lf 15772442787) (lf 3211591)) (node (lf 3615787041520735256611) (lf 1925325) (lf 68726792429613) (lf 17046683655)) (node (lf 7449485359) (lf 119311307415701) (lf 2056419) (lf 15302295652))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102266795671606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 9003002017000365523092) (lf 1728691)) (node (node (lf 3288604689) (lf 117661166649416) (lf 3288604689) (lf 3288604689)) (lf 12819325083) (lf 123709890863261) (lf 9408965512754617893054)) (node (lf 17593863929864) (lf 1614019) (lf 486445941139456068) (lf 3260747)) (node (lf 1351717) (lf 1925339) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 12482797626) (lf 10000343173) (lf 10000343173)) (lf 132504104607917) (lf 123709622509781) (lf 8523849851)) (node (node (lf 10134659219) (lf 1966287) (lf 10134659219) (lf 10134659219)) (lf 16980025517) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 10805813397) (lf 125908377215173) (lf 131407143526599) (lf 3211631)) (node (lf 56628540137507) (lf 1695823) (lf 9298240007368015970476) (lf 1474716))) (node (node (node (lf 40133852274697) (lf 12885549120) (lf 40133852274697) (lf 40133852274697)) (lf 12282388643) (lf 8255152219) (lf 16846250171)) (node (node (lf 117108257235077) (lf 139652339056726) (lf 117108257235077) (lf 117108257235077)) (lf 34638576148511) (lf 53332622934048) (lf 3227925)) (node (lf 14966579355) (lf 44535120453701) (lf 15638257893) (lf 12214255623)) (node (lf 32438613270563) (lf 132506252353741) (lf 8855513644349823500462) (lf 17046929534))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9076653868811560468630) (lf 53332555767885) (lf 69826438225983)) (node (lf 84023517546408279781031942) (lf 9371810785588483047582) (lf 9445746396616225063072) (lf 3260715)) (node (lf 123705863938201) (lf 647245) (lf 15906726115) (lf 14362001415)) (node (lf 59926672416805) (lf 14295916691) (lf 679987) (lf 12215287862)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 12819226795) (lf 51682885648406) (lf 16980549813)) (node (node (lf 11879456905) (lf 138551887888456) (lf 11879456905) (lf 11879456905)) (lf 12550840493) (lf 139103053717661) (lf 141304358904033)) (node (lf 1269787) (lf 1613893) (lf 130307497681093) (lf 3342673)) (node (lf 11611185315) (lf 6241787981) (lf 139104127639725) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 13893058618) (lf 11074183301) (lf 11074183301)) (lf 16174686353) (lf 123709622509721) (lf 8523833451)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 1135012671697354924) (lf 140202833862875) (lf 3178761)) (node (lf 4228128799) (lf 125908377182341) (lf 9076870068535266394278) (lf 3342703)) (node (lf 10847144912193109417990) (lf 909391) (lf 69826438324327) (lf 1278019))) (node (node (node (lf 10268844169) (lf 123158187999296) (lf 10268844169) (lf 10268844169)) (lf 6863008549520194945170) (lf 6376087579) (lf 68727664902236)) (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 96114251522628260181950494) (lf 123710025212113) (lf 3195163)) (node (lf 1318945) (lf 468414498119122952) (lf 132506789388489) (lf 12885426183)) (node (lf 102815948431523) (lf 132506252353681) (lf 132507192074449) (lf 105564659515436))) (node (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 1581239) (lf 12839366271999406669900) (lf 69826371108926)) (node (lf 118209782161559) (lf 4362584112) (lf 6778806307) (lf 3326257)) (node (lf 123708011454617) (lf 876623) (lf 16040943787) (lf 15301640199)) (node (lf 11611234445) (lf 1744981) (lf 2007267) (lf 1597620)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 35737416622125) (lf 122609976631495) (lf 1135041811574325428)) (node (node (lf 7674638256168252833928) (lf 14362992726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980074669) (lf 53332690034775) (lf 141304224686273)) (node (lf 102815008776339) (lf 46734143692805) (lf 9003056068993060733092) (lf 3244381)) (node (lf 11611185285) (lf 7315628109) (lf 139104396091597) (lf 116558433779736))) (node (node (node (lf 188423) (lf 125356808634426) (lf 188423) (lf 188423)) (lf 3691405347) (lf 123709622395033) (lf 8255135803)) (node (node (lf 1243039678052057092) (lf 16107864148) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 35738356244511) (lf 140202833862815) (lf 3195149)) (node (lf 6375596055) (lf 56630687899719) (lf 9076870067985174806694) (lf 10200743943)) (node (lf 15503646887) (lf 1958095) (lf 132507192090855) (lf 1695900))) (node (node (node (lf 1207006482650996740) (lf 138551351017536) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1499191) (lf 14967070931) (lf 8389492828)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 140200686117023) (lf 123709890961617) (lf 3211553)) (node (lf 53328528744465) (lf 119310502125765) (lf 1925227) (lf 1597575)) (node (lf 129205167022243) (lf 6107603027) (lf 9445818464107209818288) (lf 13892943916))) (node (node (node (lf 1695919) (lf 1966275) (lf 1695919) (lf 1695919)) (lf 1581209) (lf 139103322218715) (lf 140204310388959)) (node (lf 7895918115861830975622) (lf 4362469408) (lf 15369789603) (lf 3178821)) (node (lf 2886000675) (lf 1695949) (lf 59930565189677) (lf 1966215)) (node (lf 3288719403) (lf 46734747664404) (lf 2023651) (lf 14228553812)))) (node (node (node (node (lf 4630585349) (lf 16107618358) (lf 4630585349) (lf 4630585349)) (lf 12953460911) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 5570207763) (lf 15302516836) (lf 5570207763) (lf 5570207763)) (lf 16980123829) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 837756402579759250) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3277151)) (node (lf 15369281669) (lf 15906480325) (lf 139104127590573) (lf 16107372568))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 12550840499) (lf 1008925627771322520) (lf 16980598971)) (node (node (lf 117108525670547) (lf 125358687682646) (lf 117108525670547) (lf 117108525670547)) (lf 69823350956087) (lf 9371950412022486253726) (lf 3260687)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 7047274569) (lf 11543085063)) (node (lf 1368201) (lf 53331750363153) (lf 132507192058031) (lf 15302099044))) (node (node (node (lf 647185) (lf 1695811) (lf 647185) (lf 647185)) (lf 34088551858214) (lf 1810525) (lf 16980484317)) (node (node (lf 47832447000599) (lf 17047617662) (lf 47832447000599) (lf 47832447000599)) (lf 140200551833775) (lf 8302034753247350751392) (lf 3227943)) (node (lf 10625756967207516225552) (lf 8560226109437932765320) (lf 8255299691) (lf 1105999)) (node (lf 1417261) (lf 6107586579) (lf 1007699) (lf 125355869110316))) (node (node (node (lf 5435957261) (lf 17047249022) (lf 5435957261) (lf 5435957261)) (lf 549473243359494186) (lf 123709890928845) (lf 9445881521099734106302)) (node (lf 18143619768329) (lf 565315) (lf 8634112179769926238370) (lf 3227975)) (node (lf 12013838499) (lf 1794255) (lf 59930162339885) (lf 17046757502)) (node (lf 3154468903) (lf 9003002018649834406084) (lf 2056403) (lf 15436513382))))) (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 9003002018649834291348) (lf 9224480056518695862450)) (node (node (lf 5436088337) (lf 123158724870216) (lf 5436088337) (lf 5436088337)) (lf 9224227823600260169882) (lf 139103322218653) (lf 141304359002353)) (node (lf 88520954929301) (lf 1630403) (lf 486445941139456036) (lf 3293515)) (node (lf 55528357404707) (lf 1053962173398220994) (lf 132507057873069) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (lf 132503030833297) (lf 119311441764553) (lf 8389615723)) (node (node (lf 12013707411) (lf 16912449615) (lf 12013707411) (lf 12013707411)) (lf 16980025501) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 135805726941383) (lf 3244399)) (node (lf 56628540203047) (lf 663631) (lf 9298226494919463764140) (lf 12215091254))) (node (node (node (lf 9739988966106397196292) (lf 13893107776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12282388627) (lf 6241869851) (lf 16846119099)) (node (node (lf 117110136316053) (lf 125359358771296) (lf 117110136316053) (lf 117110136316053)) (lf 69823216705591) (lf 53332622835744) (lf 3211543)) (node (lf 12819095703) (lf 40136939708425) (lf 132506789404873) (lf 12214919222)) (node (lf 58827831877675) (lf 132506252353737) (lf 9372026984762365821102) (lf 12081004588))) (node (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 12953510069) (lf 68725987057749) (lf 69827176546398)) (node (lf 87421443301523) (lf 1581121) (lf 1859683) (lf 3309867)) (node (lf 123705863938193) (lf 630851) (lf 16846266603) (lf 14362402902)) (node (lf 486415151055323172) (lf 14698602707) (lf 67076786634802) (lf 12483723322)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 16040452267) (lf 47834259308566) (lf 16443547861)) (node (node (lf 11879587985) (lf 14227767375) (lf 11879587985) (lf 11879587985)) (lf 12550840477) (lf 139103053652125) (lf 141304358904001)) (node (lf 1270064574955216914) (lf 46734412161093) (lf 9003074085041039229124) (lf 3293523)) (node (lf 12148056227) (lf 7315529805) (lf 139104396091621) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 116560715481146) (lf 13221666949) (lf 13221666949)) (lf 132504104607889) (lf 123709622493385) (lf 8523833435)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 1564735) (lf 123710025195679) (lf 3211529)) (node (lf 6375612447) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 3252619)) (node (lf 11745419427) (lf 1712335) (lf 69826438291503) (lf 1597596))) (node (node (node (lf 110511187435657) (lf 125357211287616) (lf 110511187435657) (lf 110511187435657)) (lf 12148170901) (lf 14967087323) (lf 8389607532)) (node (node (lf 117110136283269) (lf 139653010145376) (lf 117110136283269) (lf 117110136283269)) (lf 140200686117051) (lf 141302345490653) (lf 3277083)) (node (lf 35736342749209) (lf 468418346611163144) (lf 16175145189) (lf 12886007872)) (node (lf 129204227498147) (lf 8265082710607389065360) (lf 9445818464107210014928) (lf 11543273516))) (node (node (node (lf 1433735) (lf 15302418532) (lf 1433735) (lf 1433735)) (lf 1499289) (lf 12839492374438441861196) (lf 141304358756543)) (node (lf 118209782145171) (lf 4362584096) (lf 7181492323) (lf 3211583)) (node (lf 123708011454609) (lf 745539) (lf 9224444023324234498218) (lf 15301927012)) (node (lf 11879686285) (lf 51132995625029) (lf 2007251) (lf 13423247432)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 35737416605713) (lf 122609976533143) (lf 17114783975)) (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 16980074653) (lf 69825498701915) (lf 141303419248833)) (node (lf 120407194820755) (lf 55530236715013) (lf 9003074083391570215076) (lf 3277149)) (node (lf 15369347237) (lf 14027432133) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (lf 3691405331) (lf 1008925627905638552) (lf 17114833147)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 69823350956091) (lf 140202699612375) (lf 3162383)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 1908841) (lf 10201653272)) (node (lf 8486322024707295297670) (lf 1712209) (lf 140203907735787) (lf 14228357204))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 34638307680295) (lf 16846151899) (lf 17249050875)) (node (node (lf 47830433718291) (lf 16108011622) (lf 47830433718291) (lf 47830433718291)) (lf 140200551866551) (lf 141302345441489) (lf 3277089)) (node (lf 53330676293657) (lf 110514274869385) (lf 7449976939) (lf 13422362631)) (node (lf 837765199746654370) (lf 5704933395) (lf 9445818464106941382832) (lf 116559775957036))) (node (node (node (lf 927837191354318982) (lf 16912449603) (lf 927837191354318982) (lf 927837191354318982)) (lf 105565331554456) (lf 123709890977949) (lf 140204310388927)) (node (lf 7896026205551489900678) (lf 12953575601) (lf 15772475619) (lf 3195205)) (node (lf 3422871587) (lf 1679555) (lf 68726792478765) (lf 16912449543)) (node (lf 3288719399) (lf 50583239688212) (lf 2023635) (lf 14362771542)))) (node (node (node (node (lf 2483134469) (lf 138550679928886) (lf 2483134469) (lf 2483134469)) (lf 16174686383) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 1812127763) (lf 15435874383) (lf 1812127763) (lf 1812127763)) (lf 12953428125) (lf 69825498701855) (lf 3187075)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 495453140528414790) (lf 3318163)) (node (lf 125906229502117) (lf 13758931085) (lf 130307497500845) (lf 138548666662936))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 1794139) (lf 17114816747)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 69823350956079) (lf 1843297) (lf 3293455)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 7047258185) (lf 11543830572)) (node (lf 1908903) (lf 12396576851988690042896) (lf 140203907735727) (lf 15436316774))) (node (node (node (lf 253959) (lf 1597519) (lf 253959) (lf 253959)) (lf 34088551858198) (lf 53332555817045) (lf 9445872513900345131228)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 140200551833759) (lf 9445746397716005191840) (lf 3309863)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 7449960491) (lf 1695879)) (node (lf 26941055131685) (lf 102157552558725185994768402) (lf 1007667) (lf 16107536428))) (node (node (node (lf 2214731785) (lf 13422420040) (lf 2214731785) (lf 2214731785)) (lf 549473243359494170) (lf 139103322218709) (lf 9445881521099733975230)) (node (lf 17593863946260) (lf 581699) (lf 1876069) (lf 3162443)) (node (lf 11476983971) (lf 1925327) (lf 68726792233005) (lf 10470227992)) (node (lf 4228243495) (lf 8117540287063797563540) (lf 2056371) (lf 1966260))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97a470c32507f9 0xaec471c40d0bca 0x103a472c0e1093a 0xe0c00c48e781ba) (w 0x59c0af80768707 0x1adc39886e891d3 0x214475c0650432 0x23be11185d091db)) (q (w 0x175a478c62b0c9d 0xbb2479c3cd045a 0x15c432748f58426 0x1a8c397870291ef) (w 0xb8247cc00506e6 0xe1a47dc06900d6 0x1a8a47ec4750906 0x1ae2351c0050d4a))) (q (q (w 0x1403286a10e66 0x23fe1f586068d4b 0xbba480c3cd09c1 0x164c288490382ae) (w 0x164c0cf8510920b 0x193c0f082ec920f 0x5fc0db490984fa 0x19435586c082ff)) (q (w 0x1aae22e8654836f 0x178c13046c18ae2 0xa3c3d8490b8a42 0x1cc4356490d9052) (w 0x243e03280490d6e 0x1002488c2730fdd 0x1062489c0b907ca 0x11dc1c3491587c2)))) (q (q (q (w 0x124c3334917890a 0x50405480f29233 0x13c42a2852c9237 0x247e1f0841e923b) (w 0x1002490c2bd05d9 0xfe428a49238902 0x1ccc38043f98c02 0x249603283730d72)) (q (w 0x47a493c2c70cd5 0x8ac2eb411f828a 0x1fec2a687fe9253 0x24b611585d09257) (w 0x1b3e36787290dc9 0x1b96413874b0031 0x62497c3e50155 0x224403b49318172))) (q (q (w 0x18041fe49338ec6 0x24d630783250a1e 0x24de27485390a11 0x1b8a431c8630031) (w 0x1ccc36646e38e66 0x24e630c841c8d9b 0x100a49dc3d307e9 0x183c30084f51262)) (q (w 0x24f61f184009263 0x1da10ec21d00ed 0x145249fc207027a 0x19424a0c60f064a) (w 0x15ec32749438c56 0x107a4a3c625128b 0x19f24a4c33b0c3a 0x18dc32f494b8b76))))) (q (q (q (q (w 0xe741cd865e929b 0x254615e8668929f 0x254e2b8845d0cbd 0x14424aac58f0a21) (w 0x13c428749578b3a 0xb4c16a807692b3 0xf1c21a84e492b7 0x257e243816512bb)) (q (w 0x19aa4b0c6010801 0xf8420049638936 0x2596061848d0c16 0x19fa4b3c5fd0839) (w 0x1a244b4c4b10c32 0xb6416d807692d7 0x8cc158827e92db 0x25c6380837292df))) (q (q (w 0x108a4b9c4f50a21 0xc9428749758676 0x25e62ef865092ef 0x175a4bdc2c704bd) (w 0x22c24bec5bf043e 0x19aa4bfc8b50d26 0x18c413e49818bbe 0xd34041834a9307)) (q (w 0x261e1e9840c930b 0x26262ab855b0a09 0xcf24c5c6250c9d 0x141a2a5c3410a96) (w 0x1bfc1b9498d89d2 0x82403b469f8d3e 0xf2c03b498f811e 0x8bc11080769323)))) (q (q (q (w 0x252e31b894a9327 0x100a4cac5fb0cf9 0x13cc2874997818a 0x1da4cdc5831333) (w 0x644288499d843e 0x26861f183fc933f 0x14aa4d1c14d05dd 0x173a4d2c5b509ee)) (q (w 0x26a62db89a78b0a 0x183c0ce832d0a29 0xc942a185149357 0xf8c20249ad89e2) (w 0x26c619483fc935f 0x26ce09f808f00ed 0x26d635e87290de1 0x26ba4dbc065059a))) (q (q (w 0x176c32749af88f2 0xdc13049b98a0e 0x15144cf49bb806a 0x176c283499f89e2) (w 0x23f432f49bd8ca6 0x23f630485fb09e6 0x1c124dfc1a30a45 0x1c5c353c3730d4e)) (q (w 0x27062a285108e0b 0x24ea4e1c6371005 0x13a428249c58626 0x27261e983f0938f) (w 0x1f12381c70306e5 0x270c31b89cb854e 0x27362a085109387 0xfca4e7c69511b9)))))) (q (q (q (q (q (w 0x8140ed49d187a6 0x5160a2812083b7 0x200a4e9c4e90a3d 0xe5c2ec49d59396) (w 0x1ae635c806493af 0x97a4ecc3350a45 0xc4c4e349db81ba 0x27762ee83f2938f)) (q (w 0xffe1ff85ef080d 0x2512203c2b105dd 0xef41a749df8c56 0x278e23c845a93c3) (w 0x27961f084270801 0xff24f3c48d0801 0x158c2eb49e98bee 0x1c26384837293d7))) (q (q (w 0x17cc2f485950cbd 0x185c27c860693db 0x185c2dd852a93df 0x1ac639786b093e3) (w 0x1be24f9c1f704b9 0x189433546f98e5e 0xf6424a840a93eb 0x6cc2de852c93ef)) (q (w 0x60a4fcc5e90bda 0x67428841cd839a 0x15b40ec49fb8c12 0x34c249841c8adb) (w 0x27fe3a5807693fb 0x1942500c4f113e1 0x15342874a038c4a 0x281e1e9840e940b)))) (q (q (q (w 0x144e28c85ed0a25 0x194428cc5dd07e1 0xed41d785d69413 0x1a0c2f986809417) (w 0x1a0e43a83868d03 0xf4c506c335081d 0xb7416f8076941f 0x876114821c85bf)) (q (w 0x8a6182830706b1 0x1062508c0d30819 0xe1a228c451089e 0x175c2ec83a10ac6) (w 0x285622e8a029427 0x19fa50bc33b0831 0x1864258842b12ce 0x2866028809492cf))) (q (q (w 0x286e2a385bb0bad 0x209e41389170f51 0x27c2114c2291425 0x103a48bc5bb132a) (w 0x1ca435e4a1384b6 0xb2c4da80648d7b 0x106c2fb84208597 0xecc1d784e28837)) (q (w 0x164c0cb85128843 0x1adc39886d2936b 0x128449246d380ca 0x153c2ec4a1d8946) (w 0x28862c98512943f 0x27fa511c5b70cf9 0x11744a149ff905a 0x289e2df85d4944b))))) (q (q (q (q (w 0xfc3be861b04c9 0x113c33f4a29807a 0x1ca436b445388a6 0x1ccc39246d78dd6) (w 0x1bae1b985b10e02 0x1da380c4671285 0x136a113c2270436 0x1ca625883c70856)) (q (w 0x1bfc39887230b01 0x1894326458186e6 0x1c8e2f185068dff 0x24fa515c5fb0a59) (w 0x119c326493f811e 0x28be2a785d0945b 0x1a12350c6a10009 0x192518c61b0c86))) (q (q (w 0x37420646bd8d7a 0xcec2954a3387a6 0x12c426f4a358c3a 0xf261e48076946f) (w 0x15b248dc03d1235 0xc1c19f420f841e 0x15b61da85c8867f 0xd0219ec3070679)) (q (w 0xecc25e4341860e 0x13f618584fc897b 0xcc22e3c3b50b8d 0xecc25d4331860a) (w 0x17161da85c48977 0x3da0bfc20b02fd 0xf407940f7807a 0x3d601e80f481e7)))) (q (q (q (w 0xcba105c3af079d 0x182c4d7432f860a 0x17261d989b2879f 0x263a4d6c60f1359) (w 0xb5c518498f876a 0x26ce2a489f8935f 0x38a483c611120d 0xd407240e3806a)) (q (w 0xf061d383c081cb 0xce219bc039066d 0xcc02343398072 0x1260198048808f) (w 0x129a18ec2fd0639 0xeac25244a78756 0x12a61d584a8894b 0xc7a2d8c3ad0b61))) (q (q (w 0xe9c1df431f85fa 0x16ce1d685b2877f 0x6b21efc30107bd 0xdc0d541ad806e) (w 0x6a601b81a88357 0x152a4bdc23312f5 0x14e44c6454b860e 0x26a634389a8931b)) (q (w 0x209a4f1c3e313c5 0xc2c47e4827905a 0x243e019890e91fb 0x1baa498c30b1261) (w 0x282c11446eb875a 0x1635480048453 0x192354c6bb00c9 0x1afc03246b78d6e))))))) (q (q (q (q (q (q (w 0xdce383837280cb 0x1ada1efc70f07bd 0x1ccc35a46b78e62 0x1aee39986c28d6b) (w 0x1c4a35fc7330ded 0x1ccc35046c38e66 0x1bde39989708d43 0x1b1237ec72f0df9)) (q (w 0x1cbc36446c58e5e 0x1b7639786dc8d93 0x192002c71f0009 0x1c7c1b940658e3e) (w 0xf7e38f83de86e7 0x1b82368c6f30da1 0x1bcc37646e18de6 0xc2e18580188ddb))) (q (q (w 0x62182c3050031 0xc2400c437786ee 0xbee17d80188613 0x62183c3070031) (w 0x217c00c43818702 0x1c1e42d80188de7 0x62387c7d10031 0x21bc00c471390fa)) (q (w 0x1cbe3d780188e3f 0x62398c8670031 0x210400c47338fda 0x1f4640580188f5f) (w 0x623c6c78d0031 0x21ac00c47ed90f2 0x6643a80189017 0xe1a00ac015070d)))) (q (q (q (w 0x5c1c3400d801a 0xe1e3aa8386802f 0xce219bc2ff066d 0xea419b433985fe) (w 0xce61d48338866f 0xcf219fc3b1067d 0xec41a0433d8762 0xfe01f817e8683)) (q (w 0xc1a0bfc75305f5 0x1d7437942fb8082 0xe1e3af8386860f 0x278a2a5c3b10a95) (w 0x1d6438346f38c76 0x1c3e39f870e8e0f 0x1c7a389c77d0e25 0x1cec397471f8ede))) (q (q (w 0x1cc63b387308e5f 0x1cca39dc76310c5 0x1d3c3d747338e86 0x1d4e3a387d08e7f) (w 0x1fb23aac7370f19 0x1dac405475d8ef2 0x663ba80188ebf 0x1cea3b1c3050809)) (q (w 0x46c1c0476b802a 0x14bc2fa85328237 0x17c430284048a5f 0x17ac2fe84028a67) (w 0x39c08a80aa8eeb 0x145a055c24b07ca 0x13b42f340e78c1e 0x145e27585e6822b))))) (q (q (q (q (w 0x1e361d0839d0809 0x181a3d7c60f11c1 0xcfa3e8c60f09e6 0x1fb620d841d0c3a) (w 0x2582405c64708b5 0x6dc39048418bda 0x1104252808510b7 0xbbc1768651025e)) (q (w 0x176242fc62513ea 0x1392431c3cd0d1a 0x70a433c3cd0d1a 0x17f420041098212) (w 0x124c33f486b8bd6 0x1dae00b876a90df 0x21d600b80150e5d 0x1b9600b80150dc9))) (q (q (w 0x21e600b80150ea9 0x1c3e00a80170e1d 0x21f6032872b0b61 0x1b3e08786cf0391) (w 0x1cfa226c44d021d 0x238600b8015001a 0x5c00a800d0e65 0x25c61eb83f292c3)) (q (w 0x1c3a4f1c0150e3d 0x1f543ef8595001a 0x1b9600686e48e1f 0xcda4fcc4e90a45) (w 0x28e63548a318dfa 0x1d4a51dc2a70f7d 0x204400b800d002a 0x28fe0ab87ba947b)))) (q (q (q (w 0x2582520c0a501e9 0xadc4b149618fe6 0x16244b04a438c62 0xb043544a458b36) (w 0xcc0804a47857e 0x3443a4a49806a 0x238642388e090eb 0x292e0d180d304c9)) (q (w 0x1daa526c4930819 0x124c22d476b801a 0x150c2874a4f821a 0xc8c5024a518646) (w 0x294e15b866a940b 0x179a52ac5ab0a59 0x199a52bc3010606 0x57252cc3ad0756))) (q (q (w 0x4bc335415d8da6 0x11041f94a5b825a 0x1a2c4e74a5d87aa 0x215c3438852939f) (w 0xad417749cf939e 0xbf41fa4a5f829e 0xe442374a618602 0x12941e9893b07e6)) (q (w 0x1adc35e87110e3a 0x1c5c23744a594ba 0xe441fa47118d4e 0xeac2634a5d87e6) (w 0xc2c3034a63874e 0xa9c3d14a658612 0x1a1c46542a5854a 0xa9c3d54a678d12)))))) (q (q (q (q (q (w 0xcc0814a69853a 0x8cc4044033806a 0x29743884a5794ae 0x18e431d88788e23) (w 0x4cc07f48798f26 0x29b60ab82f494d7 0x29be31c863b12c1 0x1fea538c3c709c1)) (q (w 0x278a539c7ff0b1e 0x22742ca8017001a 0x229434149e391a6 0x29d62c7859b0d07) (w 0x16862cb85a10d05 0x214a53bc3c509c1 0x278a53cc8e10b2a 0x163c32f49e394ea))) (q (q (w 0x3443c4a7b8c12 0x21e631d86390f26 0x19aa3b5c8910ed5 0x543ae4a7d8926) (w 0x29fe4548017001a 0x2352162c2c504bd 0x53c1774a818c22 0x18d452e87089507)) (q (w 0x1aa2542c5dd0c66 0x18744ba4a8782a6 0x2a261f3860692eb 0x226c436876d1249) (w 0x2a364dd87449517 0x2a3e18082fd07e1 0x130a3a9c2410ea5 0x9fa548c3a70756)))) (q (q (q (w 0xa643d141318262 0x1c142364a938536 0x1eec15187da8e0b 0x1f0415187de952b) (w 0x2a660a982f4952f 0x2a6e3b488691249 0x2a763b988731249 0x2a7e3bd887b1249)) (q (w 0x19a2550c3d507e1 0x1eb44924aa3858e 0x13b43514aa58e72 0x18fc33d44ed8e06) (w 0x3641624aa78b6e 0x7ec37540d98466 0x4a6094827e858b 0x1cea08ac2390229))) (q (q (w 0xbba05dc0c90176 0x1312064c2b50252 0x179a094c12b026a 0x13c44834aa9846e) (w 0x221c19d88ba920f 0x2a6e44b8a9a9557 0x1942556c5ab0ccd 0xd4c2e74aaf88ce)) (q (w 0x2ace2f7850e9563 0xfae1f582410c0d 0x1f1a2adc55b0bcd 0x194214fc7a5053e) (w 0x1b443844ab588c6 0x9f413f8559021e 0xfc204fc27f013e 0x199a2acc5050bc2))))) (q (q (q (q (w 0xaf43354ab78936 0x1ea255dc6251573 0x18042014abd8536 0x12c448a4abf8bda) (w 0xc9455f85149583 0x1afc3574ac38c1e 0x8dc35046bf863a 0x35c3524ac5846a)) (q (w 0x91c18240d781b6 0xf6c47c46a5848a 0x177c3344ac787b2 0x1dd41cd886a9593) (w 0x139425a83c88eeb 0xbc19843c989be 0xff4566c4011597 0x2b4609d80f2959f))) (q (q (w 0x27f607f89fd0989 0x20ea569c6fd0e05 0x8b44ce4ad58c62 0x26760a882ee845b) (w 0x18ac40f4ad78576 0x10cc2014ad9900a 0x2b762a7895495b7 0x100256fc9c314f5)) (q (w 0x124c3f64ae18c0a 0x13c42984ae381a6 0x2b9e1cd851295cb 0x147a574c13f0979) (w 0xc41974aeb866a 0x173c104856c95db 0x17942064aef8bb2 0x265a578c0dd13b6)))) (q (q (q (w 0x18bc3334af3864e 0x2bde27b860695eb 0xd3a57cc5e10a3d 0x18bc4924afb8086) (w 0x2bfe1f083fc95fb 0x102a580c98104b9 0x18b457e4b0387a6 0x1adc359805495fb)) (q (w 0x2bb6576850e8d67 0x16ec34689950a69 0x176c32649958c2e 0xafc1608924960b) (w 0x2c165828504960f 0x2492584c5db0a09 0x2492585c49d092a 0xbd456b82b902b2))) (q (q (w 0x11843814b0d85da 0x19443278395161f 0x2c4e31486509623 0x30c1ff4b1588c2) (w 0x2c4e5898b0c962f 0x1a8258cc38b1249 0x248a58dc0af0162 0x3745074923819a)) (q (w 0x2c762f2840e941f 0x19fa58fc4670989 0x17f41f480f3028e 0x2c8625884190836) (w 0xcd420785e504c1 0x11a437b45e581ba 0x1c6c2534b2388c2 0x2c9e2348924964b)))))))) (q (q (q (q (q (q (q (w 0x18a4492857f0431 0x1ba432886550c4e 0x15dc3274b298d6e 0x1c2410c8b2b8c4e) (w 0x1ba4594846108d2 0xae415d81b70d6e 0x2ca62a985d68dd3 0x2cb6041807f098d)) (q (w 0x185c33d814b0cf9 0x11a45864b2f8b76 0x15fc5894b3188c2 0x2cc432886550c4e) (w 0x183c4bb4b139656 0x12c4346867a92ef 0x2c26584864e9663 0x3fa500c5411401))) (q (q (w 0x2cbc4c84b33829a 0x18944a849919436 0x2cd61998b0292a3 0x2cde2da84f70a59) (w 0x2ce62da84f71469 0x143a483c541120d 0x2cf62788b3b8c12 0x185c4a54b3f8a82)) (q (w 0x15244f8494b8d0e 0x7ec0fb85209683 0x2d1636e86a89687 0x131404481370d51) (w 0x19f25a3c1f90992 0x170e30b85c305a6 0x1412276c4eb09d9 0x193a1fac3f50bc2)))) (q (q (q (w 0x3ca5a4c6270ae6 0x18642118419085a 0xc2417d87310962 0x2d2e1c38015002e) (w 0x2a2632086191511 0x2d3631e864714fd 0x14c23dac7b510e9 0x13c40ce819105f6)) (q (w 0x2d3e12282fa90eb 0x2d4625686410cfd 0x19f20a0c14101e9 0x2d561698b538b7e) (w 0x10041fe80bf0609 0x1bb6376870896af 0x25525acc2a70f4d 0x16bc33449558336))) (q (q (w 0x2a40a04b5b857e 0x63c0cc83088153 0x2d7623b845a8283 0x2d7e32182d70cf9) (w 0x102a5b0c6250ccd 0x2d8e24d89630bba 0x2d96188831711f1 0x2c425b3c3bd06a1)) (q (w 0x13a44ec4b119692 0x56426449d98a76 0x3bc2114b69877a 0xcc42024b6b87d2) (w 0x2dbe0e3856096db 0x14b24fcc53b13f1 0xcf25b8c4f90362 0x1514572433d8082))))) (q (q (q (q (w 0x32c05e873295cb 0xc942a8899896e7 0x91412387329333 0x6d430f8ae496eb) (w 0x17d42f4851096ef 0x2be657c840e96f3 0x2dee274853b0a0d 0x2df6239847d002d)) (q (w 0x174a5bfc5dd0c9d 0xc4c2844b818446 0x15ba5c1c4e90a76 0x17cc2fa820d0422) (w 0xcfe020833e970b 0x152a1a0c0410681 0x19145a6454b8082 0x2ae05c80aa969b))) (q (q (w 0x29d2372c82d0dc9 0x16342d045898b12 0x2ee06680ba8b1b 0x2cfa14fca93053d) (w 0x151c59c45a18b1e 0x2ce63108b6a9527 0x2812387c58d0e1d 0x13c45284a058b22)) (q (w 0x2b763048adc94a3 0x2cc24e6c4f11399 0x1a3c5aa4b318c32 0x14ee29d89c6967f) (w 0x2ad24ccc60f1331 0x185c48b49c78c52 0x21d62a28874922f 0x2a72552c7b31549)))) (q (q (q (w 0x22ac54f4a9d9146 0x2ad61808ac6953f 0xf22563c61316ad 0xeac50e43c98842) (w 0x35e01a80d68843 0x2d9250ec3ab1615 0x298c5a34b0b85fa 0x12961d584a4968f)) (q (w 0x168e2d1837b0b51 0x14ba2d4c4671405 0x1b925aac3b1076a 0x2d5e321863f0c82) (w 0x270c30584790cbd 0x183c55f850e96cb 0x2ace3008ab2957f 0xa1a089c1131015))) (q (q (w 0x15ba2b4c6450ad2 0x7460e885870b6a 0x16662cc858714fd 0x2d3252ac1a314a9) (w 0x6340e647758eea 0x56a0e6c24909f2 0x160c53f46d38da6 0x11844924b4d8b22)) (q (w 0x2d244c586510af2 0x11a432a4b6b8c4a 0x3925c4c579170f 0x39608181050132) (w 0x14425c5c0990205 0x18fc5114b8d8b06 0x2e3e032872a9447 0xfd23a9c23f0ea5)))))) (q (q (q (q (q (w 0x2e4629f83f58626 0x17425c9c33f0845 0x14ca1ccc5d70732 0x2bc4b84b95865a) (w 0x2e5e163825c92e3 0x7325ccc62512c5 0x262c45641cd8362 0x2e5e1198b969737)) (q (w 0x2d525cec54916a9 0x2e6a5aac549036a 0x282a5cdc5710d1e 0x2e6c5cfc54f0456) (w 0x1a3458988989737 0xe941d983b50d02 0xbb25d0c85d0eb6 0x22b45d08ba3855e))) (q (q (w 0x2b5c5934ba19242 0x22b4314868d1132 0x262c32a864f1656 0x84c10a82170bae) (w 0xe941d783b51742 0x2c9e2a7885d0eb6 0xb925d0c2910fe5 0xa743f942e58cc2)) (q (w 0xbb40ef898c974b 0x1a04456863104fa 0x95411982b105c2 0x1d403983b3076a) (w 0x2042039c82d108e 0x19643f9807304d2 0x2e945ce88a10ae2 0xdf41bf89e31742)))) (q (q (q (w 0x1a044564073914a 0xed4176898b055e 0x85c35c40758766 0x2042416c6f7042a) (w 0x18ac37289af164e 0xed44c5864f115a 0xdf41bf83b306ea 0x22a45cd88470ae2)) (q (w 0x282c1098074964f 0xdd459385a680eb 0x229403987d506fe 0xac417640738faa) (w 0xdd415387b49417 0x2c9e3f9837d06fe 0xdfc1ba84ff0b4e 0x2d342a780749737))) (q (q (w 0xdfc5cd889d13c6 0x1d6452857106fa 0x211c5cf8ba50b4d 0x22941bf837500ea) (w 0x2e6e2b8898a80eb 0x1a3c45686951152 0x2e7e10b8924973b 0x97456b8b0d0572)) (q (w 0x22644d784691022 0x18ac314868d0dca 0x2cac32a88ad0bbe 0xdd41da898b0c9e) (w 0xe941be837f0766 0x1f542b8885d0eb6 0x19644544ba1908e 0x1d45ce81a31742))))) (q (q (q (q (w 0x1ba2039c8a500e6 0x188448a4075842e 0x1b944d788ac8cb3 0xdd41da862b0c4a) (w 0x2e761be837f0766 0x18ac37282930f69 0xdf41bf83750c9e 0xdf42c685990ae2)) (q (w 0x2c82039c8a500e6 0x34c211458d8c32 0x142e189850a9643 0x1f525d0c4291229) (w 0x211c3f98299128e 0x1a3c34a88ad1152 0x153c115889d0baa 0x22941d783b5108e))) (q (q (w 0x88c3ea429980e6 0x153c44e4695928e 0x198434d85d50d2a 0x1cc45283af076a) (w 0x12fc14c864905ce 0x15ec15187d48d2b 0xdd45ce864f0f6a 0x28225d2c37d06fe)) (q (w 0x2d0c5864ba78626 0x2da42bc8629124a 0x1d6c1d286550ca2 0x2b5c5a484e910ba) (w 0x131c19a84a89753 0x16cc0ac80890a3e 0x2d0c38d8725036e 0x11a458687090dee)))) (q (q (q (w 0x2d2456b8ba908c2 0x13a442e875b074a 0x22844408ba51022 0x153c2a48553113a) (w 0x6da5d2c8a50a6e 0x1a545d24ba982b2 0x84c5d146958532 0xed434685d50d02)) (q (w 0x1cc45283af0766 0x2e960a684e09747 0xdfc1ba82a30f69 0x22744a287d506fa) (w 0xdd65ce88a50a9e 0x110452d80851249 0xbbc2ab81fb072a 0x19ac334898b1406))) (q (q (w 0x22b431282bd1242 0x21743ad83a51746 0x1a5444c83751022 0x109432c42998532) (w 0x1fca1bac3b10766 0x2c9c45442998532 0x88c15642998532 0xbe434d89af04d6)) (q (w 0x2e0217cc3b3076a 0xa6403983af076a 0xe94589437d914a 0x2264109885d0eb6) (w 0x8ac423437f8faa 0x20441be837f0763 0xa642e785d305f2 0xed41d78073114a))))))) (q (q (q (q (q (q (w 0x137217ccb271152 0x280c17a845d029a 0x84c1bfc3af0766 0xece45488ad108e) (w 0x228419a853d069d 0x249403f808716aa 0x248459582bf1022 0x11ac2318a5b05da)) (q (w 0x1d6c1d28a0305ea 0x88c3ea862510ba 0x1cc45285d30426 0x220444883b5075e) (w 0x10c42168435112a 0x1a3442388ad0766 0x173c2e982f90d2e 0xebc03988a50532))) (q (q (w 0xbe659388a9076a 0x16c21d9cb1b0d71 0x2204333840b066a 0xdc42218441112a) (w 0x22442368375085e 0x118c38c872d097e 0x20442bf8925036e 0x24844c58b2b057e)) (q (w 0xbd40a9814f05da 0xdf43ea837f1406 0x1a3442388ad0c4a 0x21743ad83a50d2e) (w 0xa642e785d30426 0xed41d78073114a 0xbe43c98b271152 0xec41098a6c86eb)))) (q (q (q (w 0xa642e983751132 0xed41d78073114a 0x2b72039c2f90f26 0x34c20842998336) (w 0xdd6220865085f3 0x102a1bec45d1749 0x1b640c5437f866a 0xd1c28f4005800a)) (q (w 0xe9606e8af88317 0x1ed21d7c2b705dd 0xec624684790912 0x1f0c245847b14fd) (w 0xe3426343b5916e 0xc941ff4695898a 0x11dc1f381128db3 0x1d6e21387ae8e33))) (q (q (w 0x74627b864503a1 0xff4200894f1595 0xff401784008f27 0x9c01283fe805f) (w 0x27ba012c1950386 0x23a2013c6430492 0x1cc03b419580e6 0x1f5603988fc80ef)) (q (w 0x89a3f9c0731325 0x1cc4ad422780e6 0x211e039896c9023 0x24fa16fc07305bd) (w 0x1cc00b485d80e6 0x560398014802f 0x8b2006c0730019 0x1cc4c8422d80e6))))) (q (q (q (q (w 0x22460398b4a9103 0x87244ac07316f9 0xf843ad407380e6 0x65c2788904843b) (w 0x132422084a88eb7 0x227639084a89133 0x29fa450c1570205 0xabc4b448a58c7e)) (q (w 0x22b62dd852c9153 0x23a627881970a29 0x40a47ec0ad01fd 0x121c3db49058266) (w 0x6541e4493f9162 0x25162df80768793 0xb7c33f867d0972 0xf4020841e92b7))) (q (q (w 0x26463438a7a92db 0x264e429858514f1 0x1c1a4d7c2430c0d 0x190c4d74707802e) (w 0x27be2a389f0935f 0x29e62dd85470b9d 0x263a565c0a501a1 0xd642ec85cf0082)) (q (w 0x1a2434688da931f 0x285e2158a169627 0x144a593c5bb1661 0x181a5a5c3290b3e) (w 0x166c4a64b5589ea 0x5400b830496fb 0xca45cec3871703 0x5c3af4ba3865a)))) (q (q (q (w 0x1cc25d2c015001a 0x2eae0068015002e 0x2df6304848316f9 0x116a5d6c42b09c5) (w 0xbec48a4baf87ce 0x109444a800d002a 0x91c5a7489588fa 0x2ec65d18514969f)) (q (w 0xed61f683b10769 0x2b960da8b4f15c9 0x2e925a7c3910695 0x2b943034ba58912) (w 0x2b962a284f11356 0x2ece20083550809 0x14ba515ca2b1661 0x22525dac5490b76))) (q (q (w 0x152c296489588e6 0x1524515454b8a6a 0x1a2433d4a2b8b76 0x155c1624bb78c6e) (w 0x13e0278076858b 0x16ac5dcc4930d01 0x1f445d14bbb855e 0x24e04985d0977b)) (q (w 0x123458b4bbf8b9e 0x2f0623b8a7e962f 0xb82448c00d1121 0x5c38f4bc381d6) (w 0x259238fc00d002a 0x65c4ab4bc58852 0x6cc03b49578c12 0x190425b867a8367)))))) (q (q (q (q (q (w 0x23be2a488ee978f 0x265e307832d132d 0xc342e983b70695 0x2fc0678a649793) (w 0x27e098809e9797 0x2de05b80c10e75 0x2732060c5a90f85 0x16842c7832f0062)) (q (w 0x2f360a884c48263 0x4c205bc0c3016d 0x290c3d441318736 0xe2c5694bcf8f72) (w 0x130c316862f066e 0x126c4b18b631392 0xe4503876495a7 0x2d8c4324bd1806a))) (q (q (w 0xea451c4b6385fe 0x2f4e24d8b029473 0x1bda5eac2c11339 0x2f5e262869508be) (w 0x25825ecca430fed 0xec0274bdb8b2a 0x13e10b82f48077 0x2f7601a80390821)) (q (w 0x102a5efc3350f61 0xbfc18088650936 0x2f8e26082ee97c3 0x1d8a5f2c63114a5) (w 0xcd41a647638612 0x2f665ec87e697cf 0x2fa641782970f6d 0x1ee25f5c2910f51)))) (q (q (q (w 0x66439f4bed851e 0x1b6c0d44199831e 0x8543694bef8d42 0x2fc617782ed010a) (w 0x2fce1ed8099081d 0x13225fac7250b65 0x16a44004bf7876e 0x2fee04484c697f3)) (q (w 0x2ff631e860b0c0d 0x2ffe192854d06b1 0xd82600c1330819 0xa5c5ec4c038796) (w 0x300e2a98c0297b3 0xd7a4f3c0c313cd 0xd7e02983250aa2 0x1ae24f3c60b13cd))) (q (q (w 0x2c8e59586511646 0x301615e82b71009 0x21f2603c6311571 0x19b43168a8d075a) (w 0x1bda43ecab91302 0x18bc56986fb08ca 0x258c1d483370c5a 0x2b4e2048b6317a6)) (q (w 0x2d8e2d581a30a5d 0x19a25fdc08517f5 0xac1984c098c46 0xd401b82629817) (w 0x303e28c8668981b 0x2e925d4c1511751 0x2b5455c4ba588f2 0x97256ac2bd13ea))))) (q (q (q (q (w 0x30460fb81fb1592 0x1f1a387c5850e1d 0x30561538c138552 0x23fa60bc5850ed5) (w 0x3ac20d48ff8496 0xf4c1eb80e29833 0x30760a682f09837 0x2ae260fc2970f55)) (q (w 0x189415e8a0317c6 0x308623c8ba297c7 0x1bac39683bb036d 0x80428e83bb8b62) (w 0x2394205866d098e 0x1774316862f04ba 0x126c15e8ab90bbe 0x13e41248bfc9847))) (q (q (w 0x2b8e571866a984b 0x1f92613c6c901c5 0x30ae1378c2996b2 0x208a616c19716f1) (w 0xeac3364c1f983e 0x846074c2f875a 0x1aec35e80b30402 0x26407186c70d96)) (q (w 0x80435e40e3985e 0x177460d86690d96 0x38e61780e307e6 0x97235dc97b17d5) (w 0x2f4c33689810a3a 0x1b1e15e849b15a6 0x1b2e3fb82a70f71 0x1fa2569cadd10a5)))) (q (q (q (w 0xa9c3db4c0f94d2 0x1322619c7f51863 0x5641798c358112 0xcd4100887c85e7) (w 0x23945e9866d02b2 0x303424d8c230d8e 0x2f32363c2bd185e 0x38c12f449f893e)) (q (w 0x62449b40e384ba 0x126c3638b0090fb 0xbf44e446c7857a 0x13040714b018d8e) (w 0x1f9c31882331572 0x5440ac87a5052e 0x1d043f582ef0d8e 0x30ac15e826f01f2))) (q (q (w 0x127c17980e28d8f 0x38e15e8c0d1602 0x274a363c2730d8d 0x13c44aa49d38a72) (w 0x30cc3638c0e92ab 0x8cc26080e28d8f 0x1f0c147883b15aa 0x207c40082bd05de)) (q (w 0x2152071c0f90b52 0x9bc0718ad58b52 0x2f8c45b40e38d8e 0x1b1c07188131092) (w 0xa5c3d340e384de 0x2b365668afe8d8f 0x2f624aac54912a9 0x2c0615380e30852))))))))) (q (q (q (q (q (q (q (q (w 0x2c043d28291179d 0xbba580c0e30852 0x301c3f34bcd857a 0x25943fb82970936) (w 0x9bc3f280e31602 0x1f92071c2730f4a 0x9bc071880117c6 0x14fc4c440e384e6)) (q (w 0x9cc07187e892cb 0x2c0614787aa81c7 0xcba5e7c2a70f75 0x2f3c3fc49fb93f6) (w 0x70a5ecc0e317a7 0x1b4a5f1c18d0362 0xbbc04281fb14b6 0x225c07c86691242))) (q (q (w 0x233431282bd0ed2 0x2f64426826f102e 0x1bec19b40e381c6 0x3144984bd9940e) (w 0x275607189d4980f 0x2b5c5958b9f1619 0x2c34615c2151847 0x20f414687e30afe)) (q (w 0x195431586270c52 0x22ac43d877b0ca2 0x200c1378821119e 0x38c42b89d511be) (w 0x1f8c6158a0a9867 0x1dec14782a3107a 0x11843e288ab10f6 0x20844018c3308d2)))) (q (q (q (w 0x215c4ea88df04de 0x2c32071c0e3119e 0x19aa416cad7105a 0x1e7a4eac62f092e) (w 0x13cc2884c2b8b52 0xf541eb810e9867 0x29ec09885a087ab 0x68c02181c28263)) (q (w 0xf5e5958b9e8087 0x14825cfc5ab0ba5 0xa9c3bf4c3783fe 0x38c61dc7831873) (w 0x30fe14b87a4987b 0xbbc15b8c418fce 0x30f43fc8c4382ae 0x311e2a685d2988b))) (q (q (w 0x31262c7854f0ba5 0xa440ab83af0f51 0x30f66228c3d054e 0x3112388c71113b9) (w 0x17524eecc3d179e 0x15cc3264bcf97ee 0x30ae4818c2a97ef 0x1e063c0828d0f0d)) (q (w 0x30261ec28f0f85 0xadc2d4883b051e 0x38c4ee8bf91856 0xfa4077841c8183) (w 0x2fe62c985d893bb 0x30633082e70181 0x25ca615c269103d 0x295433449738326))))) (q (q (q (q (w 0xa8c3dd4a55972e 0x312e0a986b8988b 0x231a626c1fb11d5 0x28fc1774c4f8c22) (w 0x20cc14787ba98a3 0x8541eb4c53856e 0x118c1768a5f18ab 0xa3c4198a0308d6)) (q (w 0x21a43b488970f76 0x1fe46298c450fb6 0xb9c33080e30f32 0x314c6284c458182) (w 0x23340718799054e 0x198417387f9188a 0x1f5456e40c18182 0xf4c1bf4c458b1e))) (q (q (w 0xbfc181851e98a7 0x163c3ea850e98af 0x316630486930a9e 0x31160cd86931889) (w 0x316e17e83030a09 0x9f462ec1750355 0x2a1e0a78a8698bf 0x1c1a630c12f0da5)) (q (w 0x312a383c015001a 0x15c429d4c4b829e 0x15962b284fc98c7 0x16762ce87d512ad) (w 0x18b431785dd0e21 0x1e063c087828e23 0x255e147828d0f45 0x319617a8153160d)))) (q (q (q (w 0xadc41c828f0f81 0x7ec1eb88ec98cf 0x19a417682ef0946 0x118c235862513ea) (w 0x7ec42f43d79406 0x30425f83d705da 0x319c1ebc6250cd2 0x1ffc43988a30ee6)) (q (w 0x2b1412f485f91b6 0xf4078807691db 0x1d4e11d875281e3 0x2d321cfc39f1815) (w 0x165c2cc4b4d8b1e 0x2f1e30c8bc68b33 0x2e925bec68916f9 0x18444b94ba588fe))) (q (q (w 0x277631089dc92e7 0x26ba474c54511d1 0x15043ad49af8c36 0xfe630783f88eb7) (w 0x2bca601c0511805 0xe451c4af38866 0x255630489549473 0x2f2a515c6191455)) (q (w 0x186c4ad4bcb8c26 0x2b9630f8ae492b7 0x1e4a276c30309d9 0x298c5eb47938c16) (w 0xeee1d683ba97af 0x2b92388c6250e21 0x14fc2854ae58c1e 0xbb40428c608a17)))))) (q (q (q (q (q (w 0xa543d14c0b85de 0x302c3354c61852e 0x30bc39c87a90c62 0x18c462f8b9698cf) (w 0x177c12f4c5f8466 0x1fea634c12b14b6 0xd6a635c6090c1a 0x5c532435b8076)) (q (w 0x10ac19f4a65801a 0x2b2656489da98db 0xadc637c2a70f51 0x20943188a5698e3) (w 0x187c0da826498e7 0x31de15b878098eb 0x1e1c63cc28f0efd 0xe401b852298f7))) (q (q (w 0x14f429c888898fb 0x33c05f875498ff 0x320e1cf81269903 0x19143238ba307f9) (w 0xc41824c858bfa 0xcb406283fe990f 0x322e3498a7a9913 0x15444a08c071585)) (q (w 0x13cc5c64c07864a 0x2b245b18262971b 0xf642054b6381ba 0x248c3e04c8d8882) (w 0xbc05e8304991f 0xbc5634c9187fa 0x2c7658e89da9927 0x2b8e3188ae312f5)))) (q (q (q (w 0x2c72648cc910801 0x23cc03b4b1d81ba 0x325e3238606992b 0xf0264cc5910a1d) (w 0x1f4264dc6b70e16 0x15dc38446458c8a 0xe5438247d18afe 0x32764c58a031656)) (q (w 0xb1264fc4610fa1 0x262c50183950882 0x32862c88512858b 0x246e211891b08b5) (w 0x2ff65fe824b05f5 0x2ff2651c23313b5 0xa4c3e34bfd984a 0x32964ab8c258f4a))) (q (q (w 0x329e30084f91925 0xbc1fe83211739 0x2bc624d8af0973b 0x1602654c97904bd) (w 0x2fb44184cab88d6 0x9a44a3881e97db 0x9ac63b4cad857a 0xa343e44c77995a)) (q (w 0xaf46568c77180a 0x32b64a3880098ef 0xadc657cc250fcd 0x1e6a63bcc77195a) (w 0x31dc3fd881904d6 0x3043ca4c77857a 0x32b633082e701c6 0x1f02658c2a717d5))))) (q (q (q (q (w 0x1a4c4af4cb3852e 0x31dc6588c3e92bf 0xadc65887e7056e 0x1c3aa4c7798ee) (w 0x1b5c0ad4cb1801e 0x21452d86d78432 0x19a417682ef03f6 0x14ec0f28b82996b)) (q (w 0x32e61348782996f 0x19b42d5870f0ba9 0x257427184750926 0xbb41778213029a) (w 0x1c3e1e384350d26 0x44a4aec26f1971 0x118c550411388ba 0x1d1440783d69543))) (q (q (w 0x2574614881f1012 0x7ec36b4c2998ee 0x1b5e042866914b6 0x30bc1778c6917e1) (w 0x32b425f8cbb981a 0x1b4a65ecc2918ee 0x1b5c63485df13e6 0x30bc17682ef010a)) (q (w 0x32b425f8cbd181a 0x1e9236bcc2918ee 0x251c45949f39826 0x2dea614c8b71827) (w 0x30a25bdc1df03c2 0x32b425f8cb50dae 0x1b5c45b862518ee 0x31de15387f49853)))) (q (q (q (w 0x1b5e36b87b71852 0x1e0a191c3231941 0x1dfc15b8787051e 0x1e2c39a879f07ae) (w 0x31143c143d78f22 0xf5c3ce86d7195a 0x18ec23a8c8a87af 0x311614787a69853)) (q (w 0xaf41eb826f0fca 0x201413587e6997b 0xaf415b83d7197a 0x32fe3a886f6997b) (w 0x296c0ad86d30daa 0xbbc5958217042a 0x280c231846b05da 0x296465684bf0c4a))) (q (q (w 0x20020adccbd0c4a 0x56e1eb815b04e6 0x32b425f86251969 0x1f0a36ac15b197a) (w 0x296c6264cc18526 0x330441d86310cd2 0x1f8417682ef010a 0x56c36a88a70eee)) (q (w 0x257c3d3415b997a 0xaf436ac26f103a 0x257c65d86d492bf 0x56c1eb8cad097e) (w 0x31642a789fa8dab 0x1f5431e8a7b0906 0x30143eac6930b1e 0x27ee15e826f103a))))))) (q (q (q (q (q (q (w 0x188c33485ab145d 0x1f5463384871916 0x32b425f858f0d26 0xbb410a82130dae) (w 0x28bc137881c945f 0x12fc36a89fb1976 0x56c1eb86d7195a 0x1f7c14a88388dab)) (q (w 0x32d43878631052b 0xf5c65684bf12be 0x1f2a387c6d502b6 0x1a4c3ea854f0b3a) (w 0x27ec65a8631052a 0x32b425f86d50e1e 0x56e0ad83d70dae 0x311a14acaed0a21))) (q (q (w 0x1294335459d878e 0xa4461f44a58e22 0x30bc53084a48dab 0x8e40e289828e1f) (w 0x1c4658d8c6f038b 0xd9c1b7846f151d 0x312c361870f0e22 0xa9410a8c2f0c92)) (q (w 0xbbc042814f097e 0x1b5463882ed0182 0xd9c153873886cf 0x12940e283b286cf) (w 0x1fac4f9808503f6 0xbb417786690e82 0xadc3188a5f185e 0x192436a83670fce)))) (q (q (q (w 0x229a0e2c0c1097e 0x2a921b3ca590c4a 0xbd410b836f851e 0x54c1b743b39656) (w 0x2cac231846b0766 0x255c15f82c11406 0x31521d9c1c5187a 0xbd4019846f8fd6)) (q (w 0x11ac23181c506ce 0x1fac58344a59406 0x2cac25281530e82 0x280c231846b194a) (w 0xecc16081c506ce 0x12940e28800894b 0x155c1b743b38766 0x19a4231846b03f6))) (q (q (w 0x2143128a031316 0xecc177814f05da 0x11ba1b7c1c5187a 0x118c2358c250e82) (w 0xbb40e283671406 0xdbc1d982ef029e 0xdbe0e2836f1002 0xadc3d482a30f95)) (q (w 0x315463243b386de 0x1f9a160c2c11656 0x118c23582c10766 0x1d24412883b1406) (w 0xdbc0e28367056e 0x8643a886ec8583 0x31cc62a421991d6 0xcfc20c8bd104d2))))) (q (q (q (q (w 0x14444e684d70c02 0x66c5bc85d10ba6 0x84c2ce86110a9e 0x8644a38a8b0182) (w 0x124c2d581fb0aae 0x19a4231846b0ae2 0x1894501898b13ea 0xdbc0e2836710be)) (q (w 0xbbc0a782ed010a 0x113413f42198582 0x2c435186cd0472 0x1c3c5438c4b015e) (w 0x18c4334866b03f6 0x12fc3bb883b10ee 0xdbc0e283670182 0xbbc0a782ed010a))) (q (q (w 0x1fac49240c18582 0x11ac2ab81fb0e82 0x262c10c866908c6 0x53c06086251406) (w 0xb0417682ef010a 0x1ee2060c1c506ce 0x1eec3e087bf164e 0x1a344b441c58f8a)) (q (w 0x11ac18c8a0883f7 0x189c1c986a68433 0x194432a8a09151e 0x5ec47c4239938e) (w 0x28ca0bdc9c712f2 0x86449242c18926 0xbd21b7c9c71692 0x8e437843b383f2)))) (q (q (q (w 0x7ec432444d859a 0x315454e8a330c86 0x11ac54d84a7153e 0x6dc39080c108ce) (w 0xe4c62a4463842e 0x118c5048a8f0caa 0xaec01989c71656 0x32fc3774463855e)) (q (w 0x1eea237c2cd136e 0x2fb43e287c103f6 0x20520fdc279051e 0x1a34598867d0c36) (w 0x135e23381fa894b 0x190c2cec28f0f89 0x4dc4c384d68ddb 0xabc235846f0266))) (q (q (w 0x1bb459589c704f2 0x16cc1a4818a89af 0x1cac37c831f035a 0x1c0c00d817b0dbe) (w 0x40c07f897106e6 0x282402f813305fa 0x15ec0f281e108de 0x194432a85db0afe)) (q (w 0x9e44e38b2b09ae 0x255c060821708c6 0x98202fc3b305ea 0x15fc32a417982f2) (w 0x1bdc235823882f7 0x281c38d871d05fe 0xbfc37b418b894e 0x3742538a070e36)))))) (q (q (q (q (q (w 0x6b606082bb1466 0x7a40f3801f00a9 0x156235817a803f 0x79e43287651249) (w 0x55c15780c103f5 0x9a43d3427980be 0x1540d6828f063f 0x55c13c89c71656)) (q (w 0x255c06086ed00be 0x47e22c811e80bf 0x190c4b4868d1145 0xea41d58b031126) (w 0x298a0d6c0c11156 0x6b444b827982ae 0x286202fc05f055e 0x17c41c41ad845a))) (q (q (w 0xece158881c8693 0xabc4b4868d0692 0x57c0b389fe8693 0x209c507882914e2) (w 0x185c2df85b7106e 0x124c346867f0d02 0x20c441c87a91466 0xd2402f82af100a)) (q (w 0x315454c892488c7 0xa8c3e4446f9656 0x203c3d3846b08de 0xac44e3865114ae) (w 0x118c31582b3056a 0x2c621a4c34917a2 0x194450480890c4e 0x119c2648a6d138e)))) (q (q (q (w 0xae415d808982ae 0x20ac41288051066 0x118e1a4805f0e92 0x135e1588701102d) (w 0x25121a4c34908c6 0x1a3433f867d096a 0x119c060844c88c7 0x113409b8b1e889b)) (q (w 0x11360ab8a6d03f2 0x2c0c44946ed9066 0x1640d646ef8752 0x1da42378a9480b3) (w 0x119c235889710d2 0x6b631589c70ca2 0x1f8a1a4c2690691 0x1f14235846f0546))) (q (q (w 0x22ac3bd89c70ca2 0x30441e862b10f6 0x1c3e41e82b3056a 0xd2602f80c10692) (w 0x17cc2fe89671725 0x121448047118962 0x16fc0ca472b832a 0xf14242868109c2)) (q (w 0x16ec01e87108ea3 0x1a3425886810ea2 0x124c3a587508e23 0x1ea438888311466) (w 0x1d2e346880516ae 0x190451e87110f4d 0x89c2ea47d58c7e 0x15c425a86710f92))))) (q (q (q (q (w 0x271c327875108de 0x1d141c483c50f4e 0x28f440787471012 0x1d2c15982b50562) (w 0x188c02f82af0d1a 0x11be1a4863f0c82 0x17c23783b31071 0x2d5c38887a88767)) (q (w 0xece13483b288df 0x135c3118aaf1065 0x1bb21a4c34900be 0xd2412a805f1056) (w 0xad40d643498766 0x1c3c1d983490566 0x1fea02fc0c100be 0x1fc43a087eb06de))) (q (q (w 0x79e44981e6835b 0x5e656281790bcd 0x16dc11c811312c1 0x1a0438e87510bee) (w 0x124c25387a50cfe 0x25a43fb80dd130e 0x1f9c32187ff0d1a 0xaec4e387430fe2)) (q (w 0x17c15780c10562 0x44e02f87e5097e 0x1d043f580890ff1 0x1f9415c82bb0fe2) (w 0x218a044c05f0226 0x6b43e385930a9a 0x1fc410981f918aa 0x271c03c87eb0e82)))) (q (q (q (w 0x53402c87a48227 0xe243f7811305ea 0x1ff44b08133066a 0x16ec2db8b03130e) (w 0x1a41e687f70926 0x2d444b4867f0cfa 0x186c157868d08c6 0x16602f87430112)) (q (w 0x1a60998137130d 0x16602f80590ffd 0x9940df822d0731 0x12d4338898701a6) (w 0x1c443a887f70926 0x17fc3a1861b0d1a 0x1ffc320863f12c2 0x22415780590f4a))) (q (q (w 0x4b4535405980be 0xd261d586ee8227 0x1fc404482550899 0x22602f80590ff2) (w 0x2221d9c5bb0d09 0x17c02c87f90e02 0x22638087e680b3 0x30402f80591005)) (q (w 0x1641488c3c80b3 0x17c61f880080bf 0x31bc3f3405f80b2 0x17e02c805f1076) (w 0x17c15880591855 0x2332226c0591002 0x299226bc7c3090a 0x9a45ac4671802a)))))))) (q (q (q (q (q (q (q (w 0x32dc3fd46ed8562 0x11741548adf0f8e 0x131c26287a5077e 0x2584386838905ea) (w 0x124c25b85b7036e 0x19fc33e87fd00f2 0x1ffc343894b12b6 0x1d0c30c82b50566)) (q (w 0xac43f287410fe2 0x270c4b587f902ae 0x17c37682af0182 0x120c4a6405f889a) (w 0x17c36542a98b2a 0xb0433f405f889a 0xac4147883a8d97 0x1bbe19a888c8ddb))) (q (q (w 0x19c2386c493130d 0xac45f54671870e 0x1c3e13482a70f4e 0x243a3a5c6870ffd) (w 0xac462047518102 0x25324a2c44d0e1e 0x2582247c595091e 0xaa634485b70552)) (q (w 0x9940df81b910c5 0xaa44b085f10b2a 0x34c3ff84630b6e 0x19fc33e8493081a) (w 0xf4c157868916a2 0x186c3a180c11386 0x113438789450fca 0x13ac2b041b980be)))) (q (q (q (w 0x30542b881c714e6 0x1fba154c6330cbe 0xd843fe84eb98a6 0x9940df81bd036a) (w 0xedc5eb82a90be2 0xccc4db86b908ba 0x2fec26284c701a6 0x124c2d589871606)) (q (w 0x270c157867f0cfa 0x186c3f587410fe2 0x1d2c0fc80690fca 0x10dc0ab82f50f4a) (w 0x1c3c4a281b90ff2 0x3e402f8409089a 0x207a02fc0c107da 0xac440b40698562))) (q (q (w 0x16543da41b99066 0x253c2cd8b3c837b 0x16415388de837f 0x3043e2805f0182) (w 0x17c060880300be 0x17e4e588de80b3 0xaa602a89c718a9 0x1a3440e443785da)) (q (w 0x1c3e2db8890889b 0x65448084770e56 0x22462428a7690c7 0x15459582151539) (w 0x16448148df938e 0x209c5d786e4928b 0x19ec3d485b71122 0x27fa4a7c6190962))))) (q (q (q (q (w 0x25a4108814311f6 0x20e43468b31129e 0x251441982ef029a 0x253e02c82e71062) (w 0x2d72367c1e10d9d 0x21742ea495b87ce 0xfca4afc891078a 0x9fc08783d5088e)) (q (w 0x312c0db86cd150a 0x35407d81f702a6 0x97406c82ef05da 0xf56119805904be) (w 0x25a45a887111149 0x256c53f44478c32 0xb840ca81431122 0x1de433d82110b6e))) (q (q (w 0x111e22384b10c32 0x7f40ba836d0d9d 0xbb44e3864f01aa 0x36413f827d07aa) (w 0x295c606825f04ba 0x35631580590466 0xea425381f710b5 0x37458e8a3304c6)) (q (w 0x137a0bac40917a2 0x23ca0feca710872 0x35423746cd8aa6 0x2fb2237c9690faa) (w 0x224c432881507aa 0x256c51e46cf8eca 0xb840ca81431122 0x3542db85bf0e8e)))) (q (q (q (w 0x12c4173894f1662 0x268c448471188de 0x1f5602c80d516ae 0x1d1c51e88f712bd) (w 0x190431f86730faa 0x12c423787110c46 0x20e406a881c88df 0x11be346846e8ce7)) (q (w 0x251440b80d51065 0x19cc23786ce8e23 0x1f22339c28f0e22 0x5d4404880f0552) (w 0xbb44e3814f02a6 0x19cc2048bd105de 0x251402c80c10546 0x1ea421b8ca48ce7))) (q (q (w 0x1ecc17780d5029e 0x19cc3d387ad0e72 0xf5441d467380b2 0x229c3bb881f10ee) (w 0xf5633987c3051e 0x19ce2c8854d0b9d 0x23aa1eac26907a9 0xbb40a781530552)) (q (w 0x22f2367c05905de 0x1e4024471198c6 0x216e02c82ee8fab 0x25a459882db0e1d) (w 0x102434686430e32 0x2244237870f8962 0x1024258885b029a 0x1f92237c7a50d1a)))))) (q (q (q (q (q (w 0x271c0a7815302ea 0x11bc3fb82ef05da 0x11be25f80590182 0x1ffa38cc9450ff1) (w 0x129a237c71908de 0x32ac32748a58e3a 0x176c27484ef0ca2 0x2d0c36744ef938e)) (q (w 0x53c15484ef11e7 0x1ff429e82ef05da 0x1fc43a087eb0fde 0x12c45d6495b80b2) (w 0x32ba4afc68d078e 0x2d0c0d649678c56 0x15c42ec85370a9a 0xaa427789670c9e))) (q (q (w 0xbb40a781530426 0x1d043f587fd05de 0x1ca20d6c0590fe2 0x1a340d647298d1a) (w 0x256e3ff895b078e 0x2f1c448863f12c1 0x16ec34684b1164e 0x137c07d870c92cf)) (q (w 0xc4c4e4845d1276 0xcf43fb8a010ff6 0x3e40a689670872 0xbbc3f7868d07da) (w 0x23d450d470d80b2 0x1643d2870d078e 0xf543ff895b0d1a 0xf5440083d50e32)))) (q (q (q (w 0xfd44a983f687ab 0x1ea21fac53f0626 0x1644ed82910466 0xccc2c643f7854e) (w 0x14e43d8851f0856 0xfd634483f509d2 0x1c365be8c290f69 0xbac5c18cb70009)) (q (w 0x2c6c2158c4b0f62 0xccc0d381a50b1a 0x147c29080af0162 0x1ef4274853907ea) (w 0x2cc455385ab0e1a 0x1ee40e286190962 0x270c02c80f907ee 0x1ecc39c87ad097e))) (q (q (w 0xf5434482a70f4e 0xf5415387c10182 0x4f4170400584d2 0x278c2c288d2838b) (w 0xa9c1ea43f58b12 0x1602c800518a2 0x16fc2e5819509c1 0x2f1c4ed87f687ef)) (q (w 0x16144b084ad07ee 0x25343a187ff091e 0xa5c3f38233090e 0xf543d280590fca) (w 0xfdc5db4589800a 0x123c2c28961095a 0x1ffc243894d0e86 0x1e941ea85890c36))))) (q (q (q (q (w 0x12dc48d43f7800a 0xfdc38c448f87ce 0xf54002874b000a 0xf56636841c800b) (w 0x108a1fbc5531351 0xb7c23143d587aa 0x251446445898c36 0xbbc1be8a088b1b)) (q (w 0xf343de87b10626 0xf40a3807710c6 0x1a34204833f0846 0x257a1bec5bf0962) (w 0x211a1bec37d1346 0x111c3bc870f0e56 0x25a42df837d0f86 0xb9c34684b11662))) (q (q (w 0x14e447982ec86fb 0x1da4463844789d2 0x163402c8869112e 0x3f41a6458d928a) (w 0x14fc189885b04c6 0x3f602c8817118e 0x18343088b2706f9 0x17ac02c85e90bde)) (q (w 0x68c07e434d800a 0x27c429683331556 0x23342c685490b76 0x10242f485ed069a) (w 0x1430689450c22 0x17bc2f48a1681fb 0x354149894e869b 0x17ac3e0881d0fbe)))) (q (q (q (w 0x54c0a782ed11be 0x102402c800505de 0x1430688db01fa 0x250c41340d581fa) (w 0x216c0a6890108ba 0x17a42588aa701e2 0x25a416b8b310b7e 0xf5400285eb0d1a)) (q (w 0x17ac2f484b1164e 0x354078c0050bde 0xdf602c844681fb 0x1c2c19c83c10695) (w 0x54c381869f0dfa 0x282423582ef1692 0x164189853f138e 0x2aac4f74339928a))) (q (q (w 0xdf44648339110e 0x21a444b8769118e 0x10242f680fd128a 0xdf207ec0050c22) (w 0x13a463e88731146 0xce444543c18a72 0x235c1a688731146 0x102425888d30782)) (q (w 0xd3600280fd0c22 0x3f41a689451195 0x1cac5e084e081fb 0x16fc1e687c302ce) (w 0x12c45988589154e 0x23321a6c7790d1a 0x17ac2f4834d128a 0x1430680fd01aa))))))) (q (q (q (q (q (q (w 0x1430680fd11b6 0x17bc2f483d481ab 0x11bc078871881fb 0x3c606a87ff01aa) (w 0x1e940ca84871201 0x51c01e80771002 0x2cc433f80fd0b7e 0x17a4258868d164e)) (q (w 0x3c406a80050bd6 0x3c406a871881e3 0x1dc4238b5281e3 0x3c406a87fe81fb) (w 0x1034525852081ab 0x124c2d585e90be2 0x17ac2f4867f0cfa 0x1a34440888481e3))) (q (q (w 0x230445f833903e6 0x219445e837d06de 0x35400285eb0ece 0xd3602c82ed0426) (w 0x16ec59785491929 0x7cc40e881b0d1a 0x1d1c404836f06fa 0x271c1a681751032)) (q (w 0x18441a48bd105da 0x216c237814f02a6 0x142f580590182 0x230a0bac0d5128a) (w 0x20021a6c7f70c1a 0x7f21eacc6b1502 0x124c4e8845d1666 0x1a341f680f91466)))) (q (q (q (w 0x1f54081444781ba 0x1abc41d8c4b108e 0x23b45078233034e 0x1ddc02c89db04c6) (w 0x3743bc8877114e 0x16ec526867a88df 0x111c058846f11b2 0xf4c40f80dd0d96)) (q (w 0x183413b44478d1a 0x17a417380f9088e 0x1ffa223c34d0bd6 0x111c237c8db0c1a) (w 0x5d606a800502ea 0xdbc13181f705d9 0x231c42d814f02a6 0x183430880dd119a))) (q (q (w 0x21a444b8769102e 0x251402c87f91176 0x5d606a800502ea 0xb5c2b888f11061) (w 0xf34252888514f2 0x1a342c485bb0672 0x1d9c0ba82550bd6 0xdf445f89451176)) (q (w 0x1443288930eca 0x184445e88c101aa 0x35400287f7069a 0x10e413481ac8673) (w 0x3ec4e8845d09ca 0x118c24983cd130e 0xfb407c8a290cfe 0x17ac2f485f10182))))) (q (q (q (q (w 0x35442d814d02ea 0x1a3400283d50672 0x1d642c441ad8a36 0x14dc2eb83cd078e) (w 0x19e43678c531686 0x117427781fd0926 0x3e453089d10552 0x53c0a685eb07da)) (q (w 0x3545e8834910b6 0x16400282ed0426 0x8e2154c1750d1a 0x129c0fe871d08ba) (w 0x8e64e383ed0926 0x261c07d82a90359 0x53c1a4868d0472 0x30406a8945029a))) (q (q (w 0x141ea885b01f2 0x18443fe41ad8672 0x219c2c442a991a2 0x28044f7876f0872) (w 0x274422e81ad0552 0x261c58180fb0666 0xfb407c868d0472 0x5d42f585ed0182)) (q (w 0x216c0a7814d128a 0xce400283d50692 0x313c38c41ad81aa 0x6b64a28005035a) (w 0x27141be8a310e05 0x2c0c07d82ff14ba 0x271c5a48239130e 0x5340a7834917a2)))) (q (q (q (w 0xf4c06080f910b6 0x19e43664239928a 0x1f0c0ca82a983fa 0x3e43bc888d0b12) (w 0x35411c85eb07da 0xf4c27480f105ba 0x11744e281750d1a 0xd36002853913a2)) (q (w 0x6dc06b8a850229 0x3fc17580db1686 0x298427483d300b2 0xf540a682a887ab) (w 0x1fbc3f3858900f2 0xc6c1a6860d0e86 0x274449d89c508ba 0xd242f583ed01f2))) (q (q (w 0x3c416b80d517a2 0xf4c0d6853909d2 0x5d400283390d1a 0x14840b989368553) (w 0x18d437b85b30632 0x1ae408a872d0c66 0xf4c06d80d7036e 0x2f0206bc4e90a72)) (q (w 0x1a3455381fd0e56 0xbaa08ac779032a 0x35e07d80d71686 0x162403c8115149a) (w 0x21dc3bc883b0f86 0x16406083ed01f2 0xd2411c85eb0bd2 0xb5c16e80d517a2)))))) (q (q (q (q (q (w 0xf4c29c84e901e2 0x2c40ba80050d1a 0x124c06b8986822b 0x121c0ca807903fa) (w 0x1fac3f387a50b12 0x2c408a860d0e86 0x2f4416e82d70552 0x14e427480f10692)) (q (w 0x16406083ed01f2 0x5d406a80050bd6 0x1a340d6833907a6 0x236430687fc81af) (w 0x10e459a89ee81e3 0x1624243819510ce 0x9a43a188010f4a 0x19ec33e849305ba))) (q (q (w 0x8e406b80f10b76 0x17b41f680f90d1a 0x35400285eb0bd2 0x35e0d6833902ea) (w 0x23242dd81b50a95 0x1da430688cd06fa 0x35c3fc8869112e 0x142f485ed035a)) (q (w 0x35e4a2817501aa 0x3c63ff861111a5 0x1c6c19b84a71605 0x298438186f70dfa) (w 0x4561e98a5d138a 0x45407d818b130d 0x53c1a489c71692 0x251406083c110b6)))) (q (q (q (w 0xce406b80f108de 0x12f2002c00501aa 0x53c21b40d588aa 0x22ac3bd805910b6) (w 0x1f8c060800510f6 0x1406087c50546 0x17c00280c11006 0x1440180c1000a)) (q (w 0x12dc20e40058182 0xd54211405987ce 0x25f41e440c19272 0x3c62128ac081af) (w 0x21cc451877300e9 0x18dc4c840fb94da 0x5d60488170822b 0x32620c5c1b51769))) (q (q (w 0xc9451041959746 0x35a0d6c553032e 0x154c1e3842f0902 0x7f62128a3681af) (w 0xe0211cc58b1865 0xaa630182471356 0xbd410b86e91205 0xa3c3db42dd82ae)) (q (w 0x123a19cc0050637 0x1dac19f864108ee 0x1edc0a6889112be 0x12c45158aa705de) (w 0x97445781a30c32 0x20bc11982b113b6 0x204c07c88b50672 0x204c16e80051162))))) (q (q (q (q (w 0x1f5c4308761111e 0x22a219cc005116e 0xce43fa43498c86 0x176219cc269000a) (w 0xce43fa434d8b22 0x297c5914339800a 0x22c434688b486fb 0x21843b0888f05ba)) (q (w 0x1fd21e0c0050fae 0xce41e0881304d2 0x28aa19cc005116e 0x4ec19f83cd0366) (w 0x22540fe872909b6 0x18644b680f1154e 0x109425883e11272 0x15ac29285c48367))) (q (q (w 0x25a433d860705b2 0x12c430c8643047a 0x136c09d81748783 0x12c41f0893903fa) (w 0x84403b4175884a 0x25a433d88fb028e 0xf040ba88950c7e 0x25b407886131246)) (q (w 0x12c41f089390c32 0xd2417740f1884a 0x12043e041759072 0x20720fec14d03fa) (w 0x6cc0fe8175080e 0x1af4452840c82eb 0x7f63dc87b301ba 0x177c2ee8629151a)))) (q (q (q (w 0xdd420643498c9e 0x2a9406e862907b2 0xd242bf83758f72 0xaec59584bf0cc2) (w 0xa3c02782ef0572 0xf6c50681aa8693 0x1b7413080b50006 0x1ae44878ac50d8a)) (q (w 0x40c15d801b0d52 0x85c10a82ef01fe 0x1d2441580dd05ea 0x141a48831104a) (w 0xf0662288048693 0x2dfc0fe43498692 0x2cac1ba83690afe 0x85417641fd8e72))) (q (q (w 0xdd60fe83698572 0x177431484a70819 0xf64220840c8793 0xf24328864f0fa2) (w 0xf2635e81b70e3a 0x1d2441583d581ba 0xda41478831104a 0xf0425f866106ea)) (q (w 0xd261a4814f02a6 0x18ac11982b11211 0x323419a881a86eb 0x15fc40c87051402) (w 0x2cac328864f0af6 0x1e9c06b833d101a 0x1d1c404880f102a 0x141a4862b06ea)))))))))) (w 0xd7897e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,5704785945),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(15,81002014753200038947930128),(18,574470677118448055489593131141),(19,9408938482908637126819),(23,9003002018649834406021),(25,2147688455),(29,905319193217540233),(31,126456052408487),(33,1044931881579372553),(35,1188963496839159812),(36,1188989885118226436),(39,35737148063761),(42,68725181620269),(44,9408947483511224983702),(47,139650124464252),(50,14942214005766452543494),(52,9297978736455878959163),(57,106114751643782),(58,20771155021009460529056559064525676550),(59,95668115996806),(68,837768495126814805),(73,77380144857966264442298513),(79,20272937941219549022912573538493153303),(84,117658147291287),(85,959369535638675603),(91,729669461565677652),(93,815240603533221972),(96,631423777164772998001934770326),(100,549474892626935839),(106,1144036915261628574),(107,2854842513473736564433435707538446245874212889),(108,32439284260889),(113,139653010686105),(114,84023517546409379762479112),(115,8707894651364685938852),(120,42540468473845467976275111301774483608),(121,819742003801809042),(122,963857191877664914),(123,963870386419859607),(125,594249001367806608027028922393),(126,5192928283521803781939608538972294),(132,8560081975006121369749),(137,34636696854548),(138,1148557009375502556),(141,8080516166485946712196),(143,122606016749714),(148,53332488216599),(152,5192923331761572853466408125366472),(160,950359038251647110),(162,1004422576154566802),(173,954832945695694872),(174,237708063957665923211175526406),(186,77380661308241987006545985),(188,7971289056390106629433195319312388),(189,68725651382317),(191,89070240825411),(197,1148550411634393271),(202,4949504701120663904890212757184717),(204,864790645331607616),(212,1324087980348203042),(213,1324114368627269666),(214,1085493418573504685),(217,9445881516150522306773),(219,15089787958356128956422),(220,8264979114614571147327),(222,9335137999115062558876),(223,633901773896676368766358823117),(226,7084410014100092207265),(230,127006143783075),(232,1085496718316232877),(237,1053944579265757355),(243,529870376669163829950157144080),(253,75564874330934977625849942),(254,291307628586134254670351126474879626584080),(261,1008921229187940496),(263,131403183644834),(268,68726255427661),(270,1031445275377049801),(275,1085464828586475654),(276,5192893615759615162255549444726960),(278,132503030710406),(284,9003069581441411424420),(316,53331616079897),(330,604186074354943536047022768328),(332,1139543212245663925),(335,1581100),(338,16980025388),(340,574473397312222656696186847366),(352,1004350551364132889),(354,38388006958738543791849521),(357,2555776748051376657561661292544006),(366,2535541384400568912233950777384966),(367,1148522920622030982),(370,7084410011900531949695),(377,436899745752399889),(380,83019436843078),(381,109412279795844),(386,887298196832829572),(387,89070240825423),(388,950348591616016516),(389,1022406185653944452),(397,116560783384660),(398,11953868503918762827780),(399,12147982390),(401,8892375604549394178212),(407,954875284611965060),(408,1026932878649892996),(411,179227241021511),(412,9408974501257744490521),(414,14362935495),(415,15436677319),(416,15436792007),(422,77380144830940816776732848),(429,534852968530387177594783252633),(431,8449581680389965529241),(435,16912474191),(436,35737819275309),(439,2535551290036946105958170873692166),(441,14942340130748496445506),(442,562985691509088301),(443,923326993851793540),(446,1393962648821693004585074715262602820559437830),(447,463922444504809545),(448,986377388634980484),(449,1058434982672908420),(451,128657491853447),(460,9445818464106941358256),(463,125357748953229),(466,33249297426088228964196377),(471,69823350923296),(472,139103926198485),(473,77078245480487479651582142),(474,128657693253756),(477,18445188629502782599727253331441336326),(479,1513254010118275088),(484,1405117104643390439341585210499228317515907078),(487,1139531116543770772),(490,11510719321238654479086268764529733556546434105350),(491,7822104104220903350296),(495,14942268070955837972498),(501,75566940623001157109194899),(506,139104127500388),(507,9408979020804519493833),(508,8560320693827207323812),(511,990910679573102740),(525,999917878962077846),(528,2576128491667288936085706539925510),(550,1157565307067744310),(552,9076793500193768792262),(553,9445881518899032973502),(583,5172633493307874108342654270357656),(591,572010485164548127),(596,12913288357382577635358),(605,1144037465621479582),(606,1144036915530088606),(619,1135028615890567264),(629,7379508334047905112149),(630,250093812170447533423001124868),(638,1053968771944571042),(645,486444290798067748),(649,1062977070777794724),(651,549497985189953586),(652,67626139820100),(663,1071984270166769830),(665,990909029164671124),(669,486445391383535689),(684,3984965149814021595204),(685,549500184615862322),(690,1067479570826682530),(692,8744815141316914987162),(694,1144045712696983726),(704,269902968788186869195566759980),(716,1085497816955330684),(718,139650527567998),(720,1139543212379906244),(721,1135039063399366828),(724,69827377766485),(728,1648378493627318318),(729,1648386740300103726),(737,9445881521098727104687),(739,1144046262788374702),(740,1004400035360940166),(754,3800421132487614578713),(802,74357608907455764484284594),(812,8191327264458348740791),(824,75566940623005555088785586),(825,77380144857962414540955849),(832,1153061708313116862),(833,131957100593356),(842,53332622811168),(847,14352044320389790793794),(848,14499438098204019703812),(849,14647012050793696116740),(850,887309743919513732),(851,14794766178158820032578),(852,14610172612439680614406),(853,14832083052),(856,3252489),(857,193141617416327572405648146436),(858,3219725),(859,14351918195407746891782),(860,14462598659850004201478),(861,9334867738600017420310),(862,14794640053176776130566),(863,9777152703221035737092),(864,15906611325),(865,3219805),(866,3252501),(867,139100771762230),(868,3252503),(872,3350811),(873,237708063293524588112805756934),(874,2072763),(875,1026937271796375576),(876,8449599696438547783828),(878,3252519),(880,3350823),(881,3219755),(882,1053962173263855674),(884,20771155021009460529056559064525438982),(885,33551602663466231138893870),(886,76169005064209636444856375),(887,9298059801251721961543),(889,1139532766214004890),(891,14499618272979467206722),(892,3252549),(894,3252551),(895,69827377856604),(896,68725986992187),(897,14610298737421724516418),(898,262472305979671137239970709570),(899,1053962173263970376),(900,15053020595190753755202),(904,71637267491291341035053129),(905,1144003375592931454),(911,1053967671761666148),(913,486445941139071012),(919,89070912028804),(920,963859390498111574),(921,98966919331972),(925,954852191243370580),(927,864780198695960640),(936,23576710034333555604135940),(937,99517815881782),(938,729666712316706840),(941,1099010815733571757),(942,1134996176338190460),(943,1008895386771816544),(945,604181237950387018668943917188),(949,1053962173800874068),(954,9261238419632245866620),(960,83566776385560),(966,9003078578194030895252),(969,5192923331760982463072209833967816),(983,8449599696438547857609),(986,128657491853468),(1000,123315045777652445849600045),(1014,67103352950441143751065734),(1017,1085473624947933318),(1029,8191345281055680061594),(1032,1148524020670529670),(1046,17614238560734473457059873699915997190),(1056,1022438076189417620),(1059,1148522920890466438),(1070,105015240040582),(1071,1135039056016220225),(1077,1130524467246309524),(1079,9445881521099733712991),(1082,9076838541684244783250),(1084,1139548708125474840),(1086,463926291520135173),(1088,5192928283521619269470572959350918),(1100,866596112242180292797012377630),(1102,15053110669932885622814),(1104,436884899660742664),(1106,14757962765303624187934),(1110,77078097884011944036024486),(1136,1053962173263904832),(1137,423386197889835030),(1138,436896996973273119),(1139,391858252256043033),(1140,1099005318040944813),(1141,23575861470594266571079686),(1142,118779397026608461018873860),(1143,9445818464107210006701),(1144,8389492795),(1147,15905824890),(1148,2150158270771006118228631549427716),(1149,864796144299327633),(1150,81915763957782),(1151,75566940623001157109244051),(1153,53330676531225),(1154,283744370790965256),(1155,1085494519158710445),(1157,4058752127205888016406),(1158,109963310071866),(1159,23576710020813959689478148),(1160,13423026248),(1161,9003002018649833939091),(1162,9076798002144061595846),(1163,77380661380308928101400766),(1164,122604070322286),(1166,1108016365720871078),(1167,9076770979996407218326),(1168,69823350890544),(1170,2150158270771006118235229424582662),(1171,572024229194063927),(1172,9445818464106941382849),(1173,128106594992228),(1174,9445818464107210014913),(1175,7859114700806403817619),(1176,567045152502920110435027959940),(1177,954858789118541908),(1178,71335183677958597983772873),(1179,56631627382820),(1180,9408839395470833500310),(1182,9003002020299303198868),(1183,1139532215987470420),(1184,8560320698775009566884),(1185,8389361723),(1187,69827377799213),(1188,8523368657784919367830),(1189,1148557009375518910),(1190,9445881522748867313884),(1192,572025879535296567),(1194,1139543212379906229),(1195,12550840364),(1196,9003074085041173471428),(1198,1499160),(1200,128657491853492),(1201,572024229395619902),(1202,499958389288804420),(1206,1108004270019068039),(1207,549474892626976794),(1209,1062977070777671843),(1210,8523395679382683590806),(1211,8707908163813708046537),(1213,69822948237334),(1214,9445881516150992011439),(1215,1157564206682996820),(1216,69825297104947),(1217,571991241496346666),(1218,468414498119122961),(1219,51682885672982),(1220,499958389490360388),(1221,8523849836),(1222,59380540940324),(1223,42540184510209612195661434540143157406),(1225,1139541012483932224),(1226,77077913371531360161218726),(1227,8449581680390569140357),(1228,1062978720045375689),(1229,9003096604688644874436),(1230,53330676531231),(1231,1099008066954502307),(1232,9003002020299303198916),(1234,9076883580983483097286),(1235,77380587593335932066791632),(1236,9408979020804519690448),(1237,1044961022799683717),(1238,1040457422299799716),(1239,9408938480159858057399),(1240,73752924596188818204934349),(1241,134706349531311),(1242,1085495068914647213),(1243,2555776747748960717202868393869318),(1244,563009334029361188),(1245,3691397127),(1246,4612172464368527310884),(1247,752158319288533062),(1248,9003074084491283415204),(1249,16980598910),(1251,8389353557),(1252,50583374045252),(1254,9003096605238333579428),(1255,141304223744064),(1256,50583374045204),(1257,60480052568134),(1258,69825498669118),(1259,77380144848956864352264368),(1260,463926292795432998),(1261,391847256133091353),(1262,999917878961954963),(1263,68726255214637),(1264,3837359656632313847816),(1265,1139541013557887076),(1266,9003002018100078518420),(1267,9335025395928627650713),(1268,9113790571682373214404),(1269,77380144853462115059105968),(1270,9445872512250876231885),(1271,9408924972110828871878),(1274,69827377741886),(1275,53332421566534),(1276,463926291855884326),(1278,4990007617582793082266799927664660),(1279,837765198806908986),(1280,1148550411634647238),(1281,8523849820),(1282,9003096601389707141321),(1283,47834460635158),(1284,68725651447876),(1285,35738087776304),(1287,3800421139085892444185),(1288,83019436843090),(1289,3210102802482041643047),(1290,14832099453),(1293,77380661380308376802107568),(1294,2150175607069896720337866078683142),(1295,9445818463007228428464),(1296,8892375604548789969060),(1297,9445881518900375281854),(1298,14832083003),(1299,77380661380311125580972207),(1302,563017030879158357),(1305,423386199433338905),(1306,8781695141208057897161),(1308,3763460089245669244944),(1309,139103657435238),(1310,1053962173263822902),(1311,1008892082800304153),(1312,963857191877664917),(1313,572010484829003835),(1314,1139541013222342836),(1315,119688341966159519812812806),(1316,1677885447),(1319,9224362949183414198299),(1320,9003074084491283243209),(1321,572024229194113083),(1322,4990047236500343923828955613192247),(1325,69827175915551),(1327,35738087579673),(1329,6510207008),(1331,141304359002208),(1332,16980025408),(1334,53330676416537),(1335,139105066909876),(1338,1139541013557977306),(1341,9445872513900143747292),(1342,122604070322238),(1343,1135035763589218428),(1345,35738288906265),(1347,119686534126683053747281926),(1348,9408938480160462266546),(1351,6174711875),(1352,6510313551),(1353,1085496718316462281),(1355,16107610156),(1360,68725584339012),(1361,572024230267805751),(1362,47152018080079915230937104),(1363,9445881518900375281886),(1364,549493036112338963),(1366,131400163344478),(1368,633898146676459638310772990149),(1369,1062977070777917636),(1370,262469585527588075253608267780),(1371,572024230268117079),(1372,572024229194113079),(1373,572025878461554743),(1374,106115355811898),(1375,71335183677956398759051412),(1377,70126147119328882098208916),(1378,14499438109751106387972),(1379,544758907139085341769740632196),(1380,4685968438514153873433),(1381,6641530511650326749316),(1382,4949472510447811757483962417119432),(1383,604183656060523895077528502472),(1384,819743653069250706),(1385,9335083949869401145408),(1386,9298023774103567769664),(1387,53330676473887),(1388,1135009372893569078),(1389,73752334255334215747051668),(1390,1139543212245663908),(1392,9003002018649834152084),(1393,4381532852081638356040501611159607),(1394,9224412494277075681463),(1395,8707908163813372436644),(1396,1144036915530088609),(1397,4058752127208774099017),(1399,633902075796053851399440351440),(1400,4685909891718998056985),(1401,9002970490153102155909),(1402,69826371108955),(1403,75566940623006105717063858),(1404,4058752127208035762198),(1405,617050328923709510),(1406,2576170576490284032236265043787782),(1407,9003002018649968648388),(1408,105565667106880),(1409,51682885673030),(1410,4612172464368527310916),(1411,21103644591356310488466182758950109190),(1412,563009334029361220),(1413,2150185509078721673959301611405318),(1414,17614238560734473457059873699916021766),(1415,980486293957030778804621639746),(1416,119688268377361402070417474),(1417,141304358772860),(1418,8389402715),(1419,9335025395927688126617),(1421,118780098020886115820675078),(1422,391851654649405465),(1424,9076798001593970114583),(1426,14462814860124271362078),(1428,9445818464105330712752),(1429,8389484589),(1430,53332622319625),(1431,9445881521099398504607),(1435,9076883580983483097254),(1436,999917328065290387),(1437,9335115478367811158212),(1439,9408965512754818982063),(1440,1148550411634622662),(1441,468430992672432175),(1442,10883930309550351187974),(1443,119687235224564391571881990),(1444,8389484645),(1445,8560320691627646886052),(1446,1085497817693896828),(1447,3837341646082565283910),(1450,75566940623002805772632227),(1453,572024229798092847),(1455,9445881518900173562039),(1456,69827377872990),(1457,574474000999981850562608422937),(1458,9445872506202085826686),(1459,3837359656632179630088),(1460,436899746289295377),(1461,21104029984379203205912739140348280838),(1462,4949472510447701054496573549084804),(1463,36876296268389996135145517),(1464,1108016365787996323),(1465,959365687549337749),(1466,100617395003524),(1467,127008962560183),(1468,1112518865903722660),(1469,3800484182881995169835),(1472,8634058123378244501636),(1474,1112518866104737967),(1475,68726725288013),(1476,68726255525965),(1477,144128933380644872),(1478,9003096604688644874404),(1479,13540261456164526620678),(1480,486444290798067732),(1482,8449599694786998206597),(1483,69822948237350),(1484,572025878663061566),(1485,15905841277),(1486,604185469449262325870014120137),(1487,8892393620597372223599),(1488,9076798001594171441305),(1489,1053968221517553861),(1490,1139539363417989216),(1491,563005484933226569),(1492,123616244075262640916799494),(1493,1053962173935091798),(1496,604185469892033728732838142116),(1497,73752592523266994701131924),(1500,1153061708312854623),(1501,1153061699789250623),(1502,619044377030187124733630783666),(1503,9445818464107210014865),(1505,532372252379549026161985265815),(1506,1139528917520195737),(1507,1153061708313092311),(1508,4888650045273935947001352677826630),(1509,619044376439724661944037318790),(1510,69823350890528),(1511,633898146676459607517467213856),(1513,16980377696),(1514,69825498456095),(1516,14462706768784740909078),(1517,9335137999115062558900),(1518,6308945927),(1519,900805694293991495),(1520,117656267792451),(1521,8560329678483788947592),(1522,69825297129531),(1523,3837386685926861209608),(1524,139102448681018),(1525,139100368896058),(1527,163424407381511107640194809860),(1528,237708063994631475549702389766),(1529,47833453600787),(1530,1765480330611736622),(1531,563017030812082268),(1532,77380144830940816776495277),(1533,53332622581777),(1534,5132058766047005994802239208120452),(1535,72846230213461798211363014),(1536,423386199232077855),(1537,1085486270942593169),(1538,837769594772398143),(1539,69218973125754595333841030),(1540,137997233012798),(1541,237713202408993703785947922438),(1542,4161200135),(1543,16980115520),(1544,571991241227903023),(1545,8412670130559935741997),(1546,16979828780),(1547,76473450488741795987030100),(1548,8191327264457341788313),(1549,10256772556582583205911),(1550,88515048620080),(1551,139101106339898),(1552,9335106469518751998149),(1553,170157302175528129783450955514526300479494),(1555,14647102120587623063570),(1557,138550612820022),(1558,1112518865903722669),(1560,139102449475668),(1562,436899744678412305),(1563,4058752127208773902383),(1564,139100368863256),(1565,16979787800),(1568,16980017210),(1569,9334863219055458263065),(1570,102816552493110),(1572,9335137999664482746544),(1573,118477608307068424572575750),(1576,1008892082800541721),(1577,463922444504834121),(1578,20771013044145257318815120054573842438),(1579,60480119693379),(1581,59380608049219),(1582,1324114368627302439),(1583,88860733674071217379139630),(1584,16980074540),(1588,571991241227771935),(1593,102266796236867),(1594,1040435979809603734),(1595,139102449279060),(1596,102816485146648),(1597,99516003336216),(1598,57181517660167),(1599,125357748199527),(1600,7859128216003466666008),(1601,564567156213797136540489695380),(1602,75869098223371226418159803),(1603,887299847174111366),(1604,8449599696438547390597),(1605,9335178533710396661980),(1606,51133398310982),(1607,73753330447076437951922357),(1608,604181238061297200778131513478),(1609,604181238061297200779406622854),(1611,74357940935341590908985522),(1613,237708971168674583382570696710),(1614,314474552452529779289507774509),(1615,1010196855010560369844457848877),(1616,8892375604549394137252),(1617,391847256401567769),(1618,1531948),(1619,604184563013161039129321316486),(1620,563000535117389846),(1623,12080070700),(1624,89070643503128),(1625,16980508859),(1627,3800484189480675581997),(1628,12282167320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20415c82bb11d5 0xd2608182f505de 0xf0611982b113b5 0x1f643d1828f0f96) (w 0x230206bc0d70f92 0x1dcc43988a307aa 0xbd417782170576 0x101e40e83d586d2)) (q (w 0x20e41b4828f03f9 0x53c25f866106ea 0x1984203881d02a6 0x35c3ef81fd897e) (w 0x103a06bc33902ea 0x1042203c2ff0602 0xf261e483a90756 0xbbc01982bb080e))) (q (q (w 0x37417a8217042a 0x10de25f86610fee 0x101c1b487410791 0x54c3fb844781ba) (w 0x12fc3308437029e 0x111c46044378fca 0xf561ea814f02a6 0x5d406b84370f8d)) (q (w 0x6cc07840d78672 0x103c1ed86a281e3 0x265446c8335034a 0xd0c130833d0346) (w 0x1aa435c8751158a 0x85400d82af0576 0x3fc17788db042e 0x21dc45382f50206)))) (q (q (q (w 0x5d646180dd0eee 0x1b7421786ef0355 0x8d42498a8709be 0x276c13188e3042a) (w 0x120437682ed163a 0x229c0ba814d0f86 0x3c446180dd0eee 0x1f8419c82e701f2)) (q (w 0x35c40080d7103e 0x209441582dc81af 0x2ef465040f19066 0x60408f828682eb) (w 0x66c0ba41818026 0x14dc147818109fa 0x19c42dd83e10c0e 0x19f42db867f096e))) (q (q (w 0x190c309823d0c32 0x21c444f82dc82eb 0x5d429041819192 0xabc33e85ab04b6) (w 0xf8411e860709ce 0x6ce30986190c86 0x1a84314809d0bcd 0x6941d486b918aa)) (q (w 0x242c62b851f04ae 0x40c07f801b02ea 0x19c41c481810366 0x16ec2db84b709ce) (w 0x19f433f86070b56 0xaec0788643047a 0xbbc10b82af0562 0xf8430c82f50066))))) (q (q (q (q (w 0x20ca0bac3690c26 0x28fc0d9c375051e 0x21ba0bac17502ae 0x1ba43e58bfb0c86) (w 0x240c53682af0562 0x1f6c3e987cf0e7a 0xce430c8175046b 0x1d4465417581ae)) (q (w 0xcc17a88731146 0x1d41478a3e80eb 0x96e48188ca84af 0x1d412b81571065) (w 0x5d43ef825b0562 0x14f41df407581ae 0x1ba435b8c570e16 0x1fe45318695098e))) (q (q (w 0xcc17a8181042e 0x1fe20bac2bb06d2 0x124c0ba818182ae 0x19f433f85ab0b76) (w 0x240c3fc4175855e 0x190c3a480f084af 0x8d412b82b102ea 0x3ec3fc41758c32)) (q (w 0x1d40ba823504ae 0x13a03ac0d70c32 0x3741e4404f82a6 0x3ee43487691176) (w 0xc040bac8e710c9 0x298c01982dd05fe 0xaec541423582ae 0x13c11a80fa84af)))) (q (q (q (w 0xd22027c25706d2 0x1f643ed80dd02ae 0x3ee027873d0fa6 0x1d606b866100ea) (w 0x31144028ad906f9 0x85c40787451012 0x1f9411aca6d042a 0x35c03a87c9102e)) (q (w 0x95e37687c280eb 0x55c400825b85de 0x35c03a881f119a 0x1ffc3098c8e80eb) (w 0x35e346842507c2 0x9861d68b8f0b65 0xdd642c887f05b9 0x102433082af03f5))) (q (q (w 0xac401980f10c86 0xdf614787ac83f7 0x7ec1be8a6305b9 0x3c6158803301e2) (w 0x186420983b3067d 0x3c606b80f083f7 0x55c51f828f0371 0x3142078c0d701e2)) (q (w 0x35c07889030366 0x298c3f582dc81e3 0x3c40c087f90066 0x35e19c807501ae) (w 0x1f7a078c3910a09 0x109c0fd41818d1a 0x190c24989390846 0x1ba406987cb17f6)))))) (q (q (q (q (q (w 0x240c1a482af0562 0x1a743ed815705ea 0x1cf43e787d30302 0x186403a82e701ae) (w 0xf5206bc33907c2 0x13c25f868d03fa 0x13e06b80750cc2 0x13c330818101f5)) (q (w 0x205a027c07501ae 0x1f943e4844d046a 0x96a027c075009e 0x23f206bc8cd02ae) (w 0x35c61540fb81a6 0x4b448240d79626 0xcd429e85228303 0x7d40f088ea8367))) (q (q (w 0x193c13e80c905da 0x190422d41b98c56 0x7d631f8af683c3 0x1f720fec57b0ca9) (w 0xc2211acb491656 0x1d212dc1a10326 0x101a06bc04f01ae 0x18ac49282cd01ba)) (q (w 0x1954328838f0c4e 0x132425486bd0de2 0x298c01986bd0e3a 0xb360ab84c5026e) (w 0x2d404e809b0bcd 0x26e07f81030036 0x19f42ff82f904c9 0x153c5fc409d8c36)))) (q (q (q (w 0x7b60f6828685f3 0x199c33681f915f9 0x102c0708a388693 0x2fc0cc437d881a) (w 0xde41c285a68333 0xe3e30b88ac8713 0x6643f443b38a92 0x7560ea820e8333)) (q (w 0x83e3ce8c8b0f31 0xefe32a84690e05 0x1e7a1e4c3d70f29 0x126c20843d59872) (w 0x35609f80d487af 0x27d433482c505d9 0x101e15b82c58c4a 0x2fda1e5c3cb0bad))) (q (q (w 0x2eec20844378c4e 0x111e06e8b1d15f2 0x40a209c4130679 0x179a226c04502aa) (w 0x8342b744638c56 0x2a8a252c67d08df 0xb1c57144a78c62 0x13f62fb867089df)) (q (w 0x54182830907f9 0xe1e1c38017001a 0xd7c4d5819105f5 0x2e021afcc070aa2) (w 0x2b422a5c3270642 0x27a2052c107014a 0x3a420f456b8bd2 0x11640a240e987d2))))) (q (q (q (q (w 0x1544e38702828b 0x13c44e045899656 0x171622185e68b1b 0x111a0fac61703e9) (w 0x193a223c53d066a 0x3231ac651193e 0x3172338c5830b22 0x3240fb8085168a)) (q (w 0x282c177825d04fa 0x9f631582b10466 0x1efa344c89f0ee2 0x28ec46c469d851e) (w 0x56e002815a8d5f 0x1b2e202878d0661 0x1efa366c57b1611 0x15c437f46cf8536))) (q (q (w 0x1bb631889268dd3 0x1bbe31484610c99 0x206c41b86890d5d 0x1a26367885104d2) (w 0x1952357c6871299 0x1a7434446cf88ce 0x10a420046898ffa 0x1fc1a7469d87c2)) (q (w 0xb44345867e8de3 0x1cea345c61b0c6e 0x9a43a3470b82b6 0xa6c397470d8e86) (w 0x44003800f0e1f 0x55c38ec74f0e33 0x2ee05d872e8e53 0x8e4c680230a09)))) (q (q (q (w 0x1c00787290ebd 0x1ca63a180111962 0x1cba247c619091d 0xac4395c9ff051e) (w 0x44003800f05de 0x1c34037806d00ce 0x3c003873f0e52 0x9cc3a187190022)) (q (w 0x9cc39b47198e86 0x1d3a396c0050e53 0x1c007872d0e1e 0xa244ff470f8022) (w 0x1de414889fe8e5b 0x1c3455c86250c62 0x10401e841b0926 0xf844b686190efa))) (q (q (w 0x1b43878933084a 0x1cde38c806700de 0x1cdc3a786ed0e59 0x106c30c84930efa) (w 0xf41f0842512da 0x24cc38c870d0082 0x19c037806d0e1e 0x3c1e0872a807b)) (q (w 0x1bc0368011000e 0x1c7401e876700ce 0x1e3a187290e1a 0x173a007c22b143d) (w 0x150434440118b06 0x10628d833e807b 0xd02033c51b0ad9 0x13c4344406d8a36))))))) (q (q (q (q (q (q (w 0xcfe27b868880df 0x1a221a0c5270d11 0x14ac34444f18b76 0x149e298868889ef) (w 0x1a22295c52d0d11 0x14d4344452d8a5e 0xfe28d803e8a5f 0x1a22298c5470d11)) (q (w 0x187c34445358a86 0x150e2a286888a83 0x1a222a2c5490d11 0x185c34445478c3a) (w 0x6d60da86888a93 0x1a2227cc4f90d11 0x16d434445258a4a 0x16d62e086888adb))) (q (q (w 0x1a222ddc5bd0d11 0x6c4344433b8676 0x14a629486888363 0x1a222dec9490d11) (w 0x267c34445c1935a 0x187650d86888c2f 0x1a2230fc9b30d11 0x2804344470d94a2)) (q (w 0x1c6659786888e1f 0x1a222d0c5a10d11 0x2734344471d9296 0x1cae59b86888e53) (w 0x1a22396ca930d11 0x28d43444737922e 0x1d1e44086888e87 0x1a223a5c51b15dd)))) (q (q (q (w 0x170c344474f920e 0x1d4643a86888b87 0x1a220e6c1cd0d11 0x744344475992ea) (w 0x9e013868883a3 0x1a223afc8e90d11 0x2b94344476793de 0x1dbe4ac86888ed3)) (q (w 0x1a223adc75b0d11 0x2474344477191de 0x1df64aa86888ef3 0x1a22098c1310d11) (w 0x2ddc344478d97c6 0x146e28d85648f7f 0x1a222b2cb710d11 0x2d8c34447cf98ea))) (q (q (w 0x1f564d286888fa7 0x1a223eccca70d11 0x2ff434447dd94aa 0x6fe0df86888fbf) (w 0x1a220c5c18b0d11 0xecc344438f871e 0x7d60fa86888767 0x1a222c6c58d0d11)) (q (w 0xb4c34046899682 0x2ee404e47e38b7e 0x15040da8526813b 0x2ec3b145278a8a) (w 0x10c45d283868ffb 0x11743fe4817897e 0x1d74002873b1406 0x1cca3fec733000e))))) (q (q (q (q (w 0x1439d87fd0c26 0x206e00280ba8ffb 0xe0c40d83b10ec5 0x1439d860b0e66) (w 0x1ff600387fd1037 0x13a40dc0071035 0xc244d7875d051a 0xe0c1bb83810dca)) (q (w 0x1c4c39980070616 0x184c3b18a251036 0x1ff4002873b0e66 0x1ccc00280bb000e) (w 0x2ec40d875c8177 0x1c2c30588168177 0xe041c1866101c6 0x2ec3aa82e706ee))) (q (q (w 0x2dc3b140e3800e 0xfb41c1872f076a 0x1d54324860b000e 0x109c20c40b78176) (w 0xe0e0d8852c851b 0x1da039c00700e5 0x1c4984077800e 0x172600385c88e17)) (q (w 0x89a389c0070fe5 0x1c4084227800e 0x1fce00388468e5f 0x217216fc00705bd) (w 0x1c3f647fd800e 0xdde00383768fdb 0xe02184c0070611 0x1c1854381800e)))) (q (q (q (w 0xc1600383048617 0x8b208dc0070235 0x1c352422d800e 0x1d1e00387468d4b) (w 0x502408c007158d 0x1c5e54141800e 0x1d8e0038762902f 0x1f6240dc0071925)) (q (w 0x1c64847d9800e 0xaa600382a8904f 0xd7a07ec00701f9 0x1c643435f800e) (w 0x13be00384ee9057 0x96a2a5c0070a95 0x92c00c4007800e 0x151c30340198492))) (q (q (w 0x7742d1425b87c2 0x20ce02289e08b47 0x25ea41bc0c70d39 0xb7c170484781ba) (w 0x2efc0a587f3040e 0x214633e867b0ba2 0x18dc2a484f10a8a 0x186c5af485b94ce)) (q (w 0x1504122860690bb 0x10cc1af486389f2 0xcfc2b6856e86bf 0xc942d0433f8c72) (w 0x182c5d28b9c90cf 0x21be2138afe90d3 0x2332438c4f50531 0x109c2de487597a6)))))) (q (q (q (q (q (w 0x21ee2a2852c8b7b 0xccc2d581a30a3a 0xaf458e8ac904c6 0x13c433d488181ba) (w 0x222e2c78728910f 0x19f2448c06f0c0d 0x101244ac54909e2 0x183c1928ac307f2)) (q (w 0x225e59f807687f3 0x2e8a44fc4f50615 0x80c2d948a99512 0xf940c8882a915b) (w 0x13cc3228b8d0a1e 0x13ce307854f0b06 0x22ee3fc829b0f75 0x262c4e38055013d))) (q (q (w 0x189411982c712f6 0x23264a387da917f 0x118a3a3c7130e8d 0x9cc3fc44638466) (w 0x14be2d5852e919b 0x13c2468c54d07f1 0x234e20c86810082 0xece27c81b10765)) (q (w 0x21d246bc2bd0589 0x9a402748c99192 0x21d446fc64911b3 0x23343cc88bb109a) (w 0x262c43a48e78ff2 0x1ac0338bbe91d3 0x1d2c19283290416 0x1a6c47485710a26)))) (q (q (q (w 0x153c5c688e7119e 0x232c43a86490336 0x213400288b10c26 0x1fe446687991176) (w 0x233e46c88ce9197 0x1f6c46588c7128e 0x22ec42688cd0f32 0x1f6e3fc88750c92)) (q (w 0x232e0cd8b9b0b19 0x184c43a88c9118e 0x22ec42680051162 0x1f6c3fc88cd0f32) (w 0x1fe443a8649119e 0x23343cc88bb109a 0x1e663dd87f90546 0x346009800b01a1))) (q (q (w 0x1eee19284330e15 0x11842348bd518a9 0xa4c3c347db9406 0x1f7616387dc8527) (w 0xee61dc84690991 0xb321dfcb49077d 0x11a458747f98c52 0x147a426ca63168e)) (q (w 0x102a43ac3a9075a 0x21d2458c3ab0752 0x231e20588bb8bc2 0x232630781970b19) (w 0x17f431c863b10d1 0x540068306919b 0x117454848cf802e 0x18242cd870c91b3))))) (q (q (q (q (w 0x239e2b689a68e1b 0x1e62474c3a115cd 0x5a43cc442f885e 0x1a46348879882d3) (w 0x1e62349c6930f31 0x10c43cc447f88fe 0x1a5e34b87988863 0x1e62265c4cb0f31)) (q (w 0x59c3cc4487890e 0x5960b2879882cf 0x1e62240c4810f31 0x120c3cc468d8d1a) (w 0x121624287988907 0x1e6223ec47d0f31 0x133c3cc43c5878a 0x12c62588798899f))) (q (q (w 0x1e62256c4ad0f31 0x12d43cc44af895e 0x134e2698798896b 0x1e62259c4b30f31) (w 0xf1c3cc44cd899a 0xf361e68798878f 0x1e6226cc4d90f31 0x13443cc44d589aa)) (q (w 0x10d621a879889a3 0x1e62215c42b0f31 0x10943cc442d885a 0x5b60b68798884b) (w 0x1e62239c4730f31 0x11dc3cc447588ea 0x12ae255879888ef 0x1e620b1c1630f31)))) (q (q (q (w 0x57c3cc416182c2 0x5be0b7879882bf 0x1e620b5c16b0f31 0x136c3cc44e589ca) (w 0x137e26f879889b7 0x1e62270c4e10f31 0x138c3cc44dd89ba 0x12ee25f84ba89c7)) (q (w 0x10ea105c4bf0415 0x12fc248443b897e 0x10f625f843c8923 0x1a6234dc4bf0d35) (w 0x11fc49f44bf897e 0x1e662a789b48d33 0x23323f1c68f0fc5 0xf0c33948cd885e))) (q (q (w 0x19ce21788688787 0x2fba0cac3790329 0x4b46344037806e 0x23be315827e90d3) (w 0x19ea479c2c718bd 0x9e43c848f58962 0x2a92480c433085e 0x18c030805d054e)) (q (w 0x1fc41b6836b06ca 0xeac45d837e920b 0x241e29e88931177 0x231a484c3c70bb1) (w 0x22ea463c3ab0752 0x17dc33d48bb8a7a 0xf1c2c785cb0f26 0x197a485c47f09b6)))))))) (q (q (q (q (q (q (q (w 0x19ce33988cd0b0a 0x24626f809109b5 0x7d248bc33b0519 0x11cc18388cf047e) (w 0xff406780bf08fa 0x1bc4bb491b8806 0x66c2e045358a6a 0x246e186891a923b)) (q (w 0x1c3c491c3671155 0x231a45dc8bb120a 0x62c40748c78a7e 0x10441b380dd1156) (w 0x22ec44d818b918e 0x224c3c8887f067a 0xea42128431085e 0x22ee45189050756))) (q (q (w 0xd2c1e8891b1155 0xea41d3840b06ce 0x1fc430989050756 0x246e1e6872e918f) (w 0x249e45d853f118d 0x24c61e2847d09b5 0x248a499c3e11599 0x24cc23988cf154e)) (q (w 0x17449381e70a8e 0xdac1b2806300c2 0x184c482893106da 0x226c45d88a30fe2) (w 0x1a04491405d90fe 0x233c114856d0ffa 0xf1c26d84e308e6 0x22ec498805d0a62)))) (q (q (q (w 0x21d202ec9051146 0x18e29c806189d2 0xd9a02ec89b00ba 0x11cc46741e7920a) (w 0xc942a684db1336 0x228c45d8931078e 0x10021b2c05d0c1e 0xf8c239836b84a6)) (q (w 0x152430c890686db 0x22ac1b688cf154e 0x174307893103ce 0xd9443f88a31176) (w 0xd960cd8b8c80bb 0x1e6202ec05d0fe1 0x22ac25680751746 0x9cc422879106ce))) (q (q (w 0x241402e826904e2 0x153c3f8819b171a 0x11541fe40758c1e 0x1d44514367889e) (w 0x374133880e80eb 0x99e1d583a90822 0x12d4030822d0c39 0x226c1e381e71156)) (q (w 0x186451805d00ea 0x18443f8063118d 0x18644980751136 0x104c3c8818b10fd) (w 0x224c0308431085e 0x226c48283ab0752 0x186451805d00ea 0x18425881e71155))))) (q (q (q (q (w 0x152c1ac406180ba 0x10bc255833b0e5a 0x6ec296418b878e 0x12bc46741bb8bae) (w 0x6ec2dd856d00ee 0x300c1ac83610642 0x6ee1e3842f00ba 0x4fc467847d09c9)) (q (w 0x1441ab807706ce 0x181a028c42f00ba 0x113c22a893d049e 0x1441b1854b08ae) (w 0x1741a085bb0a4a 0x6ec1e3842f0c26 0x1442a58362849f 0x175c116821f095e))) (q (q (w 0x10bc309805d049e 0x248a028c1bb078e 0x15b42eb822d096a 0x228c43f83c700a2) (w 0x18429b853f0a72 0x17403a889b120a 0x1bc45440518fe2 0x228a02ec3e103ea)) (q (w 0x1440f388ab0d1a 0x90411f830680a3 0x17419e870e80c3 0x21fc307853d1146) (w 0x22ac030834b064a 0xc94196887f03ce 0x1761d483a7061a 0xf441f0840b1125)))) (q (q (q (w 0x11743d980cd080a 0xeac1d483a70986 0x183c02e806180a2 0x184c030405d8fe2) (w 0xf4445840758fe2 0xd5406688930802 0x14c43b387b30e86 0x22ac43f845d09e2)) (q (w 0x18c5b0834b0986 0xeac1d683a9074e 0x226c48288a700a2 0x184c03a830d00ba) (w 0x152c2b685648377 0x17dc1f283e30612 0x240442241e7864e 0x1ecc066829b0802))) (q (q (w 0x79c548861308ba 0x14dc29f853910fe 0x17444d80510376 0x152a0ddc7f100ea) (w 0x151c19d872d08a2 0x6ee0dd88a283cf 0x109c2f681e70fb1 0x226c451806303cf)) (q (w 0x7d63f881bb00ba 0x17b40fa80610fe1 0x236448941f58376 0x2112127c0510866) (w 0x93c3c8827904ce 0x1fc403184f9060e 0x7d44498075064e 0x17b402e889b00a2)))))) (q (q (q (q (q (w 0xc341a540518376 0x21fc29f87f100c2 0x226c0dd85ed00a2 0x1461d483a700ba) (w 0x1fc202ec4b50d01 0x9cc3c8406184e2 0x1fc4028888f000a 0x1e9a028c061108a)) (q (w 0x9640d940618536 0x2f41bb40638bc6 0x153c0c887c10d06 0x278c073850f005a) (w 0xec420285fb09fe 0x18e431d8ba30bfa 0x18e453a40758c12 0x3407141bb8c76))) (q (q (w 0x38e4708015002e 0x64e0c980bf06ed 0x1d44e1815b15a5 0x22d20fac29d0bf6) (w 0x17ec03a81f515ba 0x14442a787fe83eb 0x18ec30485fb148a 0x2ce43f241f583ea)) (q (w 0x153c341424f8926 0x5400b882b0a1e 0x18ec31c85fb0c12 0x1de212cc1bb03ea) (w 0xa843e04267836a 0x8ac4eb8b3a84f3 0x9e40dd85fb0a9e 0x13920ddc2590cae)))) (q (q (q (w 0x1444874259878a 0xc1e02889b684f3 0x1c0a1a0c0510d51 0x14435b435580a2) (w 0x196028806486af 0x1af21b3c0510d71 0x1440db436d80a2 0xdde0288708836f)) (q (w 0x1a9a1d3c0510ded 0x14434f43a980a2 0xdce02883728757 0x16021d6c0510e09) (w 0x14449243b180a2 0x104e0288a4687a3 0xb2a0aec05102b9 0x14455a42cb80a2))) (q (q (w 0x27e028809e88af 0x1aca292c0511619 0x144585458180a2 0x18760288b108bc7) (w 0x1b4a32bc05116d5 0x1445d4468380a2 0x13b602884ec8d3f 0x2fc2353c05115f9)) (q (w 0x14461146a980a2 0x1ade028882c8d67 0x315235cc05111d5 0x14460546bd80a2) (w 0x1bde0288c4a8da7 0x326a381c051160d 0x14464e470580a2 0xdbe028836e8e13))))) (q (q (q (q (w 0x1f42396c05111f1 0x14416e476780a2 0x6e602881b885bb 0x16221a4c0510691) (w 0x14413e458980a2 0x18d6028863484fb 0x1f6a3bcc051117d 0x1441df479180a2)) (q (w 0x66c0ad87f480a3 0x1d64e181f500ea 0xefe03580670ba9 0x1d40fa819b0fd1) (w 0x1fc0ae40758376 0x57635f804880ff 0x6ee18e86f906a9 0x7d62a383e1122d))) (q (q (w 0x4235fc549110d 0x14c40c540118ada 0xf842a3833b051a 0xf8c23987ae8317) (w 0x183c5c68bb0851b 0x11d424180e28f5f 0xe542ab83b08f67 0x16c639385b08763)) (q (w 0x1daa133c54104cd 0x175a3e8c5830b22 0x5ac27147d9845a 0xbe419c8795086a) (w 0x1f6e1e3822d00ee 0x1fc630c84b10cfd 0x6e2407c5531211 0xac450582ef010a)))) (q (q (q (w 0x18ac329482d8466 0x21d6553876a908b 0x138a43fc3cd0ba9 0xf1c1b04887879a) (w 0x223e2bd898c86c3 0x27d417784c10e11 0x165460b48939406 0x228e03a8a7a9137)) (q (w 0x1da453c4ab09b5 0x17520b1c16302de 0x10ac26d4227844e 0x151c19d84509153) (w 0x22ae258841888a3 0x2672458c2a30f6d 0x13c417148bb856a 0x30c445b42e38b76))) (q (q (w 0x231e06f840e917f 0x2d242ee86290bc6 0x13a42bd85050c9e 0x14222f1c3350a72) (w 0x1eda467c189062e 0xc6c41748d98536 0x22fc2bd864f0c56 0xc6e45988b10fae)) (q (w 0x2f3245fc55312f9 0x120c3b548eb82ae 0x120c43a48f988ea 0x1c4c17b805c90eb) (w 0xf4558876e80bb 0x1d1a17bc4f10e1e 0x1dac32087190b86 0x184450282f70b06))))))) (q (q (q (q (q (q (w 0x232a2e1c31b00de 0xc6c3be88b70c22 0x21242e1833c8e33 0x1c3c2788339178e) (w 0x1df445887191172 0x18440cd858d0fa2 0x12b435f45c38636 0x1d1e13987948e33)) (q (w 0x2e6c45b45c38b86 0x22da3bec31b0b1e 0x204c15e8c311126 0xe5c3b5843f04d2) (w 0x153c2898b8d0e96 0x22c43eb88610336 0xc6c3be86610c22 0x1df613888490b86))) (q (q (w 0x224e12a8649009d 0x22dc14883c1105d 0x1df445c88b11126 0x1d1e3a388d91092) (w 0x186423a84b110e9 0x164060843c90eb 0x113c22982e1028e 0x214430084910b7e)) (q (w 0x2b74139851311d2 0xa4443a819b0a9e 0x163c03a8115054e 0x186412a88d90636) (w 0x1df445c8747115e 0xddc3b38b8680b3 0x1e40db86350c52 0x3f41b48ad71656)))) (q (q (q (w 0x2184416882f0c86 0x22bc30c80c18ec2 0x1f5c3be88b90e8e 0x22dc46c88491162) (w 0x118435940fd80b2 0x12e407e443d88d2 0x1df445c8747115e 0x19fc16d80c081fb)) (q (w 0x1d84416882f0c86 0x236442488b10fae 0x22e43a388af0c32 0x3f402c88b70efa) (w 0x10b402787948183 0x144207ec8b704aa 0xf9c1f487d1000e 0x263a003c6110c02))) (q (q (w 0xe6e3e8876b0736 0xe6c5e385bf0fb5 0xf1c27184db0276 0x1c20c841d0082) (w 0x3f430c84b1154e 0x22bc02c80c10636 0x22e446c88490e8e 0x153c45885c30efa)) (q (w 0xe5c2e740078636 0xacc1e840598a1e 0x3f613488128183 0x59c03b4007800e) (w 0x1e00388b4872f 0x14f4575439b8fea 0x114e11685d487d3 0x1246305847f0cbd))))) (q (q (q (q (w 0x1f1225cc57b1089 0xe9c5fa45c38536 0x15140da872a8e8f 0x154c1e383628e57) (w 0x8044c4826086c7 0x276428f8985026a 0x13a41898c53140e 0x170c42b4767866a)) (q (w 0xbbc0a981b88b87 0x1e843bd82330562 0x1dec2ce883c8ef7 0x170c02f882104e6) (w 0x10bc198405f84d2 0x4c05f881b080a 0x2502009c6130012 0x14a42e9459d8aa2))) (q (q (w 0x59421a84e48a53 0x17c40145c3878e 0xcbe1e2832e80bf 0x1f923bdc6971259) (w 0x1fc080406180c2 0x126c5fd407f81fe 0xcdc37e85b08203 0x19b42ee862d0816)) (q (w 0x131a2d8c49b12c6 0x1baa03ec07b00fa 0x16c459683510722 0x16ac199852d0a6e) (w 0x14741dd84c30346 0x97410085dd0816 0x18b447180e11302 0x30342048be10cda)))) (q (q (q (w 0x16c624d89630c5e 0xd4402380010355 0x1a9c35686df0722 0x16c41ab806506fa) (w 0x14b41dd85370986 0x68c10083330a3a 0x18b42d5825d0816 0x260407085dd0c5e)) (q (w 0x2f8447189630cda 0x2bc424d8409181a 0x236c15387fe808f 0xd4623884c48357) (w 0x150c4d583830701 0x1174374435780de 0x1f9c14587a486fb 0xaf43f482c70777))) (q (q (w 0x2af4411440b808e 0x16c41448b008b63 0x11c16382bd0b63 0xf1c2e740478816) (w 0x21a404286828817 0x248417786690b5e 0x1ce43d682bd058a 0x128404f46838c4a)) (q (w 0xb1c119897b0dda 0x262c1ca86830b62 0x3e43d680471406 0x1a0e3e186250f4a) (w 0x244a353c7a5053a 0x322356c43108fe 0x1ea435486310466 0x3e439c8291054a)))))) (q (q (q (q (q (w 0x1a0c35387ab057a 0x1aea064c0470f4a 0x1a0e064877f01ba 0x1dfc06e897b0b61) (w 0x147416246a78192 0xaf458e8ac904c6 0x1dfc06e87ad0d4e 0x1e9434187c30192)) (q (w 0x10bc1e384e48193 0x1a0e25e84e08a3b 0x138426f83c70871 0x182c30486d68d4f) (w 0x85c10a83408d77 0x1bae3f987f08dd3 0xb7c3f982110389 0x1f4633d867f0efb))) (q (q (w 0x4940b847d78bd2 0xaae0ee82aa8fb7 0x19ec048877d09bd 0x1df630c842d0fe2) (w 0x1da184c3e50611 0xfe20b0c16b02c2 0x186445543f98aa2 0x1fea41ec42507c2)) (q (w 0x1fda422c7ff0a9e 0xf3404a485184d2 0x1fd40ad880290af 0x224e2a287fe90eb) (w 0x9ee13d85df0501 0xd86029843506c1 0x1372455c3a71649 0xa943e148b1878e)))) (q (q (q (w 0x12b423a84e09173 0x236650587a89197 0xe221b0c55306c1 0x12bc2704389879e) (w 0x138c23f843891d3 0x2b2c200490189c2 0x109448f4905805e 0x120426f490781de)) (q (w 0x1e4a484c1650862 0x11e44d0490f88fe 0x18ec1f187929227 0x1824448447988f2) (w 0x24740368bfe8f27 0x1fc2448c3c7085e 0x9a43e349178d1a 0x167627a859c9247))) (q (q (w 0x1b2a492c3c709b5 0x184c00584f504a6 0x146c286840484a7 0x299c2488253102e) (w 0x184c30d860708fe 0xa943e342538476 0x148c10081a88a37 0x109457f45238a3e)) (q (w 0x1f8c0b184e08d97 0x9145aa47e38d1e 0x249e34b880e902f 0x1e4a3d1c29b0f45) (w 0x1e8c3e6479380ea 0x1f3624984dc8f47 0x24b6313862906a9 0x1a0439b84b10679))))) (q (q (q (q (w 0x1cde34684f10a8a 0xdfa49cc4f10d09 0x17c4570493b8926 0x13d41248606927f) (w 0x19342bc83769283 0x1436b4437886e 0x8404c80b2928b 0x1b2460d83f107e6)) (q (w 0xbcc09483410d8a 0x2409040b3800a 0x1f2439e882c8243 0x4a628d87e11246) (w 0x412179c7fd09c5 0x7618e8021003a 0x156a1f9c2bb04bd 0x10bc146451b8aba))) (q (q (w 0xf842128400851b 0x4a465287ca8ab7 0x139433784dc8253 0x170e34685c28cdf) (w 0x4a63e381290f45 0xa3410e854d0451 0x293c376473d878e 0x8cc163863104fe)) (q (w 0x27e04f897a8f47 0x1f723e3c3e10875 0x1f1c1ff47c98c62 0xa9c3f447c7880a) (w 0x320c58b47cb8542 0x59421886ad028a 0x30c305848d1212 0x1f9402387f6828b)))) (q (q (q (w 0x22bc02388128fc3 0x248e0c8859c9213 0x1012049c0930415 0xf1c19749498332) (w 0xe5e0af8396865f 0x17424a5c42509dd 0x186440a494f80e6 0xa9c3d649538c36)) (q (w 0x25563f5857b10ee 0xbd20ffc1ff0351 0x1414284895983ca 0x30da4adc4e90a7e) (w 0x31ec3c142038406 0x259e61d879e92bf 0xd9c4b4c20305d9 0x25ae0ac815118fa))) (q (q (w 0x25b65e282a70fed 0x207c1478a0b1075 0x22da4b6c96d1002 0x23624b6c96d18ee) (w 0x1f0c3d287a70522 0x23664ae896712da 0x27da1f8c45f07e1 0xf741f888d9066a)) (q (w 0x55c4b583a70d42 0x15d42be895512b6 0x6240c381e50af6 0x14fc63e85090a0a) (w 0x2da438143dd89d2 0x1a7c2d9847105e2 0xea41bb87250e2e 0x5642c042f1874e))))))))) (q (q (q (q (q (q (q (q (w 0x103a1f8c8e505ea 0xdc1ed851b0142 0x26340f4818707e2 0x31f417885750abe) (w 0xc5c188831305fa 0x147c10089f707ba 0x14fc4ec84e9066a 0x103c09a837e87e3)) (q (w 0x1b7c1ed80650a13 0x80463e8523006e 0x146a01bc3350a3e 0xd9c3508ac507b6) (w 0x31f401b88e50d6e 0xcd428f820113ee 0x1c5c34f835080cb 0x15d41d48377143a))) (q (q (w 0x85c0328173131a 0xc4c17e8c7d07e2 0x27dc1ee83170622 0x13a419a851f0402) (w 0x148a032c53f13b2 0x263402881870dba 0x804032857b0d66 0xcd44ec851f13ee)) (q (w 0xbf4274853f18fa 0x1d1a028c3dd0622 0x15ec4a386ef046a 0xf42032c1dd09fe) (w 0x85c2d98471093e 0xea417887250e2e 0x4dc1774235874e 0x148c1a284c705e3)))) (q (q (q (w 0x22a1a8c15115ae 0x85c0ac83bd165a 0xd44254836700fa 0x1f663e86db0e36) (w 0x2b1447680a30a35 0x130c17483450a46 0x1c8436e84a9098a 0x1a842d681b70682)) (q (w 0x22e5b48c7d05fa 0x22c0a882f10989 0x1b0c2388b69003e 0x26340c3807d0d6a) (w 0x157c2d68051062e 0xc4c1888065046a 0x13a463e83dd05fa 0x31f411a85750a7e))) (q (q (w 0xc44032831309d2 0x7e29f83dd05fa 0x1f60a8815906cd 0xaec26383450a45) (w 0x1104263408b826e 0xbc65b483bd046b 0xd4639384130b65 0xd142f3817713f1)) (q (w 0x131426384450886 0x14fc27484990116 0x27e40bb85228117 0x131c22183450bce) (w 0x199433182bd098a 0xd4436e808b04c2 0xbc41b884e918fa 0x22e1ee82ef0a7e))))) (q (q (q (q (w 0x18bc33582e911b1 0x5640ab8261092e 0x7c1b8808b02a2 0x14418984e918fa) (w 0xf7417e831100ca 0x125c57a401f8a7e 0x112c22284c280cb 0x5dc56281a88117)) (q (w 0x112422184c285e3 0x54434f889c86a3 0x18b423884c90986 0x1b0c04583a70c4e) (w 0x2cac53688d88117 0x15d42b0898d03be 0xbc42f38351074e 0xd140458521062e))) (q (q (w 0xc44028801f0a3e 0x31f41ee82fd0626 0x2362178c53f09d2 0x26340ef8b2b1142) (w 0x28c1b8c5750ac2 0x13a41a883df074e 0xd4627483708147 0xd0211ac2350991)) (q (w 0xddc11a815102b2 0x5dc35080a106a2 0x1b7437080a30bce 0x31f404582f10dbe) (w 0xc5c188831305fa 0xd1c1a2852100a2 0xf74274801f0a3e 0x61c0d440518a7e)))) (q (q (q (w 0x22e2bd89b90d66 0xbd456b821706cd 0x26340c381a900fa 0x11c438b83a90aea) (w 0x1f426482350116 0x14841a280510db6 0x14fc63e801f0a3e 0xc4418982fd09d2)) (q (w 0x13a44b4401f87ba 0x7e29f801f042a 0x1e0a028c6c71009 0x14440f408b84de) (w 0x14842d684a880a3 0x26340c381a913b2 0x6dc39083d10aea 0x14fc63e83410dba))) (q (q (w 0x14fc46740a189d2 0x1e5421287968147 0x12c434688d282a3 0xaf41f087a10c32) (w 0x1e543cb81510f3a 0x17a0a8c2af0f0a 0xadc0284177857a 0x1460bb8821128e)) (q (w 0x106445a85fd122d 0x10b430c84b1122a 0x8d413987f6846b 0x25740a882af00a2) (w 0x184c40040518082 0x7542ea41518802 0x29fc08f8569050e 0x54423e84cd0902)))))) (q (q (q (q (q (w 0x34c07780ff015a 0x90c48a891f0956 0x13fc487881f0c42 0x3fe1f0842503ba) (w 0x17cc3ba80fb123d 0x34c47e8150823f 0x188448a891f099e 0xf8407f8693103e)) (q (w 0x236a07fc425023e 0x3fe02080ff1966 0x182c48f80fb0ab5 0x201441d862108fe) (w 0x3ee020842501fe 0x3ec07fc31b0fe9 0x13fc1a18947056e 0x5dc02f82af003e))) (q (q (w 0x109448a40fb8426 0x1a3431b87f0823f 0x12c408f88b50672 0x1040ee80fb0c32) (w 0x3ee157801f0686 0x18dc41889df1185 0x214402741518c86 0x12420eac1dd1186)) (q (w 0x16dc5d581d50b2a 0x1a3433f867d095a 0xa4402788c283ab 0x254c15887f71062) (w 0x7740a881d50c36 0x1ee20a8c2af003e 0xadc4618831052e 0x22bc0a888c5128e)))) (q (q (q (w 0xbbc02880fb1182 0x14600f834305ea 0x1460288cb705e9 0x31f41f6815b0ecd) (w 0x13fc07f40fb89d2 0x21742f187e481ff 0x26e447887e7030e 0x147c2d58c7d0af6)) (q (w 0x54619a853f09d2 0xdc04e807905bd 0x147c2d581a30fca 0x15ac33e4079866a) (w 0xbbc3c182af0862 0x61c1868079088e 0x15c44c6850518b6 0x11fc3058637129a))) (q (q (w 0x276400f81511002 0x13a428f85ab0146 0x14fc07d80ff066a 0x5dc3ff868d00a2) (w 0x29ba03cc01f05de 0x1a4c32f85d5078a 0x15c4400847f0c16 0xdc0c3898d111e)) (q (w 0x1ffc17a8213042e 0x276400f87eb00f2 0x13a428f85ab0146 0x14fc07d80ff066a) (w 0x38c4e1407980a2 0x27624886390c76 0x16ac2ea83c51856 0x5de134881c82a3))))) (q (q (q (q (w 0x1a4c61541d580f2 0x223c2b881d502a2 0x147c00f82e7131a 0x3ec07f84e9066a) (w 0xbd4109807900a2 0x316c01b40ff8a7e 0x85c07f818703ca 0x28c4ec853f05ea)) (q (w 0xf4201bc4e900a2 0xdfc20883d901b6 0x14243824051866a 0xd2c4b2857d08ae) (w 0x14fc63e851f0a0a 0x61c00f833509d2 0x14fc274851f0402 0x14fc4c289d9066a))) (q (q (w 0x28e43e8937066a 0x1141a780870205 0x3fe1f0894a81b7 0x1e920a8c2070cf9) (w 0x58444341d596e6 0x17a433f82d90fe6 0x16145ed41e58bd6 0x8d616f867e840f)) (q (w 0x1e0a112c2250251 0xc5e3fa82f1800a 0x2be057846b09d9 0x9c12d824b0e65) (w 0x4c2013c3e10c86 0x2884094413180ea 0x24541a984da8637 0x2bfc30c84b114ce)))) (q (q (q (w 0x19ca1a2c60b08fe 0x260a1a3c3c7114e 0x20021a7c233058e 0x11a435943518ca2) (w 0x193c258862906a7 0x15ec1b486551006 0x1d044008129128e 0x17841bf43718fd6)) (q (w 0x1e0c1b087ef07d2 0x19f403685ab009e 0x12c434687f7112a 0x124c12a81dd0c92) (w 0xef63ff85eb0bd2 0x5ee359846902f5 0x1ada1eccb1506d2 0x1b3c2bf8577162a))) (q (q (w 0xdc6324837087bb 0xda437783530ca9 0x1fd430787fb0af6 0xd4e3f5874107ba) (w 0x117434680910dd5 0x195440184250fce 0xdc44a3861511e2 0x77432484ff0af6)) (q (w 0x2f0a1b8c3530bd6 0x10b42df841d03ca 0x1a343c187f10cf6 0x1fd443a80050962) (w 0x9541b887fb0c1e 0xd4c2f785eb0bd2 0x4bc1bf41e58fd2 0xbbc1b086bd0fde))))))) (q (q (q (q (q (q (w 0x19fc03682af05da 0x17a43f587410d7e 0x271c3fb83d30bd6 0x1ffc43a868d00aa) (w 0x1fd4002878306a6 0x38435e82ec86e3 0x124c1de8987055e 0x21d44e3805506e2)) (q (w 0xd4c3f587410fea 0x10c433740558fee 0x276c1e6814d0f06 0xdc615787f305de) (w 0x1a341b883bd0cfd 0x200c3f3845d0bbe 0x251c47886550c9e 0x15430787fb0af6))) (q (q (w 0x17ac2f481e50fee 0x1563ff87e906a6 0x7963fd853f0fdd 0x4ac11b8c270dd1) (w 0xe3c0d1826304ba 0xbb417788450ffe 0x8de03784ff0e82 0xf743fa8997004d)) (q (w 0x24e439b81fb082a 0x1fa43f587410e1e 0x1bc321854700aa 0x1fdc11b82af0ffe) (w 0x9f43f388d71006 0x3e43f587e90e82 0x1adc36587f4804f 0x141418683110626)))) (q (q (q (w 0x19542ed862908ba 0x1d042bd853f0c9e 0x2cac3fb80550fd6 0x13c3c141fb8fd2) (w 0x1fac46b8803004e 0x1fa412a81dd0c92 0x9e3f781fb0ff6 0x296c2bf84410d79)) (q (w 0x27d44908a0305de 0x7ee15e86251316 0x34c157845d1951 0x1a3420d867f0efa) (w 0x143c187ff085a 0x104258883d0fea 0x200c32187f70c32 0x9c41687e703f6))) (q (q (w 0x9e3a087e90fd6 0x1d040138b1502f5 0x9e3f483690fd6 0x19fc27187fd0bb1) (w 0x1a341e3842b0962 0x186449587ff0d66 0x15ec2bf86230c52 0x19541a888030ae2)) (q (w 0x19243f587411406 0x1a3426d417b86d2 0xf1c43a84b1046f 0x15ec3fd87ff043a) (w 0xf1c11b43538856 0x200c25887ff046f 0x117421583531316 0x9c0bd843d02f6))))) (q (q (q (q (w 0x1fac3a087f706d2 0x10bc18b40278fd2 0xaec35e417b886a 0x11b218bc2ef05ea) (w 0xd4e097812b130e 0x1e9440185c30ffd 0x1e0c1a986bd1242 0xea438b83170dee)) (q (w 0x1fac01383d9074e 0x1fa41b48b2b0e82 0x24ac49a435388ba 0x193c2b8857b0ff6) (w 0x11744e384450fea 0x139445f839686e3 0x5ec3ff83c70d1a 0x1fa43a087eb07b2))) (q (q (w 0x11ac3d287091006 0x5ec22e837106a6 0x1fa43a087eb07b2 0x1e0c036836086a7) (w 0xc5c34686f705ee 0x18a43fd87ff074e 0x200c2b8857b0afe 0xd4c501865506a2)) (q (w 0x102402a864906d2 0x1d043f5802707b2 0x1f3202ac7e91656 0x284c0d942f7829a) (w 0xd4619a85db0bba 0xc5c043c0870de1 0x193c646857f07a2 0x14f419a83510ca2)))) (q (q (q (w 0x200c321868d112a 0xac415e82bb0fce 0x1ffc5958369055e 0x9c1ec80550fde) (w 0x1563a087eb0fd2 0x4ae097812b11c5 0x1aa402788811005 0x1ffc02a82ef0256)) (q (w 0x1d043f4802707b2 0x9540ee86490fd6 0x13e24e8c00804f 0x15653f84870f69) (w 0x15602a848309ad 0x22ba0cbc1970251 0x1e6a15dc797000a 0x5417d4351800a))) (q (q (w 0x4c21a9c017001a 0x168430488a31842 0x29e053824c8263 0xdc606e8b1b17b1) (w 0x18ac4788b15013d 0x280a04fc2c70466 0x30b204fc09f08d2 0x41c26e438f8a9e)) (q (w 0xea6499855b078a 0xef630584890d5d 0x22a1eec26f0fc9 0x25821efc7f5000a) (w 0x11fc5b643f188e6 0x4a2209c60b085e 0x196c5e744158b26 0x1d442ce441b88ba)))))) (q (q (q (q (q (w 0xf841f28309067a 0x1126310811e887b 0xe243c180cd0efd 0x165428280e3061a) (w 0x12442b885850b2e 0x13fc1e482e70d26 0xe263ce853909d2 0x218c2498ab90f09)) (q (w 0x10bc1e3881b09b6 0x165407183e30712 0x1e1c31882e70b0a 0x1a4c24887830522) (w 0xf2423f86bb0f3a 0x16ac0da852c8897 0xcf43d186690f0a 0x15142258479084a))) (q (q (w 0xa443c38631056e 0x165407183e30f06 0x1e7434984910b0a 0x11fc17384ff0712) (w 0x1a4c53d43898792 0xe24107879a8897 0x3072107c3c908fe 0xf142ea84e10426)) (q (w 0x21e423f879d0d26 0x19a42d5866b0926 0x1e1c1e482b70c46 0x1e721c4c20f0c7a) (w 0x83c43c83890b2a 0x8cc10b81b8841f 0xe2615b81b99416 0xaf455c83690da5)))) (q (q (q (w 0x189439a8cb90f0a 0xb121e4c20f0f3e 0xafe3128b5b057e 0xa4a162c6d30cd5) (w 0x1dfc1628293856e 0x189439a878b057e 0x83c3cf83c90252 0x18d434f82f4841f)) (q (w 0xb1615f86250f22 0x1304381855716c1 0x11a417682f502b2 0xba4260866a82b3) (w 0xba414982ee85d3 0x1dfc162812902b2 0x1e2c58a86511316 0x566312820f0e6a))) (q (q (w 0x83e2c2859501c5 0x5663c1815907a9 0x96a059c0b304bd 0x67c09442938c26) (w 0xba62988742833f 0xf402cc59100b1 0x115e19a89d28793 0x106a235c8f112bd)) (q (w 0xbca20dc2f50426 0xbce25887f10856 0x21fa244c3c508a5 0x244a24cc077045a) (w 0x5643c4449d8c16 0x19a40d1852e893f 0xf841a344a9972e 0x1b921a3c47f0c16))))) (q (q (q (q (w 0x226426344c191e2 0x11d425682368987 0x180457987ba899f 0x3743dc44d78c1e) (w 0x264c24844dd8efe 0x60a276c8550c6e 0x6be27d81af03a6 0x74e36981371155)) (q (w 0x2372284c2730ffd 0xa3c46f88390712 0x1dcc0d582a3152e 0x6ae3ff85090f3a) (w 0xe2621284b109bd 0x5da284c29b0ffd 0x142442987ff0356 0xccc3e941778f82))) (q (q (w 0x186447a41ab963a 0x78c47881ca8a13 0x78e0ee82ac8397 0x4a2151c2a30251) (w 0x63409442238446 0xab62cb8128831b 0x4a228dc5870251 0x7c4094451f8b3e)) (q (w 0x75e0ee81d683e3 0x16a0ecc1dd03b1 0x7742d3405b83ba 0x155e2c581288a5f) (w 0x4a22b0c1dd0b49 0x86c09441cf839e 0x7ae0f581288437 0x4a20f7c1ef0251)))) (q (q (q (w 0x7740ed405780ae 0x15a62cc812883b7 0x4a2012c0250251 0x2d2c094456b8eb6) (w 0x6b60d681288b03 0x4a22c3c7990251 0xbe409442398472 0x7b60f6812885f3)) (q (w 0x4a206bc1dd01ad 0x1d3c094458b8ee2 0x7460e881288b27 0x4a20e6c1cd0251) (w 0x1d7c09445978f1a 0x167646481288b33 0x4a20eec1dd0671 0xe3c0944227844e))) (q (q (w 0xe741d083fc8253 0xd461a8884e8673 0x341c7c0bb0ea9 0xd44459439d802a) (w 0x204c002878486a3 0x120c4a6459f900e 0x2e322cdc6090b36 0x73c2b745a18a9e)) (q (w 0x5c1ce41cf89f6 0x22b40ff8520873b 0x1e3c002888283ff 0x1e7c00288b689f7) (w 0x2d941de839c8b4b 0x3841f943bd8cc2 0x2afc016870a81c3 0xc6e20a831b0a1e)))))))) (q (q (q (q (q (q (q (w 0xfce30e8b891259 0xf144988ae909c9 0xff4017833106f2 0x143e2a0872a87fb) (w 0x10e21a6c3c50699 0x169e27284e10956 0x14142f383ef0ca5 0xfbe29c84e90af6)) (q (w 0x22aa2e1c2710f49 0x9cc3d24135826a 0x142f3c77f0bc3 0x1ea22f9c5c30f56) (w 0x194430ac62b12ae 0x18b6111880e8c3b 0x18d63d482910f49 0x1dfa28bc6330a2d))) (q (q (w 0x3243dc463984e6 0x196e2a485470f8a 0x1ea2331c3c5044d 0x255c337c7a7105a) (w 0x16f61f085bc8d67 0x2fc06780bb1901 0x1a642ad40bf818e 0xac41e087b91206)) (q (w 0x1edc30982910f52 0x235c3e240cf8be6 0x1e9c06787c301ae 0x1eb413982690efe) (w 0x1eac2f987b7017e 0x1f0c13486b281af 0xa9406b87ab0e72 0x302412d40d781ae)))) (q (q (q (w 0x3242b287b90b56 0x1e9c3e2865b057a 0x8fc13485450766 0x184c3e080d709f2) (w 0x35e3d585f30f6e 0x149a1d9c4150e51 0x35c3d244f9867a 0x196e533849081af)) (q (w 0x18842ad8817017d 0x1f02359c60f07c2 0x17cc03a86990896 0x1ad61bf87b08897) (w 0x17cc3db87b91122 0x109464286b28d77 0x27d415b87a90d76 0x1f0422e84410886))) (q (q (w 0x35c3d68a030e12 0x1e942f987b70c1e 0x1ace3d5844b0f86 0x39c20281a10325) (w 0x2e8c3da857108ba 0x190431f864f0ca2 0x183c2fd85fd0c46 0x2d3a073c5f30f6e)) (q (w 0x64e64683ad071a 0x1aec09ac135081d 0x19542ee86290afe 0x2f7c29e81930ca2) (w 0x1eb43dc88910f62 0x68659585f30f6e 0x1041e382f30e79 0x1a340d0883d084a))))) (q (q (q (q (w 0x17cc3db87c501ce 0x110455d87a681cf 0x39c50187090d66 0x35c2f987ad0f82) (w 0x1eac22587c30f4a 0x68613487a481cf 0xb743e188710f81 0x1ce406380bf0efe)) (q (w 0x39c2f987b70f5a 0x6843d387ab0f4a 0xb7406787c285e7 0x1e9407387ad0e72) (w 0xbcc0d087a70f56 0x22e2067c7a50c72 0x255c3d48739105a 0x33c3d582690f4e))) (q (q (w 0x11041d840cf8f4a 0x262c312866913ea 0x6861c883ac81cf 0x193a179c61d0f49) (w 0x1e9a1c6c7a50c2a 0x9a408787a912de 0x204082809912ae 0x26c10181330d72)) (q (w 0x1ce40ab890314da 0x17cc06b84e90a72 0xe3432583f30d8a 0x1e945a483770da2) (w 0x11a406787bd0f56 0x19ba04dc7ad05e6 0x1eac39c895704d6 0x2c5404d877f0f4a)))) (q (q (q (w 0x1e9204dc7a51172 0x2844132410f854a 0x1ad43dc41338f72 0x17cc3db83890a3a) (w 0x20f409942038d1a 0x274c29083330346 0x1ed41e285d50b56 0xbd415782131446)) (q (w 0x186c101814d05de 0x10fc52987c50d1a 0x11741d684410886 0x1e9c32887c10476) (w 0x20b431585710af2 0x255c5a487a911e2 0x1e9404d810f0f86 0x17cc3db87ad0e72))) (q (q (w 0x35c27485390f56 0x6f204dc0cf0f7a 0x1edc305894d0b0a 0x182c357410f8be6) (w 0x1edc2b8857b0f86 0x26c06787bd0be6 0x43e343810e8267 0x4cc087864f0f85)) (q (w 0x6f6222843f08ba 0x20f421283450081 0x6f60de87c08407 0x11c2099c1330f81) (w 0x6ec37c87151656 0x624132c391063a 0x1eb400f85070a0a 0x13a429c87ab0be6)))))) (q (q (q (q (q (w 0x26c06787bd01ae 0x15741ed8aa884d7 0xfa436e86a30a46 0xd0c3dc871517be) (w 0x99436583ad08da 0x8c0c3830d0722 0x1e9430985070a0a 0x17cc3db87ad0e72)) (q (w 0x1ef406b84e90a72 0x9ac22e809b019e 0x6f622e81bd0266 0x1f0c53384470c71) (w 0x61c13487a70bc6 0x1ce409985070f4a 0x1ee404d84e90a72 0x1edc1a18041107a))) (q (q (w 0x33c3de80d70be6 0x1e9c1e0877e84cb 0xffc13487a9018e 0x1e94186842f0522) (w 0x9943dc85050f62 0x1f0c34c82030266 0x1eac2f987b703fa 0x1ef406b84e90a72)) (q (w 0x80e0de809b019e 0x1edc24e810f0f81 0x6f40fe87c30be6 0x13a429c8505061a) (w 0x26c06787bd01ae 0xe2c041815c821f 0x13740ab81030992 0x1edc08784330efe)))) (q (q (q (w 0x62428281bd0be6 0x1ec427485390a0e 0x33c3de80d7003e 0xc7c10187ab0136) (w 0x7c3d8886f0f4a 0x6f40fe87c30c16 0xc342f987b70136 0x14e43d582030a0a)) (q (w 0x33c3de80d709d2 0x1dfc0ab89fc8107 0x186420180ad018e 0x40e2f987b707c2) (w 0x13141c584950375 0x55c31c410f8992 0x1ee4213810282bb 0xed42aa815d021e))) (q (q (w 0x1e940c4830d0106 0x14e43d685070a0a 0x35c00f87b109d2 0x80c0fe87c30c16) (w 0x33c3de809b037a 0x20e2f987b70f56 0x16dc2f381570835 0x15c409987c1076a)) (q (w 0x80c0fe87c30106 0x1eac2f987b7037a 0x20e04d80cf0f7a 0x18bc24b8a5317d5) (w 0x1f0c3d686f50756 0x20c3e287a5128e 0x26c2ba857d0f56 0x24da081c0cf0f7a))))) (q (q (q (q (w 0x15f4081801d12b2 0x1ef406b801f0be6 0x1dfc0ab809b019e 0x1dfa081c7ab0bc2) (w 0x43e3d585e114da 0x1a84099cb8b0209 0x85c5ea836704f2 0x8c0c3810f042a)) (q (w 0x1dfc0ab81030a0e 0x1eb439c801f0bc2 0x1ef406b84e90a72 0x20c3e2809b019e) (w 0xadc31a401f8f56 0x26c4a387c305de 0x33c3de80830f8a 0xadc5f541038f56))) (q (q (w 0x1f1404d89470f86 0x1eac06787bd0106 0x109426f410f8f4a 0x19b41f484930f72) (w 0x14743d8810f09d2 0x1a4c2f986990f6e 0x251c3e180d70f82 0x1ef404187c50136)) (q (w 0x7c081814d019e 0x54c18880a082bb 0x1dfc06480a30942 0x137c21284310f72) (w 0x1ec43d68493025e 0x17cc34c87b70a3a 0x251c3e187c10d26 0x1eac06787bd0136)))) (q (q (q (w 0x16bc00f8103029a 0x35c04187c502ba 0x19ac3188634803f 0x251c3e1810f003e) (w 0x1ef404187c50136 0x2d5200fc5c3019e 0x251c14f4083847e 0x2860b788868137)) (q (w 0x1e7c4618ca31075 0x33e0b4801e8193 0x7a06bc3350325 0x120400f410382ca) (w 0x1da44d5843c821f 0x150c0da806f0a82 0xa8400f412f8f7e 0x59660a801e82bb))) (q (q (w 0xd7c05c83e515b5 0x209a0b4c60f064a 0x7a0dec01f0612 0x1c6402f40c38186) (w 0x6e615881b88407 0x5da066c0cd003d 0x9c40042658b0a 0x21841ec426b8fca)) (q (w 0xa8640988b70ec2 0x9644f681510b91 0x1a4c2ca84830baa 0x11d42418baa854b) (w 0x29ec38886ae85e7 0x121c00f431d8c6e 0x19ec2f4831d063f 0x1a4c31b85090d7e))))))) (q (q (q (q (q (w 0x12d42668452863b 0x12621a2c5850d26 0x17a42b7867d041a 0x16141a286af0bda) (w 0x8363498637096a 0x8345d585950911 0x12d434986370a12 0xaec425420d895a)) (q (w 0x175421a8713068b 0x12b45d58595054a 0x1a4c31b8509096a 0x10d415d435f878e) (w 0xd7c3f182371096 0x1a4c31b850905e6 0xfb41e383f7078e 0x2214106831c86bf))) (q (q (w 0x1a4c31b850906be 0x121c13982aa841b 0x2534480828303d6 0x17a43fe805d0ade) (w 0x142433d86810bea 0x1a4c2c285d50686 0x17a4252431d8c6e 0xf3435780770bda)) (q (w 0x161431b8693099a 0x1a4c25a8453096a 0x210a1afc5850b6e 0x30ec2cf8005088e) (w 0xe6c106861b0d7e 0x161432d835f0cf6 0xe262db86930c6e 0x27440568afb0215)))) (q (q (q (w 0x17a44a6845d0a7a 0xcd41db82e1028e 0x138c1e383891222 0x8345c2861b038a) (w 0x17d42b782830736 0x161432d86810cf6 0x1a4c1af86bf0b6e 0xc4c051410b8c6e)) (q (w 0x42c050872e8147 0x16dc349835f0d02 0x42e27d88428143 0x17418e85531222) (w 0x28426a89a90baa 0xd7c33d85e9129a 0x1a4c2db85850cb6 0x120c470405d8c6e))) (q (q (w 0x48c00f40a188ea 0x27b447081e10507 0x28427087d10bee 0xb8631b869300ba) (w 0x1c7c1b6843f1149 0xdfc07082eb042e 0x20643b688350466 0x83415683d30146)) (q (w 0x19dc4f685d503e6 0x5343e887fd038a 0x1743308a7b09c2 0x244416f87f3055e) (w 0xb840028c3b086a 0x38631b86930d7e 0x1924070847500a9 0x1bcc1ce40e180ba))))) (w 0x4f40b881230f96 0x196c21884e10b2a 0x1a4c070839b08fe 0x70c05d0c6e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,5704785945),(3,140751716917332),(6,128657491853445),(7,9445818463007228428481),(8,77380144844453266335596646),(9,564567156693471053442960220256),(10,128657491853459),(11,128657491853475),(12,131953946157188),(14,97926090784102505085403161),(15,156),(17,3984965150914137309189),(18,574470677118448055489123098668),(19,864790092890693677),(23,9003002018649834406021),(25,2147688455),(27,31133566426178101128306720),(29,905319193217540233),(30,132506789388390),(31,100067035111527),(32,13423403111),(33,1044931881579372553),(35,69825498636343),(36,1188989885118226436),(39,436896998114189343),(40,144296839291685566582711240661426665291782),(42,1053963823470313568),(43,86321394720812),(44,633899053481513820926045339853),(45,702640716170428461),(46,1148557009375551584),(47,2080894),(48,12953501750),(49,3800421132487614685207),(50,69826371133531),(51,1144045712696524903),(52,9297978736455878959163),(54,14362927207),(55,15369789542),(57,12953460894),(58,16980599013),(59,11678236816),(60,54405462366841195930689568),(62,14462684238689358585862),(63,237703832053142423362898919430),(65,75566940623002805772656803),(67,468414498118836241),(68,837768495126814805),(69,12282396696),(72,9445732885817342435424),(73,5192893617573557357046250717380705),(77,106111395930213),(78,77380587570804187953889376),(79,4686035998006391038007),(80,9335106465118758371392),(81,31133566489239492303003693),(82,100066363891861),(83,6863008549520194945173),(84,117658147291287),(85,959369535638675603),(87,20771236202649517957442891528949252100),(89,1967621538213512563887333840371718),(91,9335011857087903858753),(93,729663412841750553),(95,959366237305086017),(96,17614096549201299612075530763752308742),(97,14295441557),(100,76170222679938287591211063),(102,14295670933),(103,12953329760),(104,810737553594581141),(106,1144036915261628577),(107,2150192940648630472857040875757634),(108,32439284260889),(109,3837251568588969656337),(112,42374274412028119646791795399959117920),(113,9335106463470297022591),(114,84023517546409379762479112),(115,38388006909193998142259244),(116,9076770979995400216723),(120,3984965149814424313933),(121,819742003801809042),(122,963857191877664914),(123,963870386419859607),(125,31435871794170939535073345),(126,116560379936822),(127,64987622018051469314842679),(128,572010484828872721),(129,10805780576),(132,8560081975006121369749),(133,954873085051469896),(135,14832803936),(137,34636696854548),(138,1148557009375502556),(141,986391133604241540),(143,9076798001594171441248),(144,981886983952621701),(148,1112521614951227436),(149,391847256132952095),(151,1126025815219691622),(152,77380587593333732640620646),(153,17593863921672),(154,20937491106743614927114551351960977474),(160,116010624786578),(162,5192923325111336962781049106145376),(168,77380661420849021798719663),(172,83571407069208),(173,116556756066369),(174,2072769),(175,88521357631584),(176,95668317397088),(177,106114550341728),(178,2072620),(179,88521223315552),(180,1031448573777617049),(181,88520954880096),(182,106113677860960),(183,106113677795424),(186,7895575797204536188953),(187,240),(188,7971289056390106629433195319312388),(189,977391632138371137),(191,89070240825411),(192,34636696854536),(197,8892299034559366611040),(198,11074297900),(201,2150192938532899581043749792825410),(202,604187585586018543077418508493),(203,15369281580),(204,959372284820365376),(207,125906229436460),(208,32040076413534074370039874),(212,1324087980348203042),(213,70122383470058209267867673),(214,1085493418573504556),(215,1058443780712333475),(216,11208515686),(217,463924643527991334),(218,12282290278),(219,1841997538375368710),(220,4611978784842451361798),(221,262470492258837264976979705860),(222,9003002018649834012804),(223,633901773896676368766224408678),(229,737850046256866534952769200162),(230,102815276777516),(231,9224444023324233981996),(232,1085496715362746412),(233,171519927146443693482516504241999754493958),(234,117110069280917),(235,837765199679471661),(236,1053937981793255469),(237,1053944579265749037),(238,9408974501250563678233),(240,9408839397670125191322),(241,1135012671697354797),(242,125357748813929),(243,596755713408875751636920082534),(245,11879669804),(246,75564874330933330237825068),(247,11879424044),(248,8707655929794820931628),(250,999917329072070758),(253,38388006756056216910536710),(254,68726255484973),(255,60818144147576305047976122420916830242),(257,77380476912861037133086816),(259,1139543212782469300),(261,941364485729419361),(262,77078356138432265443786837),(263,9335137999113988604031),(268,68726255427661),(269,132503030849580),(270,1031445275377049801),(273,16174686252),(274,132504104607788),(275,77380144857966262831267884),(276,5192893615759615162255549444726960),(278,16174686366),(282,77380661420849020725026960),(283,77077913330996215943864416),(284,9003069581441411350572),(295,7932991763387238834230),(297,42374274434308320012544056655073828960),(299,9297974232856251588663),(300,77380144776890474221011040),(301,75566866754954021261688934),(304,38085258972452033805811718),(306,16980484331),(307,130857253134438),(309,1135012671428919341),(316,2656538328690782707716),(317,34088820228122),(318,4612145421327467470854),(321,1319067),(326,1031444725486919776),(329,75566202622626670157643878),(330,604186074354943536047022768328),(332,1139543212245663925),(335,1581100),(336,76170148874917354989428781),(337,12147990572),(338,42374274434316783526402628122215817312),(340,70126147132839679772483746),(341,864793395117391917),(342,139104396091436),(349,963886878691082305),(351,572025876582506543),(352,1004350551364132889),(354,38388006895668355785924614),(357,311980235037580650697946431494),(358,20937876475001057692959566288476381200),(366,309514328707733705427297443846),(369,72846599040244785240850534),(370,7084410011900531949695),(372,8892402624498562048102),(376,98966247743553),(377,9335106465120234766422),(379,8117540284307367256097),(380,9445818459157528182828),(381,109412279795844),(386,108312768168068),(387,311979932621640291905047756806),(388,117112149655684),(389,124805442584708),(395,2535524052635556007102787602350086),(397,4949504700516090256064512454238252),(399,16980353120),(401,8892375604549394178212),(407,8892285521561193054304),(408,1026932878649892996),(411,179227241021511),(412,9003078579843499704525),(413,118210990497894),(414,14362935495),(415,9335137998565373460582),(416,1783450743219552262),(418,963886881375977558),(419,633901773564508865302963495008),(420,2576138394884965890809283632824326),(422,77380144830940816575168608),(423,69822948237354),(424,1026937276159164516),(425,128657491853511),(426,1783483732595408962),(427,71939535862261624540905574),(429,534852968530387177594783252633),(432,1085478024403689568),(433,8892303531561588949088),(434,9003096604688644874421),(435,1765436344710070278),(436,35737819275309),(437,9003002018649834406069),(439,309515538334534093508253450246),(440,16949421726364764853336067889973862406),(441,1824016129241743426),(442,4056791435059263179423762069266438),(443,1837526928123854914),(446,130306959990909),(447,463922444504809545),(448,120407396073604),(449,1071984267951890534),(451,73753109063630655013429452),(455,729666712316706881),(459,95668317429856),(460,9445818464106941358256),(461,17181605972),(462,1053962173263577153),(463,125357748953229),(466,33249297426088228964196377),(467,1769972933713297474),(468,2721018984309948927507156583863121144278343776),(470,32040076413534074370097218),(471,69823350923296),(473,9003096601385545547820),(474,128657693253756),(476,563003284903239712),(477,12953485370),(478,5192928284428313656717687401939009),(479,5192925804921273150651017595068519),(481,9445818464106740031689),(482,132505178579040),(483,132505178546272),(484,633899053481513819276576399462),(485,77380144857964063338397841),(486,132505178087520),(487,1139531116543770772),(488,262470491963644309505084358662),(490,99516003876888),(491,572010484829044758),(494,12080848950),(495,116560514940993),(500,495452590436966473),(501,75566940623001157109194899),(503,37783433332437439501189165),(504,8634071639125399076960),(505,1783494178694242370),(506,139104127500388),(508,8449599694788474732692),(510,2854841152843053932317021707807964808854700128),(511,990910679573102740),(515,4686036000755170156603),(517,77380144857966264442232928),(521,5132014195973871723601123439837280),(522,132507057823788),(528,2576128491667288936085706539925510),(530,119311441764448),(533,119311441666144),(534,119311441272928),(535,119311307448416),(536,119311307055200),(538,119310501748832),(539,123315045836205289259089986),(541,977398780306587745),(547,77380660758732454326886425),(548,8191322759758202986592),(550,436889297707253777),(552,8154447287659701805158),(553,9445818464107209818270),(555,495452590638293065),(561,563003834994483255),(565,83571273203736),(567,75566645439072129009574063),(569,121510733455456),(570,139103053766752),(571,121510732996704),(572,77380587534778690275287240),(574,121510330736736),(575,139103053717600),(577,139103053652064),(578,121509793472608),(583,631424986016823653483358371992),(584,9445872513899808071776),(591,105563317854232),(595,69826370822199),(596,4990032371242582009589378388025399),(597,122610245099616),(598,140202699612256),(599,122610244640864),(600,140202699579488),(601,122609976205408),(602,140202699120736),(604,563005484933013549),(605,1144036915529629793),(606,1144036915530088606),(607,1157564759124344929),(608,8634058123377506230380),(609,105785658232683075817701406),(613,122610379333728),(614,122610379268192),(615,77078356138421828137328736),(616,122610110832736),(617,141302211158112),(618,121510599204960),(619,1031449123533430937),(620,119311038685280),(621,9445732885817342951520),(623,9445732885817342558304),(624,9445732885816805687392),(625,9445732883617782431840),(626,9445723876418527690848),(629,7379508334047905112149),(630,633902377178854921777672093760),(631,65289927305007551975219255),(632,140203907735654),(633,74357830295415043057475762),(635,9076870068534930620518),(636,8892348574704957055078),(637,954873082366459969),(638,75566866790984467414089906),(644,9445881521099197046880),(645,486444290798067748),(647,132506923229286),(649,1062977070777794724),(651,481940690969255986),(652,67626139820100),(653,132507057872940),(654,77380144776888824685133920),(655,130307497500716),(658,2150175605558333572413412574887942),(659,1085491768299282534),(660,596758434119136663959630045286),(661,9076870068534930358374),(662,1071984267951915110),(663,9298226494919463764013),(664,132506789159014),(665,990909029164671124),(666,1062975420436652134),(669,486445391383535689),(673,15638241382),(674,16175145062),(675,16577650790),(676,17114783846),(677,1053962173867958469),(683,130307900350508),(684,3984965149814021595204),(685,9003002018100078084192),(688,9298240007368015970349),(690,1108016365787439206),(692,1085497816954929196),(693,1099010815598313516),(694,132507192090726),(704,8560320691627646812204),(707,132506520682540),(708,1783494177620246573),(709,9445818464107208949804),(710,1099008066819752038),(713,1085493416425209900),(715,8560081973354974461996),(716,1099004216313954348),(717,9445881522747860426848),(718,1062975420435841068),(719,954868686333870134),(720,1099010816002007204),(721,1135039063399366701),(722,1135023664531472449),(723,5192841618348624176098336503431264),(724,69827377766485),(728,12147228730),(729,1648386740300103726),(730,140203773485158),(733,132507191599206),(734,968391031363125350),(736,1031441426146426982),(738,549493036850831410),(739,1144046262788374702),(740,122607426191521),(754,3800421132487614578713),(779,1099008066819743846),(783,134706349072486),(790,9445818463005348462636),(802,74357608907455764484284594),(811,2576175535202539399792578196013062),(812,8191327264458348740791),(813,9408979025752388968544),(817,633898146676459623464479490092),(824,1085497817693896837),(825,42540427918934616874985734405147402336),(832,1153061708313116862),(833,5192925798573748424815567262957664),(836,1148550411298848870),(837,1148557008100139191),(838,141304358903904),(840,141304358510688),(841,141304224686176),(842,53332622811168),(843,141303418986592),(845,1157564759123951713),(846,9003002018100078125204),(847,15089873537195483340806),(849,14647012050793696116740),(850,108314177724548),(851,5192893612737263701714228334493792),(852,29016618026728600356716550),(853,14832083052),(854,9335151496714368737376),(855,9408979022454189818076),(856,3252489),(859,2150175605558333572413412574863366),(860,1807988108997664309254),(862,2535524052635556007099489067450374),(863,9445881521099398430822),(864,15906611325),(866,3252501),(868,3252503),(870,563007134804508717),(871,68726725288021),(874,2072763),(875,1026937271796375576),(876,8449599696438547783828),(878,3252519),(881,3219755),(882,1053962173263855674),(884,14610114067294798987270),(886,69825297080375),(889,1139532766214004890),(892,3252549),(894,3252551),(895,69827377856604),(896,68725986992187),(897,2576128490155725788161253572739078),(899,1053962173263970376),(902,1139536613565079654),(905,132504104607902),(910,1148557009375182950),(911,1053967671761666148),(913,486445941139071012),(916,9003096605238198829158),(918,262470491963644302907209203716),(919,140200686117008),(920,963859390498111574),(921,98966919331972),(925,954852191243370580),(927,864780198695960640),(933,633902075796053851399440171111),(937,99517815881782),(938,729666712316706840),(940,8191322758109136601190),(942,1134996176338190460),(945,73752592523240602864861316),(947,311992325771710000214114377734),(949,1053962173800874068),(951,9003074085041038983270),(956,38388006841625159854907437),(957,8892402629997260972128),(960,83566776385560),(969,9335160512713541959782),(977,75565981279710531260211255),(983,72846340952480183121256612),(985,9335106465118758625376),(991,125907370434662),(995,604181237950558181843465830497),(996,74357498213433237096063031),(997,16979828800),(999,855784546460942438),(1000,633902378359595177780024975504),(1002,9076883580983482826854),(1003,633902378359590674180397605008),(1004,9445818464106941382814),(1005,7084274890716094832784),(1006,609136625364445089288950341687),(1007,5132058764535369091421189289574502),(1008,963870387896049761),(1009,77077913330996215406927968),(1014,8191327264458147430550),(1017,140200551866512),(1020,20937876539375450966860835164537430032),(1022,12819243169),(1029,8191345281055680061594),(1031,9445818463005349118048),(1032,66498890031626628634001540),(1035,75566940623002805772673187),(1045,108312969625746),(1046,562985691509088262),(1049,3837359656632313913361),(1051,9003002018100078354585),(1056,1022438076189417620),(1058,15637839972),(1059,572004985391734809),(1062,8032143720095996018362022384369670),(1067,72844274606351017906864224),(1069,77078356138431172374741088),(1071,1135039056016220225),(1075,9335137994715606622310),(1076,69822679621663),(1077,1130524467246309524),(1082,139652205281345),(1085,1085498365368909926),(1091,77380144785897670455730272),(1093,9335151512112631939174),(1095,563006585048506404),(1097,15637839974),(1099,77078245480487477100920976),(1101,9335137999113988767828),(1103,125909316288644),(1105,1153060609002873052),(1108,77379443800615123703898208),(1110,1648386740300103743),(1112,72845971977060813584466016),(1117,53330676506655),(1123,391858252256043027),(1125,77380661434344975260450912),(1126,1139548708729856096),(1128,72846230231476196250779796),(1131,4686036000755170156599),(1136,1053962173263904832),(1139,77380587593334282597826662),(1140,77379370009131377726054496),(1141,572010483352526873),(1143,562984042241605658),(1144,8389492795),(1145,10847257528572945293358),(1147,15905824890),(1148,9335106465120100548692),(1149,864796144299327633),(1151,75566940623001157109244051),(1153,53330676531225),(1154,4949452702198146668784348896100503),(1155,74356870965626973914816608),(1156,7896161326732772384852),(1157,42540468506039465743406384600403583072),(1158,109963310071866),(1160,13423026248),(1161,9335151500017132019908),(1163,9408965510004295057504),(1164,122604070322286),(1165,9408924960013986291808),(1166,1031441426146566246),(1167,9076770979996407218326),(1169,125908377215139),(1170,77380144785899873237540960),(1171,8892393603553935360096),(1172,9445818464106941382849),(1174,1783494180170465346),(1175,7859114700806403817619),(1179,56631627382820),(1181,1004359347591594057),(1182,9003002020299303198868),(1183,990910679572963476),(1184,75566940623002805772705955),(1185,8389361723),(1186,1026937271796539457),(1187,69827377799213),(1188,604181237950603217842424029248),(1190,9445881522748867313884),(1191,77380144857966264442167454),(1192,572025879535296567),(1195,12550840364),(1200,128657491853492),(1201,572024229395619902),(1203,10201563160),(1209,1062977070777671843),(1213,69822948237334),(1215,1157564206682996820),(1218,468414498119122961),(1221,8523849836),(1222,59380540940324),(1225,1139541012483932224),(1227,8449581680390569140357),(1228,1062978720045375689),(1229,9003096604688644874436),(1237,1044961022799683717),(1240,73752924596188818204934349),(1245,3691397127),(1246,4612172464368527310884),(1247,752158319288533062),(1249,16980598910),(1251,8389353557),(1252,50583374045252),(1255,141304223744064),(1256,50583374045204),(1258,69825498669118),(1260,463926292795432998),(1261,391847256133091353),(1262,999917878961954963),(1263,68726255214637),(1266,9003002018100078518420),(1267,9335025395928627650713),(1269,77380144853462115059105968),(1270,9445872512250876231885),(1274,69827377741886),(1281,8523849820),(1283,47834460635158),(1284,68725651447876),(1285,35738087776304),(1287,3800421139085892444185),(1290,14832099453),(1299,77380661380311125580972207),(1302,563017030879158357),(1305,423386199433338905),(1310,1053962173263822902),(1312,963857191877664917),(1313,572010484829003835),(1316,1677885447),(1327,35738087579673),(1332,16980025408),(1334,53330676416537),(1341,9445872513900143747292),(1342,122604070322238),(1343,1135035763589218428),(1351,6174711875),(1360,68725584339012),(1366,131400163344478),(1369,1062977070777917636),(1371,572024230268117079),(1372,572024229194113079),(1383,604183656060523895077528502472),(1386,9298023774103567769664),(1387,53330676473887),(1388,1135009372893569078),(1404,4058752127208035762198),(1409,51682885673030),(1410,4612172464368527310916),(1412,563009334029361220),(1418,8389402715),(1422,391851654649405465),(1424,9076798001593970114583),(1428,9445818464105330712752),(1429,8389484589),(1437,9335115478367811158212),(1441,468430992672432175),(1444,8389484645),(1446,1085497817693896828),(1453,572024229798092847),(1456,69827377872990),(1459,3837359656632179630088),(1463,36876296268389996135145517),(1466,100617395003524),(1468,1112518865903722660),(1469,3800484182881995169835),(1476,68726255525965),(1478,9003096604688644874404),(1480,486444290798067732),(1482,8449599694786998206597),(1483,69822948237350),(1484,572025878663061566),(1485,15905841277),(1487,8892393620597372223599),(1488,9076798001594171441305),(1489,1053968221517553861),(1491,563005484933226569),(1493,1053962173935091798),(1497,73752592523266994701131924),(1503,9445818464107210014865),(1508,4888650045273935947001352677826630),(1514,69825498456095),(1518,6308945927),(1520,117656267792451),(1522,69825297129531),(1523,3837386685926861209608),(1524,139102448681018),(1529,47833453600787),(1535,72846230213461798211363014),(1537,1085486270942593169),(1538,837769594772398143),(1542,4161200135),(1543,16980115520),(1544,571991241227903023),(1545,8412670130559935741997),(1548,8191327264457341788313),(1549,10256772556582583205911),(1551,139101106339898),(1557,138550612820022),(1562,436899744678412305),(1564,139100368863256),(1565,16979787800),(1568,16980017210),(1569,9334863219055458263065),(1572,9335137999664482746544),(1577,463922444504834121),(1581,59380608049219),(1584,16980074540),(1593,102266796236867),(1596,102816485146648),(1597,99516003336216),(1598,57181517660167),(1599,125357748199527),(1602,75869098223371226418159803),(1604,8449599696438547390597),(1611,74357940935341590908985522),(1617,391847256401567769),(1618,1531948),(1623,12080070700),(1628,12282167320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc1f182530555 0x4f631b88fb0736 0x4f41cd82850de5 0xab41ce88cb072e) (w 0x1a4c35f805d0b2a 0x4f6070806b0c6e 0x1a4c09e83bd0735 0x23e4270413d80ba)) (q (w 0x1a4c09e843102d6 0x15209ec0e100ba 0x5ac0e2c4e11196 0x192409e80051876) (w 0x4f6070869300ba 0x13840f9c397003d 0x384035813d0142 0x472070c69300ba))) (q (q (w 0x7ca009c2910026 0x38434986810b7e 0x1a4c02e8649038a 0x9dc153801281c3) (w 0x172c34080138286 0x1a9c32d86f307c6 0x18dc26a8a7b09b2 0xf1402e839d0d26)) (q (w 0x1741ce848f01c2 0xf1c02084d5078a 0x18dc34986bf01c2 0xfa4247884a823b) (w 0x213c470884309d2 0x1041e2805d023a 0x135453d86bf078e 0x476349863701c2)))) (q (q (q (w 0x4c22d839d09d9 0x19ec34086a70bee 0x192408e85ab0a12 0x29ec1e284d900ba) (w 0x1a4c31b80e109aa 0x47630d82348027 0x1a042f485cb1299 0x1c7a09ec6370cfe)) (q (w 0xc3c39640a38146 0x37c0d281c7062a 0x97c12e827b0696 0x28c21f81e1021a) (w 0x213c119853d066a 0x20643b6886d106a 0x8342b882ad0a76 0x17a42fb8677129a))) (q (q (w 0x18dc53d86bf00ba 0x1c7a06fc2af0d26 0x50c22d8bab08ae 0x16fc35780770bde) (w 0x37c33d85ab0b96 0x244409e87f30736 0x4740098431085a 0xf341e384d514f6)) (q (w 0x1afc07083b7078a 0x4e02e86370d26 0x1abc306849309d5 0xe6c00984350996) (w 0x1fdc34986370cb6 0x132c357860d0962 0xe6a070c85b0026 0x38461d87e9000a))))) (q (q (q (q (w 0x132c32d86af0c1a 0x38634986370026 0x1c1c44d80a30d11 0xc2c17d84350862) (w 0x3400a8bab073a 0x16541568993002e 0x12b42658a7b01c2 0x18dc34980130962)) (q (w 0xbec344401380ba 0x5c00680150616 0x18dc34986bf095a 0x1f42051c59500ba) (w 0x37e08e87f301be 0x4f44598889076e 0x8dc26d84df0122 0x1c7c25684751216))) (q (q (w 0x4c02e86370d26 0xd82070c5950b1e 0x3400a839d05f6 0x174267811d802e) (w 0x14ec4888c3a8287 0x1a4c23c839b000a 0x2dc29d873a838b 0x5c00680150e0e)) (q (w 0x4c02e8143038a 0x3842ca858f0ae2 0x37c09e40a38146 0x2444248843076e) (w 0x242c11b84db09be 0x28c05088e1095a 0x17431b86930b2a 0x1f5c35740a18026)))) (q (q (q (w 0x11d4051c4df0122 0x4c31b8693095a 0x1a4c05140df8142 0x28e05080130c6e) (w 0x28c02ac64900a9 0x114a070c05d01be 0x28425a86930cea 0x17520a1c0e1099a)) (q (w 0x24ea0a8c5bf02a2 0x1dac2588bab07a6 0x5441ad87070cb6 0x1a4c31b80a10286) (w 0xbec07084b5099a 0x5400b800d060a 0x37c00988e1073a 0x50e050885b00ba))) (q (q (w 0xd6a0e2c0a110b5 0x7120e3c3c702a2 0x17a40e3870718a6 0x12d45d581430d5e) (w 0xbec07084930962 0x541ce876b060a 0x1a4c4708017001a 0x28432d801300ba)) (q (w 0xaea06fc0df0c6e 0x1d9c42540e187d2 0x1984070874d1092 0x14dc1a8810b09d2) (w 0x1dc2ec806d1806 0x12c42d584f102c2 0xa940a8813f0b92 0xf144f682590146)))))) (q (q (q (q (q (w 0x196c06f84830b36 0x18dc34980130142 0x2861108a268027 0x1f8c27284b10871) (w 0x17a425a88968147 0x18dc34986af027a 0x37e00983cd0e5e 0x1a2c38384471479)) (q (w 0x37c266847505e6 0xf1c397871d122e 0x17434983c5079a 0x15206fc6370026) (w 0x2840b188cb00ba 0x30ec06f86930026 0x12d4389892680ab 0x58c02a87e30146))) (q (q (w 0x1a4c61d80df0142 0x9d400986370cb6 0x17632e80558026 0x1a4c3f1891b0279) (w 0x81a02ec05d0026 0x15414e805d095a 0x17fc32f40138026 0x14c447340558be2)) (q (w 0x16e4237405d878e 0x176349805c8143 0xe6c051c945181d 0x1a4c1bd8585013a) (w 0x5c206fc01300be 0x136c09f822d077e 0x17c3d9869304b2 0x3861e285950026)))) (q (q (q (w 0x4c02f83ed0145 0x5c434140a382ba 0x4c34983fd0862 0x38209ec60b02ba) (w 0x1c409e8837084a 0x7042ea806700d6 0xf143a587b3054e 0xe6c24885fd0c16)) (q (w 0x38c2ca86930146 0x574009805f01be 0x494083890481c3 0x10942ad891f04b2) (w 0x1ac038813c820f 0xaac11185d500ce 0x384083863d078a 0xe6c30584910bfa))) (q (q (w 0x1ecc4f685950146 0x4c02f80df01c6 0x1c6349804102ba 0x16ac33482b70fcd) (w 0x16541e2821f0baa 0x41e009805f0d26 0x41c03381c10ba9 0x18f407080710f96)) (q (w 0x28c1cd84910c46 0x38c2ca83c50e96 0x17c0ae869301be 0x233424840718026) (w 0x17c4a287e88147 0x16542a9874a81bf 0x17c0ae869301c6 0x38603883c70026))))) (q (q (q (q (w 0x4c34980df0735 0xdec2c2809d020f 0x3860ae869301c2 0x1a4c003894514d1) (w 0x4f6070801300be 0x19cc26d834701a9 0x4f423f851d085e 0x1c41e380e10c1a)) (q (w 0x228a038c0130d26 0x1c63498071063e 0x11fc3d9805d0529 0x163c037803d0906) (w 0x17c34988a30c12 0x356038815d0026 0x15941c185470679 0x7ac06f829103ae))) (q (q (w 0x15b419f85d1040a 0x1a4c038805d0736 0x15140ae80d50026 0x4c06f405d80e2) (w 0x1a4c1cd815d01aa 0x15143ee880681bf 0x4c02f807104d2 0xa4441189ed02ba)) (q (w 0x197c31185fb02ba 0x1c4a286930c1a 0x38c3d980df0d26 0x17c0ae80d500ba) (w 0x15142ec40078026 0x2942ad80f680bb 0x1c402e40a58276 0x83c003809d078a)))) (q (q (q (w 0x1a4c009805f02ba 0x37e556805e80bb 0x124c06f85450b9d 0x2741e2807109c2) (w 0x1c248862308fe 0x17c0ae820f0d26 0x4ec3e740df8026 0x15403887fd045a)) (q (w 0x83c003847f0d26 0x37c009805f02ba 0x31c15540e180ba 0x5140b0886b0436) (w 0x11fc05180d50862 0x1a4c00384910c7a 0x4c02f815d041e 0x1f6a051c0df00ba))) (q (q (w 0x31e26d886b027e 0xe8c0f7802900b5 0x6c40c1402987f6 0x88c15581db031e) (w 0x1014497832b060a 0x182c0b881390052 0xa6047837b00aa 0x31c01482f50f95)) (q (w 0x23c07080a3014a 0x17410980df029a 0xf142fd85fd0c7a 0x11fc305809d0922) (w 0x574038820f000e 0x1e009805f0d26 0x1fa2014c15f003d 0xa9c00f40558dae))))))) (q (q (q (q (q (q (w 0x17643a87e880b7 0x2440b84071884a 0xaac08c807109be 0x4c349865f055a) (w 0x18ec1f3845b00b6 0x3e400384750956 0x182c02d805c811f 0x137a02ec013011e)) (q (w 0xf9c22d86930246 0x1c23a84ab0c76 0x16c009805d00e2 0x3b4216841c80bb) (w 0xf9c310805d1876 0x137a02ec0070956 0x1a4c00384750206 0x15402f40719876))) (q (q (w 0x1c422a801f13ce 0x1c23a88a31876 0x15602d80130d26 0x1c23a88a3020d) (w 0x1fa2038c05b0d26 0x76414382af05de 0xaac068817100d6 0x53409284af08b2)) (q (w 0xf1c28e86a509b6 0x244c49e802f055a 0x182c1f1809d08f2 0xde402a80f900e2) (w 0x228c02d863b070a 0x156349800708ea 0x1e63f780790ff5 0x290407a80090825)))) (q (q (q (w 0x180c293408f8862 0x17402a842f067a 0x172c47482e28123 0xa5c2a281b50a5a) (w 0xabc177814d003e 0x10bc19e8379013a 0x1a4c003847500ba 0x12bc37940a380aa)) (q (w 0xf8c1bc80a9011e 0x28c3e7408f8862 0x17402a808f0122 0x1c34984751146) (w 0x77c39187fa80bb 0x116c086828104fe 0x18c45f282ed0926 0x17463f8c41056e))) (q (q (w 0xf8c23a88a300b6 0x2741568571085e 0x1c31d869306f2 0x1fa4009805f00aa) (w 0x310202ac07100b6 0x1c41f187e50f46 0x4c02f805b00aa 0x57400384750c76)) (q (w 0x4e25588a8800f 0x26c202ac5a510a9 0x12a202ec60f08fa 0x1c62fb86010c62) (w 0x2ada047c47b003d 0x90c64b40918c4a 0x230c023881e813b 0xfd45a688da8147))))) (q (q (q (q (w 0x2a62ba8b6e814b 0xf8c21884730801 0x24e04985ce818f 0xeb2068c4b100bd) (w 0x193c2bc85010b8a 0x17206acb490ca2 0x266c1a981950c02 0xc941e3854d17fe)) (q (w 0x37e307828d085e 0x17a070c2430f9d 0x255c3fa40ed8d1a 0x1b5c27f80e681eb) (w 0x18c432882b710c2 0x1ae417640f7905e 0xbbc15f8153029e 0x20bc15b88610ec2))) (q (q (w 0x25fc45b40f781ee 0x9cc0ac41078736 0xadc08389030fea 0x2761f3809c820f) (w 0x2fa208cc00702ed 0x7a083c8b7020e 0x7ec0734123851e 0x3f43128651057a)) (q (w 0x1fd427f88610ec2 0x3d407b40e7820e 0x39c60940f5820e 0x7a073c0f5020e) (w 0x3de3fa80f58546 0x5da07ec6870735 0x3f40ee41078a8a 0x39c02f826f0f2a)))) (q (q (q (w 0x17a092c17701ee 0x3f60bb80e701fa 0x3f41cd82a10d19 0x5dc07b80e700be) (w 0xfc0f840e7824a 0x9740fb807c807f 0x22c3f240f79376 0xbb41d380f7000a)) (q (w 0x189c17e839305de 0x2c543678a090bbe 0x6da045c4670ca2 0xae4292869f186a) (w 0x1d041ef87e515ae 0x28241c983770116 0x189c5478b150d9e 0x22e07384670ca2))) (q (q (w 0x200207bc59502ed 0x3f600f808b052e 0x8cc15882150165 0x9bc3a087e51416) (w 0x2ce3f380050f06 0x97c28b86c91835 0x8cc15886b70dd2 0x1fec13787e51416)) (q (w 0x117422f8465022a 0x1d043f581770166 0x22c40080050f06 0x3f43f388bb10ea) (w 0x22c400816501ce 0x183c1bd81948117 0x147c2ab839c8167 0x4560c9865081fb)))))) (q (q (q (q (q (w 0x7a092c4ad00bd 0x135c0b44139891a 0x13342688ace8277 0x215209ec5f70bd2) (w 0x39c42441438232 0x5460ad80e6828b 0x222a0adc94501cd 0x182c356415f8c12)) (q (w 0x4a620a812882d3 0x2920b8c54d0645 0xc2440840a589fe 0x63e3078c848307) (w 0xd920cac22305f1 0xf400841c18a9e 0x71611589268023 0x23fa041c6110105))) (q (q (w 0x91415441c78c8e 0x6fe30481be83af 0xf220ecc6250cd1 0xbf40dd41db80de) (w 0x2a631980a88377 0xc6a095c12d0255 0xb24608412d8c1e 0x8e274802283bb)) (q (w 0x1fa0e5c1cb0391 0x10c41d4407f9492 0x1465ee805083bf 0x17a0f0c64300bd) (w 0x186402f41eb8c36 0x7c631f805e83df 0x17a0fbc64100bd 0x1a1c02f41fb8a92)))) (q (q (q (w 0x81e347805e840b 0x17a106c2d700bd 0x13c402f420f8cf2 0x8862db805e8437) (w 0x17a11ac5bf00bd 0xb3c02f423785a2 0x9ee25b805e84a7 0x17a13fc2d300bd)) (q (w 0xb6c02f428185aa 0xa1e16c805e850b 0x17a147c5b500bd 0x12d402f42918d22) (w 0xa5e340805e852b 0x17a150c67d00bd 0x19ec02f42a38cfe 0x17e342805e854b))) (q (q (w 0x171a153c6610979 0x198403342a98cc2 0xaae33084ba80cf 0x12fa156c6610d35) (w 0x44400f42b98cc2 0xafe245801e8223 0x7a05ec0bd003d 0xa2c00f429b8536)) (q (w 0x32e065801e8517 0x7a02bc057003d 0x121400f42cf88ee 0x59e0b3801e85a3) (w 0x152a00fc127003d 0x4fc092822d13d6 0xf1c28e855309b6 0x4fe11a8076824f))))) (q (q (q (q (w 0xb4e2d584570435 0x8a216ac2350541 0x8b45944229845a 0x59c16784e085af) (w 0x344629884a85b3 0x16ac14b42db8926 0x5260a482aa85bf 0x83402f42ab883e)) (q (w 0x43c1ff405f83c2 0x83415042e18186 0xbae047893c85c7 0xbce05e80cb0e7d) (w 0x1a7217cc4731279 0x14c420542fb8186 0x124c069875885fb 0x1fdc15e824e8617))) (q (q (w 0x18941f481d90cce 0x134c405424f9002 0x174c2e882ad08e6 0x46c273824f0b56) (w 0x25043f78041060a 0x88c0d6832d0a22 0x5dc2c384150252 0x25841f1864705ce)) (q (w 0x65c2c0860f0472 0x93c1d987fe849f 0x93e63081970c1e 0xf2a18ac0070ffd) (w 0x15b4049431b8a62 0x4c42c7803d037e 0x7d2098c00700ea 0x13da0a4c5bd0292)))) (q (q (q (w 0x7dc0f881bf86a6 0xa9218ec1fb0bf6 0x7c438f431f83d6 0xe74470432383ee) (w 0xc7e076831e8657 0xc7410181fb037d 0x52c3ec41bf81da 0x7ec15282a1099a)) (q (w 0x1a5c494414b8a8a 0x1da19fc553078e 0x1e0213fc28104fe 0x1b0402a4347905a) (w 0xe84003832b08e6 0xd4613882730ac6 0xb8a1adc1ef0545 0x3b40a542e383d6))) (q (q (w 0x3440f7811e86bf 0x6a41ed88c6823f 0x62439386dd0d46 0x26340b982010b66) (w 0x230c4ec833507d2 0x52c02084e9023e 0x1c3bb8877111a 0xdfa0b9c0ed0ae2)) (q (w 0xcd41888135826a 0x158c36081728353 0xe8429785550ace 0x195446a4173800e) (w 0x1c2b8845d02e6 0x6a410d814a82e7 0x177431386290a0a 0x14fc32986230bb6)))))))) (q (q (q (q (q (q (q (w 0x1c1c08f817f0e62 0xd4c0068017002a 0x5cc28d85690e3e 0x3b41d0857108ba) (w 0x7bc152417388e6 0xc4c2ac417f81a2 0x223446a88b70a7e 0x15c422e8b048353)) (q (w 0x804189839a8403 0x15c40b981a901da 0x1c1a100c00708ba 0x1c1a188c1f703e2) (w 0xe842b18365859e 0xe841b2436d8402 0x118c48643658402 0x194a1bbc31f101a))) (q (q (w 0x103404c872d0c52 0x140c0c383770926 0x22141e9875710b2 0xc6401080ed02fe) (w 0x27442b881a9137a 0x221422e88831392 0x3b4188836d02fe 0xd9428d85550402)) (q (w 0x1fbc00381730742 0xc740a540998402 0x26429b8c7f0436 0x193204cc0ed0742) (w 0x9740d286a3125a 0xc7c157881900c6 0x124c2078bf3052e 0xc3c1af8c53066a)))) (q (q (q (w 0x27441e989c90042 0x15c422e817f117a 0x6a4436876d01da 0x2224003845d0ae2) (w 0x26419181731166 0xb3c38f40218742 0xe8404c80210ac6 0x18e16780a48043)) (q (w 0x18a04cc3f10735 0x3ca010c0210d82 0xa5c0a3832b046e 0x7bc20c8423085a) (w 0x18e00a835301a2 0x23414b827f0655 0xd641ae84cb086a 0x5c00a85d7060a))) (q (q (w 0x160c2a6867106a6 0x841e380ed0742 0x89421a832a811b 0xd4c1e385d706b2) (w 0x5c00a800d060a 0x3b41d0852f0aa6 0x56003808d0042 0x15200bc5530041)) (q (w 0x1ff4271842f0caa 0x3b416b8295052e 0x1b41b08007078e 0x3b42eb857108ba) (w 0x3b40a58021078e 0xa5414b408d8ace 0x234117871304fe 0x3b400a80170bae))))) (q (q (q (q (w 0x561678021078e 0x17f40fb81f100c5 0x3b41d0801502fe 0x158c1d08960802b) (w 0x56167801506a2 0x56400bc00501cd 0x39e1be8014811b 0x15c422e810f0351)) (q (w 0x1c16780e7014a 0x29fc2b1833e81e7 0x1c1d082cf01ce 0x43c0ad40f381e6) (w 0x39c05280f310aa 0x3ce0038015059e 0x83a0a3c29b1001 0x138c2ea844f054e))) (q (q (w 0xaf4615414b81e6 0x6a609180c882e7 0x534217810f1161 0xbbc481849311b6) (w 0x48c41d82b717ca 0x72100c2730f3e 0x7649b898d0afa 0x722100c20102b5)) (q (w 0x23cc0d2855f16f6 0x6965cb834f094e 0x1b8c0d281231075 0x21a41a083670dba) (w 0x214134881f03ba 0x223446a877705de 0xbb2042c1730402 0x522042c08502e6)))) (q (q (q (w 0x16c042414988a2 0x1fdc02383dc810b 0x6961d787e682e7 0x1f920e4cc4302b1) (w 0x38615782bd01c2 0x182c09c82fb0391 0x31020eec0070393 0x1c0ee87f71486)) (q (w 0x2004042815b0ffe 0x81c1504085810a 0x5fc19e41dd8436 0xac442a420189ee) (w 0x1f9a153c0c91076 0x23bc3f3430f8562 0x7c3668ca5021a 0x5ec186839f03ca))) (q (q (w 0x2e5401785330ff6 0x240c065814d021e 0x18142f8823105de 0x4361738005028a) (w 0x3b40a6c21b0541 0xc3406a87ff126e 0x32c5ca85330ff6 0x1fac2ff85f90462)) (q (w 0x1f9c315865108ba 0xadc15781451002 0x1440087e7021a 0x1145b340d585ce) (w 0x2d243f781e507a2 0x14cc3fd830d064e 0x35458a80cb172a 0x18ac328845d072a)))))) (q (q (q (q (q (w 0x1f9c1598a5f11e2 0x1fac1738005028a 0x116400810d0e82 0x114121826b1949) (w 0x924399404585ce 0x1d0441640d58496 0x4345ba87e4821b 0x1140bdc0d50fce)) (q (w 0x90e36a80459002 0x14cc5ca832700f1 0x2dc10d80cb0272 0x81412382450542) (w 0xabc18782b70fca 0x1ffc003815705de 0x140a285ff0bf2 0x90c3f3804505ce))) (q (q (w 0x16c022c04502ca 0x15ec29f8b0880f3 0x206205bc829106a 0x2dc4ef876d0372) (w 0x55c21288c2816f 0x207c15882ef13b6 0x8ec11880b71076 0x18142f8802f172a)) (q (w 0x2fc2998327061a 0x9041c78005028a 0x8f417380f9047e 0x11205bc079008a) (w 0x2de05b80bf81ea 0xb9c002810f0289 0x5140ab810e8463 0x20ea121c2e7000a)))) (q (q (q (w 0x1fe4328406980d2 0x85c10a8c0500d2 0x1e411882f505de 0x2dc22e8243017e) (w 0x116022823d0476 0x168a03cc0d10545 0xa5460c40b781e6 0xc740ee40bf885a)) (q (w 0x8c60fd821b04fe 0x8ee11b81eb0541 0x1b44b1836102ed 0x3c421b406d8812) (w 0x128421081b70af2 0x258c08c40f18946 0x90e5cd877a836f 0x161c11184151791))) (q (q (w 0x153c12187e90d52 0x137a122c0f90e82 0x5b4123c697142a 0x1fd421882ef0fd2) (w 0x3c44c280870626 0x128c12287fb09d2 0x16ac2d685af0926 0xcd45cc81d90cd6)) (q (w 0x1fac03687ef0a7a 0x6dc0bb88010e82 0x1fdc4ed878280db 0x139411980d10862) (w 0xf343f387e509c2 0xabc13f8253046e 0x1e0c06e8410810f 0xcd413a81b78fca))))) (q (q (q (q (w 0x124c150823b03f6 0x8de14b80d10fee 0x151419a826d036d 0xf142ea83390862) (w 0x17ac2fe81f112c2 0x1fdc0928493046e 0xa5c14a871301a2 0x8ec2a987ee8477)) (q (w 0x1fbc0f882368477 0x175c1cc83c712c2 0x49414a87130476 0xd6c3fb4237852e) (w 0x25841f4829503ee 0x8d411084e900ee 0x16ac34b827f0462 0x17341e687fb0136))) (q (q (w 0x1c1e387ef1002 0x8ee13687e48137 0x14f419a8af901ba 0x129c3f342458fde) (w 0x20ac3f281171016 0x16343b786170f7e 0x172c04d80770c1e 0x13841f183cd0b9a)) (q (w 0x15b40b1809912c2 0xcf43c182450b76 0x16ac34b842f0862 0x137a04dc7f707da) (w 0x16ec2b681630132 0x91c40041178d2e 0x24941224247800e 0x5b42dc87830132)))) (q (q (q (w 0x26c08b824702c6 0x1fdc1f685ab0d2e 0x1c40086251232 0x2d8440040998b56) (w 0x253a04dc493000e 0x1f3c3f241178d2e 0x45c3f48ab902f6 0x160c4cd84170062)) (q (w 0x1bc4b087af09ee 0x1894307805d007a 0xabc2a383e1084a 0x12ac04d85ab13ea) (w 0x1c40084930966 0x6e409188348063 0xf402d88d4807b 0x9a440c80f50eda))) (q (q (w 0x15fc10b83d0807b 0xbd40fc82b50aee 0x55c48188f1162a 0x2be424982de80bb) (w 0x8c204dc2af0822 0x86c2eb8399079a 0x400180b4822f 0x138407385d48003)) (q (w 0x52e0a584e48007 0xf601e829b109d 0x1fea0b1c2530541 0xa4408b403d807a) (w 0x5b61158545022f 0x276c19a88ad15f1 0xa54270417b81ba 0xc6c1cc823083f3))))))) (q (q (q (q (q (q (w 0xb52123c2070a62 0x1da124c1e1050e 0x80a108c211050a 0x3b428e420383ee) (w 0xa160f082e28497 0x3cc08e8221044d 0x139414a812505a2 0x47607683c709c6)) (q (w 0x4946528121003d 0x137c1cf8331052a 0x40c076851d04b2 0x10c417080c3021e) (w 0x4f41248076803f 0x139426f83cd052a 0x5fa090c0ed04b2 0x136a09ec1f10442))) (q (q (w 0x89e00a8569024a 0x15a403180eb0cc5 0x5fc2fe81f7083a 0x4f421680d103de) (w 0x20943a483d080c7 0x152c23e83fe81d7 0x92621782f9073a 0x9660fb81f10739)) (q (w 0x162a143c0f50fd1 0x3b40bb42b38436 0x7e00f8176856b 0x238216ac2730fd1) (w 0x151410d87d50732 0x84415142df83f6 0x3440f781e102fe 0x14140c480ae8423)))) (q (q (q (w 0x2a842858b910ab2 0x50c189853f0af6 0xb3c11440af8e9a 0xf1c27184db0052) (w 0x34421588530aa6 0x238411085ce8453 0xa1c16782d1016e 0x59c09f82d685c3)) (q (w 0xb0417086a70052 0x212c4298553078e 0x51405788430452 0xa1c16a8789100e) (w 0xad43f4805b007a 0x8b419a82de815f 0x124c14a81250822 0xcd40d1887a827f))) (q (q (w 0xa5c1578b1d04c6 0x210c19e82d3027e 0x60a09fc84b01ba 0xc9c2a58077035e) (w 0xa40b383e50282 0x24f420083ff127e 0x156c09f842f0a3a 0x214c3f48613019a)) (q (w 0xb544038789007a 0xa615a80af021e 0xa601482690fd1 0x40c02b804d10ad) (w 0x20b4657404d8446 0x3d43a087e500af 0x162c1018568815f 0x47207dc2d301f6))))) (q (q (q (q (w 0x3ea08ec103086a 0x203a07dc88d0a7e 0x88c21a83c7044e 0x230c0bb80fb027f) (w 0x2be0a2826f015e 0x259c39a83470f09 0xbc207dc145000a 0x2bc07dc0fb04d2)) (q (w 0x1b92057c2b5028a 0x1d5c16782d1105a 0x47426f8211101a 0x10b40688103009a) (w 0x1360bb813d04de 0x2e9a08ec16b110d 0x40c02684df08ba 0xad40a280d1085a))) (q (q (w 0x10405f404d815e 0x47411a821b00ee 0x3440bb813f00c6 0x2bc02682b5085a) (w 0x51407d803d0052 0xc4c366404d8052 0x9cc13540638a7e 0x277c41440af84de)) (q (w 0x3ee057804c817f 0x223c0f481870395 0x1af41b7833700f6 0x74c09586e71606) (w 0x271c18b83730dfa 0x8641b485891692 0x15ec39a878b0f0a 0x9a4002896700c6)))) (q (q (q (w 0x13400287830576 0xa407d803d028a 0xf1c35584da80f7 0x259c2bd817701da) (w 0x1ec068842b000a 0x3ec4b3806309f6 0x514002803d009a 0x49a026c1190052)) (q (w 0x13203dc42f01ce 0x4840f1401f803e 0x10c4081810f0a3a 0x7c0bb80ed009a) (w 0xd1c014401f84e6 0x39e00f87350f3e 0x3ee63c882d0f0d 0x9ac39a81b918f5))) (q (q (w 0x1e7c014825501ce 0x32e43c240e7803e 0xdaa00fc01f01ce 0x32ba073c613021e) (w 0x1b32081c0f5021a 0x7f45958c5b0342 0x4762bd864f0c52 0x47429f8123017d)) (q (w 0xf4081802707da 0x92a05fc04d0052 0x1d8c0d7817703e6 0xffc1f28141064e) (w 0x2fc217824901ce 0x11407c810f019a 0xa408180270c26 0xa5426d40bf809a)))))) (q (q (q (q (q (w 0x86c17e82d7016e 0x7a05bc3c701da 0x3d440040bf817e 0x156c09182a68243) (w 0x20040878613019a 0x13400f80f9017e 0x49e4788cae817f 0x64c14289430fcd)) (q (w 0x47c3fb833505a6 0xacc3f781e50082 0x15cc0bb80ed0c5a 0x1fac3f281270ae2) (w 0xf402683ed01ea 0x10bc05b4127817e 0x47429c817703ca 0x49c01e804d07da))) (q (q (w 0x20341428828816f 0x47429c853f0436 0x476076857b11e2 0x17dc03d80a10541) (w 0x21ac42081f30442 0x147412480e707fe 0x334309810f085e 0x2dc0bb811d01da)) (q (w 0xfb4014803d024e 0x2fc00f80f9009a 0x7c6158800803f 0x45a00fc119017e) (w 0x10e2014c5370a72 0x52c00a808704ea 0x5dc1e6833f0baa 0xa6c10780d102de)))) (q (q (q (w 0x9fc148828100e6 0x276c4184015803e 0x1362ef862b15b2 0x1b9203dc29f003d) (w 0x88422e82d10972 0xf3400184e105b2 0xa4401e807b02ee 0x5bc140807304a6)) (q (w 0xe00a801f04fe 0xeb411b85ab0151 0xfbc1c884430736 0x18ac11984630ca6) (w 0x1fac3f387e50a0a 0x13a411580290522 0x15ec138828b02da 0x7c0bb800300f6))) (q (q (w 0xe00f826d007a 0x51a00ac1ef00f1 0xe08c801f0006 0x7e03b803b0129) (w 0x139c27481fb0c0d 0x2f406580ba8053 0x1ce0fd814c8077 0x51203bc08f0655)) (q (w 0x15c1ee40798d9e 0x1e1202bc0f50e82 0x31e41348787105a 0x15c3c1807b8e6a) (w 0x21e0dd850480af 0x15e0908057050d 0x25615f808f0739 0x83402f84170f9d))))) (q (q (q (q (w 0x297c060405f83d6 0x1f9c1778b49162a 0xee4419833d00be 0x55c02283430a7e) (w 0x17e19987eb0e82 0x17c3f780951765 0x14b42f686010076 0x143c0da852b0aca)) (q (w 0x51407c85450436 0x41202fc1eb000a 0x1c9404081ff0002 0x1b745c483a707a2) (w 0xfcc52f8b430d8a 0x29b41778b49162a 0x13a429c8ca50fce 0x1fac08187e500be))) (q (q (w 0xf40bb80f50e82 0x15c002800302ae 0x60b28121050e 0xf3c29984fd0809) (w 0x9bc13540578c16 0x15ec47885b0812b 0x401e88550fd2 0x2a6137880c8143)) (q (w 0x17a057c0af0001 0x55c13587ef006e 0x1e0a05bc0270f06 0x11a4043405f80be) (w 0x19540c486290c4e 0x13a429c888f0c9e 0x2dc1a187e500be 0x15ec04583ed004e)))) (q (q (q (w 0x26ec62d82dc80bf 0x14fc32785df00f6 0x1d5c1ba40878af6 0x79c20140b78f1e) (w 0x184c1f0842705d2 0xbfc0ba878a8177 0x177c2ee89bb0d6e 0x2c545c48b490c9e)) (q (w 0x1aac4f240bf8af6 0x33404380b7017e 0x15ec36781450c26 0x51403184fa810f) (w 0x117418687c680c7 0x18c29f81fd0d9a 0x2dc134880c816f 0x18e0318613019a))) (q (q (w 0x193c18385dd009d 0x85c1348745102a 0x240c47882f5042a 0x2ec027c46b02ae) (w 0x1b3205bc0cd0436 0x18a431384690376 0x223c32786550312 0xfb405b85390af6)) (q (w 0x21c031834300f2 0x30aa02fc57b00be 0x55c031c2ef04ae 0x2bc02f879f1002) (w 0xc01e81770142 0xbac2a5405f8002 0x141203cc0c30866 0x954126802903ca))))))))) (q (q (q (q (q (q (q (q (w 0x341f183dd007a 0x1e419880090016 0x16542c28057061a 0x81436a865f0ae2) (w 0x182c09c80c31386 0x5dc02f80030116 0x16c3f4805f00b6 0x4cc351400980be)) (q (w 0x1be400e818704f2 0x1cc29c8023006e 0x85c37482af061e 0x297c17a82ef042a) (w 0x1d043f587e702ae 0x1b5432f85710f06 0x182c1f689c3040a 0x40bb808b0272))) (q (q (w 0xc004803d00be 0x17c607805f00b6 0xe11f83048003 0xeea004c15d0001) (w 0xf4004880113be 0xa6c00040098002 0x8ac12340098012 0x58a006c21b0017)) (q (w 0x2c446401d83c2 0x23c43f3400b8436 0xa7a01bc28b0053 0x5da000c0010012) (w 0x7bc21d40098016 0x251c01e400b8c0e 0x1fa40ae880080af 0x202fc001010a)))) (q (q (q (w 0xf42bd80739316 0x402b805e80f3 0x25ec038830a80af 0x215202fc2c70dda) (w 0x15c000808500b6 0x15e03c80570536 0x32202fc33b00bd 0x1c641d82c701fe)) (q (w 0xa7c02b816510a9 0x1e602b800102b6 0x2043c2ab0831 0xa7a03cc0790b52) (w 0x2140a180a180ae 0x6943f440af8002 0x2f945a480f0816f 0x1fa43f5815316b6))) (q (q (w 0x18943fb87e7016e 0xf429c84e90002 0x127c63e805701ea 0xf429c800109d2) (w 0x27740708a7c8177 0xadc3f440bf81de 0x3292060c0010fce 0x9a406080c980ae)) (q (w 0x109432c849313ea 0x452077c0010082 0x1fbc19a83e90b5a 0x427486250fd6) (w 0x255c3fb803d0a72 0xfb402b80ef0176 0x9405f87328177 0x101c3f381cd142a))))) (q (q (q (q (w 0x189402b87e90fd6 0x88c21281b50002 0x9602b82690a8a 0x16ac0ec8ca50181) (w 0x6d4012833d10f6 0x15c0bb80bb04d2 0x9600080a1015e 0x1f9c3f2810d0fd1)) (q (w 0x9407a8057194a 0x9605080af00ae 0x1f9c05b82f717c9 0x15c3f48a15194a) (w 0x9a421783c70002 0x5dc01280a1015e 0x2ee02b8286816f 0x8c22083910375))) (q (q (w 0x174c2b8864d0a0a 0xaf40ec85ab0b5a 0x13a431287e51572 0x3d4000803d0a72) (w 0xfb40c580bb0047 0xf1c1a180570446 0x32441140bf8aa6 0x212c0008807108e)) (q (w 0xfb402b80228183 0x1f9415e81aa8047 0x8c07a849f0fee 0x154c05b80bf0182) (w 0x127c0128343078e 0x28402b81770446 0x9bc011c0af0002 0x28416a8022804b)))) (q (q (q (w 0x1fb42f481de816f 0x2fe1f084311742 0x124c4fa8ca51809 0x15c0208a15017e) (w 0x1fac46b40bf8002 0x2fc060c00107ba 0x1fdc15e806c817f 0x304000862507ba)) (q (w 0x2bc05b8273017e 0x1b6012802302ee 0x24dc0c289bf0385 0x7a05bc4e90a72) (w 0x187c0b082e503da 0x11cc49e86470236 0x74406a80ab12c2 0xf743a0882d0fce))) (q (q (w 0xc1405c8321078e 0xb5413980b70b2e 0xd84199830d004a 0xf405780010142) (w 0xc9c02b82230aa6 0x5dc218805306c6 0x280a00fc02300da 0x1c440f40238326)) (q (w 0x2f4065875c804b 0x1c602b80f480db 0x7c0ad80a10fd1 0x1e400fc00100e2) (w 0x2f43aa407187da 0x7d43f740798196 0x3340ea40ab8fee 0x124c07a80aa815f)))))) (q (q (q (q (q (w 0x162c2d5809116c2 0x2840a2801f00ae 0x2152038c00100e2 0x1f92042c001010a) (w 0x3d42d587e912a2 0x7c15680570b16 0x5dc05080850002 0x1cc04240918ae2)) (q (w 0x24604880738142 0xbba055c0a10175 0x27545ad83a700fa 0x3d43f28741057a) (w 0x189400f80570156 0xf42bc85730122 0x1cc00080a1010a 0x113203ec05702ca))) (q (q (w 0x19438180e101a6 0x162c03885ab03b2 0x15c415680570fce 0x101c0bb85790ae6) (w 0xf401980a1010a 0x2ac000815902ae 0x19603e8269003e 0x194038c26907b9)) (q (w 0x392032c07d04aa 0x195c36480810202 0x11841aa8a6d17aa 0x40ab85790ae6) (w 0x2d6c501803d003e 0x1f412a815918fa 0x13a405580010c4a 0x21401e80650a72)))) (q (q (q (w 0x1f412a80710142 0x602b816500e6 0x402b80f50fd5 0x258200fc4ff0003) (w 0x35432286070c8e 0x430789ab0512 0x1fdc3f383e10a8e 0x2cc023809f0536)) (q (w 0x40bb806f0a86 0x137c0738030807b 0x4087842507c2 0xa6c04c82428063) (w 0xf434b80cf0062 0x5dc03785430166 0x9ec26040318002 0xa9419e85710b06))) (q (q (w 0x13dc1178bbf0636 0x81c118801d063a 0x18401881fb0436 0x5dc03785430166) (w 0x63c12d401d8002 0x4037860f084a 0x7ec0e380fc8063 0x93c2ce81cd0e66)) (q (w 0x1bc30785431356 0x43413587e70002 0xf607c87e90fca 0x183c0cd88f70b19) (w 0x7401e80010c4a 0x208c3a482dc80af 0x96412d406191e2 0x1844038753009e))))) (q (q (q (q (w 0x14542b881230652 0x150c4d5819b0b1a 0x407c806f0c1e 0x86c1478560809f) (w 0x163428a84f70652 0x1bc30785430336 0xcf4032c00103f6 0x13c087891d0ab6)) (q (w 0x407a80cd0c1e 0xfac0418304809f 0x8e419581f707c6 0x150c4d585990b02) (w 0x67c0fd806f0c1e 0x15c02740718002 0x236a00ec01d007a 0x215201ec0010b26))) (q (q (w 0x156c0d4404f91d6 0x215415e80f9019a 0x163440f804f01e6 0x236c000819b0c1e) (w 0xca412c8292809f 0x19428a85c1067a 0x1bc30785430336 0xf402780578002)) (q (w 0x20040a38855008a 0x258200ec0f9003a 0x1ffa01ec1f703e2 0x13e000860f0ad6) (w 0x743c1827504d6 0x1c2039c27100cb 0x9040014071893e 0x26ac0cd80570a2a)))) (q (q (q (w 0x4037860f0a86 0x9cc24f878900e2 0xe00e806500e6 0x76000860f0f8d) (w 0x13e202bc26d0005 0x28543ff803101be 0x1bc20382c50fce 0x1fa43c180450e82)) (q (w 0x99a018c001009e 0xc43ff80010436 0xc400805704de 0x13e30780008063) (w 0x202bc5510001 0x18440004065864a 0x1ce0cd800080e3 0x203ec54f0001))) (q (q (w 0x13d40004081882a 0x21628980008107 0x2048c5110001 0xca40004099865a) (w 0x2ae28680008143 0x2059c5910001 0x67400040b78a9a 0x2f60c880008177)) (q (w 0x205fc5150001 0x228c00040c18b06 0x34e14c80008193 0x206acb790001) (w 0x2d3400040e19566 0x39e4cc800081cb 0x2077c21d0001 0x265c00040f19746))))))) (q (q (q (q (q (q (w 0x3f64b9800081f3 0x207fcc490001 0x2e3400041019912 0x4160d680008207) (w 0x2086c5870001 0xf0c000411583ae 0x46e0ca8000822f 0x208ec7290001)) (q (w 0x1b6400041219676 0x4ae2e08000824f 0x2099c6170001 0x1634000406f80de) (w 0x5060af8000827f 0x20a3c70d0001 0x7c422414b89e6 0x5361fc8000803f))) (q (q (w 0x20adc1c10001 0x1ebc00040118022 0x5861ab800082bf 0x20b1c28d0001) (w 0x164000416784ce 0x1d603a800080b3 0x20b5c5350001 0x2344000416d8f26)) (q (w 0x5d6491800082df 0x20c1c9410001 0x76c0004185902e 0x4a60948000830f) (w 0x20c4c1970001 0x4b4000418b869a 0x4ee09d8000825b 0x2097c12f0001)))) (q (q (q (w 0x3c000418f8b42 0x6464338000801f 0x2052c0a50001 0x5c400040df81be) (w 0x65644f800082e3 0xcaa000c1310001 0x9a40184131887e 0x191c0c140038006)) (q (w 0x3be0a480ee8063 0x10ec088827b08b5 0x7dc04782eb0702 0x5da088c309009e) (w 0x1f40bb414981be 0x65e32480028307 0x118c41281230fd5 0x65c40483010606))) (q (q (w 0xc0a08176832f 0x1140ae87e88283 0x1d402787f704b6 0x1f94023807300de) (w 0x57424f419b80e6 0x50600181410336 0x10bc0a38265070d 0x11fc027816b02c6)) (q (w 0xc0a08118828f 0x29413d833c8283 0xc7404982a509ee 0x81c10d8545030e) (w 0x24e0fd806f11b6 0x5f41288019014d 0xf8c1e7816d005a 0x5ac0c8812b014a))))) (q (q (q (q (w 0x814000401980ca 0x65c00c81770003 0x504001801983f6 0x1140ae883e805b) (w 0x1bc023886504b6 0x65c43b8075009e 0x464016878b1012 0x64016819710ee)) (q (w 0x660cb802d10ee 0xb604c80cb0039 0xc03ac075025d 0x1cc08e40a78032) (w 0x262c2b888730197 0x29c43b804f0fd6 0x5da03ac01900ea 0x64053c1670436))) (q (q (w 0x9cc3f5401980ea 0x62001c0030032 0x3e41c0407584de 0x13c1f181c70062) (w 0x94c0ee81768063 0x1f7c043411d83c2 0x6403784290a8e 0x151c1f0803101f2)) (q (w 0xc600c806f0852 0x21e15482090211 0x1f9a084c15d0005 0xf8413987e509de) (w 0xc400c842901de 0x38a018c7e10006 0xc2071c0f704ca 0xbea018c01904e6)))) (q (q (q (w 0x64001847f009e 0x6c405e808681df 0xe1417c838102c2 0x41c00c8431009e) (w 0x4cc4158120810f 0x41c04380e3027e 0x1c0b4804f00de 0x6423f84310202)) (q (w 0xc40a380ef067a 0x62018c1090006 0x4e417d40878276 0x43ff40e3809e) (w 0x9cc0018031010e 0x1f9a000c0750032 0x1fd440087e50ef2 0x1bc44987c88007))) (q (q (w 0xa2c3f387e50a8e 0x24242d480a28033 0x5da00cc0010032 0x64018c0710196) (w 0x191c11e860680eb 0x1dac41783e7010f 0xae405980c111e2 0x1bc3128a2d0736)) (q (w 0x151c00c80710002 0x20ea065c0750ae2 0x3943e483e7010e 0x151c038806f0a8a) (w 0x1d4065881f02ee 0x15c401840758032 0x28c043c4670dfe 0x6403a80011212)))))) (q (q (q (q (q (w 0x5140458ad48033 0x21c0a240758002 0x215203ac0750002 0x6403a808782a2) (w 0x1d60ae80198002 0x1bc08387c9183d 0x201c023884b0a8e 0x403a80190116)) (q (w 0x1bc069817680eb 0x6600c80750147 0x1f9a03ac0010fe9 0x7ec4008701023a) (w 0x1d60ae801900ea 0x32e47886cf105d 0x32c00483430125 0xc400085710512))) (q (q (w 0x2603a801900e2 0x15c423385191459 0x6605f8091061a 0x2603a829d0011) (w 0x403ac08b0fd1 0x6402a408b8012 0x9cc000814500de 0x1c4004810700e6)) (q (w 0x28c04540098116 0x5e41b840098012 0xcdc03f86fb0162 0x6ac50384a30592) (w 0x661e980dd1466 0x1e0c00c805f0fed 0x1fac00087f50686 0x41c13a86250e82)))) (q (q (q (w 0x1f943f3880105ce 0x70a00cc0090516 0xf1c1b082230a52 0x217c0c4808100a6) (w 0x1fa4135800502b2 0x640008145020e 0x340bb40058012 0x9f46574005800a)) (q (w 0x9ac3f287411002 0x1fda002c0050fd2 0xb1c0d587c90a8e 0x1bc3f287830fce) (w 0x3613a828b020e 0x400cc1510fd1 0xbc43f4400d801a 0x86c076820080a7))) (q (q (w 0x5dc02fc1fb00de 0x3b402c831c80ff 0x1662f5806f0436 0x17a03fc07f02ee) (w 0x3403f405980b2 0x160048107000a 0xf1c11280810bb1 0x6fa006c1770d2e)) (q (w 0x1641e381170022 0x1bc10d854501da 0x145cd80308023 0xc413880868063) (w 0x5da002c0050002 0x46400480050022 0x1fa413680058012 0x12000c001011a))))) (q (q (q (q (w 0x141378001014e 0x413480048003 0x101405d83088003 0x5d4032804f029a) (w 0x39c2b88036800b 0x1415f808f12c2 0x39a004c175015e 0x141da808f014a)) (q (w 0xa6c0ba800900da 0x222004c29b0fea 0xa6c40080090516 0x3602b800c8013) (w 0x2584092828b0005 0x3cc06080b309c2 0x33c0e283c70d2e 0x340bb81490fd6))) (q (q (w 0x49a001c26d0012 0x26217810f019a 0x4b2001c29b0005 0x362198065016e) (w 0xeea001c15d0005 0x20043f287eb013e 0x242008c26d02ba 0x6f2018c083031a)) (q (w 0x69c12e4037809e 0x130c0aa83d10586 0x1c6c39283b702f6 0x15c42bf83a7001e) (w 0x8cc06c8b151656 0x1fac14587e70052 0x1fbc29e87830e82 0x43ff82070006)))) (q (q (q (w 0xa7c00888010fca 0x3e0ae827504da 0x20c008c0bd02bd 0xbc26f80370956) (w 0x13c21283e1021e 0x1fac3bc83ba8053 0x1fd411d80071002 0xa7c34b80cf0052)) (q (w 0x3c3fb81770306 0x6dc33282448053 0x1e0c3f28335163a 0x9b400080030fde) (w 0xb62014c2750052 0x4f413f8961079a 0xf414880d1002a 0xabc2d58236802b))) (q (q (w 0x37465187f515f2 0x543fb8a0f066a 0x1fbc29e82910776 0x413687e50006) (w 0x1e0c0c1822b0316 0x5dc00780290522 0x13842e580d48007 0xa6c13a8002801f)) (q (w 0x69c09b82ca8007 0x179458e841101b6 0x37404d401581ba 0x429e83351946) (w 0xde239845a8053 0x303a01ec00304ed 0x14c0a240578006 0x82c035806680a7)))))))) (q (q (q (q (q (q (w 0x414050818f0ba2 0x46c08681890446 0x40c1804f0102 0x17e00187e880b3) (w 0x17c3f587410589 0xc32482ad00b2 0x2f9c02181b280cb 0xc1427389070fee)) (q (w 0xc418680990122 0x43409481890446 0x14f4020804f0102 0x40c180df0fde) (w 0x6640ca815e8087 0x156c483802f0956 0x18841f08449084a 0xc06f8041009e))) (q (q (w 0x35c3fb40678002 0x280c595845d00ce 0x10c0c183ed107e 0x406f87ef0a7a) (w 0x65400840678006 0x241c01784ab071e 0x18841f08449084a 0x60c06f8041009e)) (q (w 0xcd401140118002 0x1fac59580110fee 0xf40218067142a 0x37c3f7853d07da) (w 0x3fa008c00100ca 0x84c10b83490b56 0x1a541db8bd505ea 0x7243fb849b098e)))) (q (q (q (w 0x1d043f5815702ca 0x44400800700be 0xc0298003093e 0x201c04f85b08023) (w 0x44001883f04d2 0xbe0918c728047 0xab402c8269058a 0x55c01980030c92)) (q (w 0xc24f80110046 0x8c02b88548047 0x23ac40f40338006 0x8c019805b04d2) (w 0x8e0018011093e 0xeb2019c0f50021 0x3c421f8269005e 0x2cac2b8857f010a))) (q (q (w 0xfb40198a031316 0x56c0c180730046 0x92017c01100e2 0x4401782690246) (w 0x8e01180df000e 0xc01185a90289 0x15402d8010804b 0x960018023004a)) (q (w 0x16c43bc82690b3d 0x940a1883f028a 0x4407a8023011a 0xa1a008c1770006) (w 0x5c403b40238006 0x3c2012c00302de 0x3f404280990222 0x182017c0cd0022))))) (q (q (q (q (w 0x9401785710246 0x56c0398269100e 0x1e2441f805f019a 0x322012c003009e) (w 0xc42989cf0272 0x21540c180248067 0x8c42980110066 0xa400a40238006)) (q (w 0x419a853d0e9a 0x252404240158006 0x96001804f01c2 0x87c11681f303f1) (w 0xd2c1db85d90053 0x14f40768025061a 0x10408f884b066a 0x408780df1086))) (q (q (w 0x2ac20240258006 0x4540c2860705e6 0x30419581f707c6 0x13c0c180250166) (w 0x43c00881eb10a6 0x212c00a88070006 0x37c4218041023e 0x1e24429802301da)) (q (w 0x5600180010022 0x29a442a87010b61 0x540a2800300be 0x3b401440238006) (w 0x4c0f986a6804b 0x3041958235024a 0x942ec818b0bae 0xc00880ed078e)))) (q (q (q (w 0x5c4167832a8027 0xd12009c0030026 0xfa4119825f1642 0x9a42d588070b62) (w 0x180415182a5055e 0x24406a84e70bf6 0xc03980710022 0x7cc2d340258002)) (q (w 0x8407682350b96 0x283c1a240218022 0x8418f817f100e 0x94059832b03ee) (w 0x4c085804105b6 0x17c038815b00e6 0x540a287890306 0x214c008802301da))) (q (q (w 0x442009c0030002 0xc404c80f10076 0x62408681050206 0x13c00980110306) (w 0x44200ac7ff0102 0x63c04c80f100f2 0x62408681050062 0x20402780110306)) (q (w 0x9da00ac7ff002a 0x543ff80030086 0x65404e87f6802b 0xb404b805101e2) (w 0x1b1405a8049003a 0x6c05680050d62 0x4dc22e8469109a 0xb3459581810226)))))) (q (q (q (q (w 0x85c3f3814b060e 0xbd402e81eb042a 0x9ac0138b1502ee 0x55c48187eb0e82) (w 0x13c1f68011008a 0xc00a80130c92 0x32200dc7830002 0x4e43ff8021840a)) (q (w 0x6c011c8010022 0x18a42bf81348037 0x64c32886550bba 0x47c29e87f7066a) (w 0x37c59580410fde 0xfb400887eb0ffe 0x8c00080150036 0x3d400ac00300a6))) (q (q (w 0xf8c00582ea8037 0x56c017832b0156 0x33403880730306 0x4c0508259002a) (w 0x1400e80030022 0x85410b82cd08ba 0x240c58a82f502ee 0x55c00d80cd0022)) (q (w 0x1600a8013008a 0x1400a80630025 0x54009815700b6 0x5403d8012800b) (w 0x141ea80050017 0xa0c0074005802a 0x49401b82a3052e 0x62c12c832b07c6)))) (q (w 0x84c15780ed02b6 0xbd417781770306 0x14008810f00e2 0xc00a80730026) (w 0x1f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102),(1,193),(2,14295433313),(3,16980516960),(4,117111478722656),(5,10201571352),(6,1085484621674782764),(7,14295433248),(8,1245311),(9,1245248),(10,1474712),(11,14227611673),(12,116561118920831),(13,1245228),(15,1908916),(16,139104395952254),(24,1099008067021070380),(31,584362711161498060632718368812),(32,13423403111),(35,69825498636343),(38,623986464194189560489871654937),(39,2007253),(42,1135023667216056444),(44,9445818450355998695468),(45,2072757),(47,1474624),(52,9297996782744185086015),(56,2007221),(58,116561118920801),(62,1974505),(64,16175177772),(72,1099008067021586596),(74,1135012671294480429),(84,109961431023670),(97,14295441557),(99,9002997513396912554080),(102,14295670933),(107,2150192940648630472857040875757634),(113,139102651064473),(116,9076770979995400216723),(117,460545734469137488663927832592),(118,141303418437728),(120,128657491927237),(124,972894631594500229),(125,54709501710746069099544582),(134,16174841900),(135,14832803936),(141,140753663295532),(145,1532085),(150,72846340893926239662972972),(152,1053954475876876379),(156,16980353237),(173,134156593750197),(185,963869286572482657),(187,240),(193,233),(196,1351724),(197,9445818460806594297952),(199,134156593750180),(220,4611978784842451361798),(231,9224444023324233981996),(247,16577650814),(248,16846250110),(272,132507192090750),(273,16174686252),(304,38085258972452033805811718),(309,1135012671428919341),(342,1157563655585259617),(354,38388006895668355785924614),(373,1098998720098902164),(381,1098999269787607193),(386,108312768168068),(394,16980017248),(407,8892285521561193054304),(436,35737819275309),(466,33249297426088228964196377),(491,572010484829044758),(500,495452590436966473),(536,119311307055200),(685,9003002018100078084192),(719,954868686333870134),(921,98966919331972),(1046,562985691509088262),(1203,10201563160),(1281,8523849820),(1388,1135009372893569078),(1429,8389484589),(1487,8892393620597372223599),(1520,117656267792451),(1542,4161200135),(1564,139100368863256),(1617,391847256401567769),(1618,1531948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d5c41481b91019 0x15fc09880ea803b 0x84c32781b90316 0x2cac176804d181a) (w 0x4c1b4801101da 0xcd41d240238006 0xac43a4883104c2 0x2cac00883690046)) (q (w 0x46000853d0026 0x2b6440a80d70ca1 0x8e000853d1012 0x1c40ad807d0021) (w 0x740118177002a 0x9a40078153029e 0x1c4066855b07da 0x43c09180091656))) (q (q (w 0x5402d801b000a 0x1a465140098026 0x230c134883b103e 0x48c02d855b0012) (w 0x5403880cd021e 0x259a002c013000a 0x167a002c0050016 0x5c39a826901f6)) (q (w 0xc00a8013000a 0x2461c80548013 0x140098017002a 0x9bc40340058006) (w 0x117417d884b008e 0xc002804f1406 0x2e02c81768013 0xd401c83d70ec9)))) (q (q (q (w 0x117417d8be1058a 0xab4004800b1406 0xc0028649009e 0x8840f881ce8013) (w 0xbac201830501e2 0xf8421480f901d2 0x104040804f03de 0x2e0008005001a)) (q (w 0x2a44168ca51051 0x140bb800d0eae 0xedc5cf83e8801b 0xc34048834b09ce) (w 0x60c111810d0312 0x419a853d0102 0x2c02787f7001a 0x2602f800902ee))) (q (q (w 0xc00286490129 0x25400240098012 0x30c004400b8006 0x9cc0024009800a) (w 0x264008009001b 0x38c09c81730041 0x343ff8009000a 0x6240c780f08013)) (q (w 0x24218804f025a 0x31c0c1800b000a 0x1400487ff009e 0xc2007c009062a) (w 0x2c00f87330102 0x2e4062804f0ffe 0x2418a8005001e 0xc03a8009801a))))) (q (q (w 0xac01f81c28017 0x1400081890096 0x46c00c80ec8003 0x4340058001065e) (w 0x5dc04081830446 0x12000c0030012 0x9ac000800584de 0x1d400340018006)) (w 0x1c0028000800f 0x34004800302ee 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4032 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1148 7),Z2166,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z340 7),Z4104,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1471 u30 30) u157 157),Z2368,Z3261⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2548,Z3663⟩,⟨(R u65 Z856 65),(R u101 Z1898 101),(R Z2776 u56 56),Z3941⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1217,Z2221,(R u121 Z3041 121)⟩,⟨⟨(R u1 Z401 1),Z4123,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u94 Z1542 94),Z2394,Z3319⟩,⟨(R Z651 u69 69),Z1749,(R (R Z2616 u59 59) u179 179),Z3757⟩,⟨Z910,(R u101 Z1939 101),Z2799,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨Z477,(R Z4143 u56 56),Z477,Z477⟩,Z1563,Z2439,Z3390⟩,⟨(R u71 Z742 71),Z1817,Z2674,(R Z3903 u26 26)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z2035 u56 56),Z2843,(R (R Z3976 u14 14) u56 56)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4085,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2332,Z3211⟩,⟨Z512,Z1600,Z2485,Z3506⟩,⟨Z791,Z1869,(R Z2722 u181 181),Z3921⟩,⟨Z1080,(R u121 Z2093 121),(R u57 Z2926 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1165 71),Z2170,(R u121 Z2977 121)⟩,⟨⟨(R u7 Z344 7),Z4108,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1527 94),Z2372,Z3293⟩,⟨(R u92 Z586 92),(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨Z883,Z1905,Z2784,Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4053,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1225 84),Z2253,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1546 94),Z2408,Z3325⟩,⟨(R u7 Z707 7),Z1755,Z2639,Z3823⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1971 7) 37),Z2805,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4070,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1279 121),(R u37 Z2287 37),Z3158⟩,⟨⟨Z483,Z4148,Z483,Z483⟩,Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u71 Z749 71),Z1834,(R u84 Z2680 84),Z3907⟩,⟨(R Z1046 u5 5),Z2055,Z2858,Z4000⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u84 Z1422 84) 92),Z2343,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z523,Z1614,(R u57 Z2490 57),Z3545⟩,⟨Z800,(R u37 Z1875 37),(R u101 Z2736 101),Z3925⟩,⟨(R (R Z1100 u30 30) u150 150),(R u121 Z2106 121),(R u121 Z2930 121),(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨⟨(R u71 Z369 71),Z4115,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1533 94),Z2377,Z3300⟩,⟨Z632,Z1724,Z2589,Z3742⟩,⟨(R u84 Z894 84),(R u37 Z1910 37),Z2791,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4057,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2262,(R u57 Z3118 57)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,Z1554,Z2414,Z3353⟩,⟨(R u7 Z716 7),Z1761,Z2644,Z3866⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1997 71) 101),(R Z2829 u56 56),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4074,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1322,(R u101 Z2307 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z487,Z4153,Z487,Z487⟩,Z1586,Z2466,Z3449⟩,⟨Z768,(R (R Z1844 u44 44) u164 164),(R u84 Z2689 84),Z3911⟩,⟨Z1058,Z2064,Z2907,Z4004⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u84 Z1431 84) 92),(R Z2354 u14 14),Z3251⟩,⟨Z538,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3610⟩,⟨Z805,(R u37 Z1885 37),Z2753,Z3929⟩,⟨Z1125,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2934 121),(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1205 u20 20) u56 56),Z2217,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z389 1),Z4119,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u94 Z1537 94),Z2386,(R Z3311 u124 124)⟩,⟨Z641,Z1729,Z2593,Z3749⟩,⟨(R u84 Z904 84),(R u101 Z1934 101),Z2795,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4061 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1253 57),(R Z2273 u124 124),(R u121 Z3136 121)⟩,⟨⟨Z470,Z4139,Z470,Z470⟩,Z1558,Z2427,Z3384⟩,⟨(R u71 Z733 71),Z1791,(R u60 Z2649 60),(R Z3897 u14 14)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2022,Z2836,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z288,Z4079,Z288,Z288⟩,Z1355,(R u101 Z2317 101),(R u94 Z3199 94)⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,Z1594,Z2479,Z3495⟩,⟨Z778,Z1865,(R u37 Z2710 37),Z3916⟩,⟨(R Z1072 u69 69),(R u57 Z2076 57),Z2911,Z4009⟩⟩,⟨⟨⟨Z334,Z4100,Z334,Z334⟩,Z1447,Z2361,Z3257⟩,⟨Z546,(R u94 Z1647 94),(R u121 Z2529 121),Z3635⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),Z2770,Z3936⟩,⟨(R u7 Z1137 7),Z2145,(R u121 Z2938 121),(R Z4027 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4033 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1149 7),Z2167,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1475 94),Z2369,Z3262⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2551,Z3665⟩,⟨Z859,(R u101 Z1899 101),Z2780,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1221 84),Z2222,Z3105⟩,⟨⟨(R u1 Z402 1),(R Z4124 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u94 Z1543 94),Z2401,Z3321⟩,⟨(R u94 Z681 94),Z1750,(R (R Z2618 u59 59) u179 179),Z3810⟩,⟨Z917,Z1957,Z2801,(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,(R u121 Z1274 121),(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨⟨Z479,Z4145,Z479,Z479⟩,Z1564,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3413⟩,⟨(R u71 Z745 71),Z1818,Z2676,(R Z3904 u26 26)⟩,⟨(R u84 Z1019 84),Z2049,Z2850,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4086,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2335,Z3226⟩,⟨Z515,Z1603,Z2486,Z3519⟩,⟨Z794,Z1870,(R u101 Z2729 101),Z3922⟩,⟨Z1083,(R u121 Z2096 121),(R u57 Z2927 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨(R Z360 u136 136),(R Z4110 u56 56),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u94 Z1529 94),Z2373,Z3294⟩,⟨Z594,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1906 37),Z2786,Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1226 84),Z2254,(R u57 Z3112 57)⟩,⟨⟨Z436,Z4130,Z436,Z436⟩,(R u94 Z1547 94),Z2409,Z3328⟩,⟨(R u7 Z710 7),Z1756,Z2641,Z3824⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1973 7) 37),Z2806,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4071,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u121 Z1280 121),(R u37 Z2290 37),Z3166⟩,⟨⟨Z484,(R Z4149 u56 56),Z484,Z484⟩,Z1577,Z2462,Z3427⟩,⟨(R u71 Z751 71),(R (R Z1839 u44 44) u164 164),(R u84 Z2683 84),Z3908⟩,⟨(R Z1049 u5 5),Z2056,Z2888,Z4001⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1423 92),Z2346,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z526,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2493 57),Z3548⟩,⟨Z802,(R u37 Z1879 37),(R u101 Z2738 101),Z3926⟩,⟨(R u94 Z1104 94),(R u121 Z2109 121),(R u121 Z2931 121),(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2201,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z370 71),Z4116,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1534 94),Z2382,Z3304⟩,⟨Z635,Z1726,Z2590,Z3743⟩,⟨Z899,(R u37 Z1911 37),Z2792,Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1248 57),Z2264,(R u57 Z3123 57)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4134,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,Z1555,Z2415,Z3372⟩,⟨(R u7 Z722 7),Z1765,Z2645,Z3868⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1999 71) 101),(R Z2830 u56 56),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4075 u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u94 (R u92 Z1326 92) 94),(R u101 Z2310 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z493,(R Z4154 u56 56),Z493,Z493⟩,Z1588,Z2469,Z3469⟩,⟨Z775,Z1845,(R u84 Z2692 84),Z3913⟩,⟨Z1062,(R u57 Z2067 57),Z2908,Z4006⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4095 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 (R u84 Z1434 84) 92),Z2356,Z3252⟩,⟨Z540,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3613⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),Z2758,(R Z3931 u56 56)⟩,⟨Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121),(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1212,Z2218,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z395 1),Z4120,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u94 Z1538 94),Z2388,(R Z3313 u124 124)⟩,⟨Z644,Z1732,Z2594,Z3752⟩,⟨(R u84 Z905 84),(R u101 Z1936 101),Z2796,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1265 121),(R Z2274 u124 124),(R u121 Z3137 121)⟩,⟨⟨Z472,Z4140,Z472,Z472⟩,Z1559,Z2432,Z3385⟩,⟨(R u71 Z736 71),Z1799,Z2650,(R Z3898 u14 14)⟩,⟨(R u84 Z1002 84),Z2026,Z2837,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4080,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1358,Z2325,(R u94 Z3200 94)⟩,⟨⟨Z500,(R Z4163 u56 56),Z500,Z500⟩,Z1595,Z2482,Z3500⟩,⟨(R Z780 u14 14),Z1866,(R u37 Z2712 37),Z3918⟩,⟨(R Z1073 u69 69),(R u57 Z2080 57),(R u57 Z2923 57),Z4010⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4101,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1468 u30 30) u157 157),Z2362,Z3258⟩,⟨Z547,Z1659,(R u121 Z2532 121),Z3644⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),Z2771,Z3937⟩,⟨(R u7 Z1139 7),Z2158,(R u121 Z2939 121),(R Z4028 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1158 71),Z2168,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z342 7),Z4106,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1476 94),Z2370,Z3263⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨Z864,(R u101 Z1901 101),Z2781,Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1223,Z2250,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z415 65),(R Z4125 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u94 Z1544 94),Z2404,Z3322⟩,⟨(R u94 Z690 94),Z1752,Z2632,Z3820⟩,⟨Z932,Z1958,Z2803,(R (R Z3962 u14 14) u26 26)⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,(R u121 Z1276 121),(R u37 Z2284 37),(R u121 Z3149 121)⟩,⟨⟨Z481,Z4146,Z481,Z481⟩,Z1565,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3415⟩,⟨(R u71 Z746 71),Z1819,(R u84 Z2677 84),Z3905⟩,⟨Z1028,Z2051,Z2855,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1393,Z2340,Z3231⟩,⟨Z519,Z1604,Z2487,Z3522⟩,⟨Z797,(R u37 Z1873 37),(R u101 Z2732 101),Z3923⟩,⟨Z1089,(R u121 Z2100 121),(R u57 Z2928 57),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1169 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨⟨(R u71 Z366 71),Z4112,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 Z1531 94),Z2374,Z3298⟩,⟨Z599,Z1712,Z2573,Z3696⟩,⟨(R u84 Z891 84),(R u37 Z1907 37),Z2788,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1227 84),Z2256,(R u57 Z3116 57)⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R u94 Z1548 94),Z2411,Z3351⟩,⟨(R u7 Z713 7),Z1758,Z2642,Z3825⟩,⟨(R Z942 u20 20),(R u37 (R u7 Z1974 7) 37),Z2817,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4072,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1282,(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z485,Z4151,Z485,Z485⟩,Z1579,Z2463,Z3443⟩,⟨Z758,(R (R Z1842 u44 44) u164 164),Z2685,Z3909⟩,⟨Z1054,Z2057,Z2891,Z4002⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u84 Z1425 84) 92),(R Z2351 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z529,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3551⟩,⟨Z803,(R u37 Z1880 37),(R u101 Z2742 101),Z3927⟩,⟨(R u94 Z1110 94),Z2117,(R u121 Z2932 121),(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1184,Z2207,(R Z2998 u124 124)⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,(R u94 Z1535 94),Z2383,Z3305⟩,⟨Z637,Z1727,Z2591,Z3745⟩,⟨(R u84 Z902 84),(R u37 Z1913 37),Z2793,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1250 57),Z2267,(R u57 Z3124 57)⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4136 u56 56),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,Z1556,Z2418,Z3373⟩,⟨(R u7 Z723 7),Z1773,Z2646,Z3895⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z2000 71) 101),Z2833,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4077,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1341,(R u101 Z2313 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1589,Z2472,Z3470⟩,⟨Z776,Z1846,Z2700,Z3914⟩,⟨Z1067,(R u57 Z2070 57),Z2909,Z4007⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4096 u56 56),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R u84 Z1437 84) 92),Z2358,Z3254⟩,⟨Z541,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3632⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),Z2760,(R Z3932 u56 56)⟩,⟨(R u7 Z1132 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121),(R Z4025 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4046 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1213 84),Z2219,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z396 1),Z4121,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u94 Z1539 94),Z2389,(R Z3316 u124 124)⟩,⟨(R Z646 u69 69),Z1734,Z2613,Z3754⟩,⟨(R u84 Z906 84),(R u101 Z1937 101),Z2797,(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1268 121),(R Z2275 u124 124),(R u121 Z3138 121)⟩,⟨⟨Z473,Z4141,Z473,Z473⟩,Z1560,Z2434,Z3386⟩,⟨(R u71 Z739 71),Z1813,(R u60 Z2655 60),Z3901⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2029,Z2839,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,(R u94 Z3204 94)⟩,⟨⟨Z503,(R Z4164 u56 56),Z503,Z503⟩,Z1597,Z2483,Z3501⟩,⟨(R Z782 u14 14),Z1867,(R u37 Z2714 37),Z3919⟩,⟨Z1076,(R u57 Z2083 57),(R u57 Z2924 57),Z4011⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4102,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1469 u30 30) u157 157),Z2366,Z3259⟩,⟨Z551,(R u37 (R u1 Z1666 1) 37),Z2537,Z3645⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),Z2772,Z3938⟩,⟨(R u7 Z1141 7),Z2164,(R u121 Z2940 121),(R Z4029 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1163 71),Z2169,(R u121 Z2945 121)⟩,⟨⟨(R u7 Z343 7),Z4107,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1499,Z2371,Z3292⟩,⟨Z573,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨Z871,(R u101 (R Z1904 u69 69) 101),Z2783,Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1224,Z2251,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z421 65),Z4128,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u94 Z1545 94),Z2406,Z3324⟩,⟨Z700,Z1753,Z2637,Z3821⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),Z2804,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4069,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 Z1277 121),(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨⟨Z482,Z4147,Z482,Z482⟩,Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u71 Z748 71),Z1822,Z2679,Z3906⟩,⟨Z1032,Z2054,Z2856,(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 Z1421 92),Z2341,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1606,Z2488,Z3524⟩,⟨Z799,(R u37 Z1874 37),(R u101 Z2734 101),Z3924⟩,⟨(R (R Z1098 u30 30) u150 150),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1171 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨(R u71 Z368 71),Z4114,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 Z1532 94),Z2375,Z3299⟩,⟨(R (R Z621 u5 5) u14 14),Z1723,Z2588,Z3704⟩,⟨(R u84 Z892 84),(R u37 Z1908 37),Z2790,Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1228,Z2260,(R u57 Z3117 57)⟩,⟨⟨Z444,Z4132,Z444,Z444⟩,Z1553,Z2412,Z3352⟩,⟨(R u7 Z714 7),Z1760,Z2643,Z3854⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1988 71) 101),Z2824,(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,(R u92 Z1317 92),(R u101 Z2304 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1583,Z2464,Z3446⟩,⟨Z764,(R (R Z1843 u44 44) u164 164),(R u84 Z2686 84),Z3910⟩,⟨Z1056,Z2059,Z2906,Z4003⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4092,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 (R u84 Z1428 84) 92),(R Z2353 u14 14),Z3247⟩,⟨Z535,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3608⟩,⟨Z804,(R u37 Z1882 37),Z2748,Z3928⟩,⟨(R u94 Z1116 94),Z2122,(R u121 Z2933 121),(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1196,Z2214,(R u121 Z3036 121)⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,(R u94 Z1536 94),Z2385,Z3310⟩,⟨Z638,Z1728,Z2592,Z3746⟩,⟨(R u84 Z903 84),(R u101 Z1932 101),Z2794,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1251 57),(R Z2272 u124 124),(R u121 Z3132 121)⟩,⟨⟨Z467,Z4138,Z467,Z467⟩,Z1557,Z2420,Z3382⟩,⟨(R u7 Z725 7),Z1788,Z2647,Z3896⟩,⟨Z969,Z2011,Z2834,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,Z1352,(R u101 Z2316 101),(R u94 Z3188 94)⟩,⟨⟨Z497,(R Z4158 u56 56),Z497,Z497⟩,Z1592,Z2478,Z3472⟩,⟨Z777,Z1848,(R u37 Z2703 37),Z3915⟩,⟨(R Z1070 u69 69),(R u57 Z2074 57),Z2910,Z4008⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4099,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u92 Z1443 92) u124 124),Z2359,Z3255⟩,⟨Z544,(R u94 Z1634 94),(R u121 Z2525 121),Z3633⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),Z2762,Z3935⟩,⟨(R u7 Z1135 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121),(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4048,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1215 84),Z2220,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z398 1),Z4122,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 Z1540 94),Z2392,Z3318⟩,⟨(R Z647 u69 69),Z1735,(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨Z908,(R u101 Z1938 101),Z2798,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1270 121),Z2276,(R u121 Z3142 121)⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,Z1562,Z2435,Z3388⟩,⟨(R u71 Z740 71),Z1814,(R u60 Z2661 60),Z3902⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z2034 u56 56),Z2841,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4083,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,Z3205⟩,⟨⟨Z509,Z4167,Z509,Z509⟩,Z1598,Z2484,Z3505⟩,⟨Z788,Z1868,(R u37 Z2716 37),Z3920⟩,⟨Z1077,Z2086,(R u57 Z2925 57),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1470 u30 30) u157 157),Z2367,Z3260⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2541,Z3661⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z2773,(R Z3939 u14 14)⟩,⟨(R u7 Z1146 7),Z2165,(R u121 Z2941 121),(R (R Z4030 u26 26) u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
