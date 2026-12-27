import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2478410 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 1695943) (lf 1974385)) (node (node (lf 253969) (lf 139649252048936) (lf 253969) (lf 253969)) (lf 12819226795) (lf 123709622493337) (lf 139105067180221)) (node (node (lf 1302679) (lf 131956697071716) (lf 1302679) (lf 1302679)) (lf 94905178124557991190806554) (lf 9445746396616225063072) (lf 3162383)) (node (lf 2214846489) (lf 1728707) (lf 7315742763) (lf 3162443))) (node (node (node (lf 2483134469) (lf 16107044871) (lf 2483134469) (lf 2483134469)) (lf 32438747488291) (lf 5704933395) (lf 974947)) (node (node (lf 2214731785) (lf 126456320278586) (lf 2214731785) (lf 2214731785)) (lf 91882494582086001678942224) (lf 14698569883) (lf 115457138711701987074490430)) (node (lf 7969822190145161560200) (lf 8389107741) (lf 13134568224772871192612) (lf 3277083)) (node (lf 1335331) (lf 1630279) (lf 68727060930661) (lf 3539285))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 121510599237829) (lf 141303956185273)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 12684927125) (lf 139103322218709) (lf 8658067569)) (node (lf 51129505521691) (lf 8523341883) (lf 128108608413863) (lf 3309867)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 132507057823949) (lf 3457383))) (node (node (node (lf 11342585993) (lf 16644276252) (lf 11342585993) (lf 11342585993)) (lf 3288719403) (lf 122059885166742) (lf 16980598971)) (node (node (lf 10268876933) (lf 17046683727) (lf 10268876933) (lf 10268876933)) (lf 3825541145) (lf 17114603743) (lf 3227907)) (node (lf 4228112411) (lf 4228259873) (lf 136905372803303) (lf 3277119)) (node (lf 1368103) (lf 7315497029) (lf 69826572574767) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 11274616839) (lf 1335429) (lf 1335429)) (lf 89464347826477860678565896) (lf 1513254010252525584) (lf 111225898279995991998988336)) (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 15101272217) (lf 141304224522429)) (node (node (lf 48930482233353) (lf 131956831289446) (lf 48930482233353) (lf 48930482233353)) (lf 1126004373065261226) (lf 6778806307) (lf 3293455)) (node (lf 10625473221738958618640) (lf 55531042021381) (lf 15906726059) (lf 3293515))) (node (node (node (lf 10000343173) (lf 16912539772) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 1794259) (lf 1007699)) (node (node (lf 11879456909) (lf 139650460008506) (lf 11879456909) (lf 11879456909)) (lf 97318390276241) (lf 51133398294557) (lf 141304358756543)) (node (lf 50031738724379) (lf 16980091067) (lf 1062977070778040516) (lf 3490077)) (node (lf 11208532131) (lf 14564253893) (lf 68727060930605) (lf 3211615))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 103915728511147) (lf 990909030104334484) (lf 136904768684216)) (node (node (lf 1220629) (lf 14228774996) (lf 1220629) (lf 1220629)) (lf 12349374612) (lf 139103322218653) (lf 141304358969585)) (node (lf 86322065875085) (lf 11732696719070832476190) (lf 1044962122311188646) (lf 3457325)) (node (lf 11611185315) (lf 1925325) (lf 139104127590605) (lf 3457387))) (node (node (node (lf 24740957921293) (lf 102265856147496) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 15101272277) (lf 16846250171)) (node (node (lf 14295474325) (lf 126458065109076) (lf 14295474325) (lf 14295474325)) (lf 2039993) (lf 17114587295) (lf 3350935)) (node (lf 10805829787) (lf 11806195463340117327904) (lf 136904835915945) (lf 3408193)) (node (lf 10846892702916925472774) (lf 15906513101) (lf 110621361578709332567638062) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 1597575) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 1433759) (lf 131952938975276) (lf 1433759) (lf 1433759)) (lf 3288703017) (lf 6376104027) (lf 1153060609606779068)) (node (node (lf 84628054252200188107210772) (lf 16644964464) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1548349) (lf 15369789603) (lf 3490067)) (node (lf 123705863938201) (lf 15369609413) (lf 15772442795) (lf 3244369))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 129205167038635) (lf 51133264076869) (lf 679987)) (node (node (lf 14027071633) (lf 1835203) (lf 14027071633) (lf 14027071633)) (lf 797232803100295312) (lf 68725718491165) (lf 1153061709118554302)) (node (lf 102814874558611) (lf 12684992669) (lf 1062977070777794724) (lf 3211559)) (node (lf 15235113123) (lf 15637995657) (lf 59930162339885) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 102265050841116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103915728511117) (lf 14967054487) (lf 8389615723)) (node (node (lf 46731190542357) (lf 15435874383) (lf 46731190542357) (lf 46731190542357)) (lf 12416508055) (lf 139103053652125) (lf 141304224751841)) (node (lf 121508719730837) (lf 17114325167) (lf 62129454243941) (lf 3178801)) (node (lf 95119098552453) (lf 1925315) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 9887797121270329483268) (lf 13892911144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 1843417) (lf 14020102025499227553884)) (node (node (lf 17044108140563) (lf 139652204838996) (lf 17044108140563) (lf 17044108140563)) (lf 12416524441) (lf 141302345474265) (lf 3178761)) (node (lf 12819095707) (lf 11806492702015035408416) (lf 132506789388457) (lf 3522881)) (node (lf 15503532199) (lf 15906611405) (lf 132507192090799) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 1835143) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 16174948497) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 14967087323) (lf 115457138711704186634747998)) (node (node (lf 6789122479188201341064) (lf 17047683198) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064438813) (lf 8634112179769926238370) (lf 3408153)) (node (lf 1008894837821505688) (lf 15369543813) (lf 68727060930667) (lf 3391829))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 12544200349672429731860) (lf 1859795)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 139103053766869) (lf 2105473)) (node (lf 981871590655615122) (lf 1135011022429847708) (lf 108203214782563847118798886) (lf 3408169)) (node (lf 55528088969251) (lf 972891882010476680) (lf 139104127639781) (lf 3539301))) (node (node (node (lf 10268778629) (lf 15033663516) (lf 10268778629) (lf 10268778629)) (lf 8707655931444491223180) (lf 122060287918278) (lf 8523833403)) (node (node (lf 10537312403) (lf 2031695) (lf 10537312403) (lf 10537312403)) (lf 12752191638) (lf 1576312102422429726) (lf 1157564758855909600)) (node (lf 8117414157133615890572) (lf 4228358177) (lf 1621357445551800360) (lf 3391803)) (node (lf 11611185285) (lf 5436448837) (lf 62129856929895) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 1777817) (lf 14020102025498287898684)) (node (node (lf 10671562903) (lf 2031840) (lf 10671562903) (lf 10671562903)) (lf 1531963) (lf 8302034753247350751392) (lf 3178765)) (node (lf 14966841503) (lf 680003) (lf 136905372803241) (lf 3162439)) (node (lf 8486285992611741450374) (lf 647239) (lf 140203773485287) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582308) (lf 1827023) (lf 62129856946257)) (node (node (lf 385041) (lf 102266124582956) (lf 385041) (lf 385041)) (lf 16040452267) (lf 16711885013) (lf 139105067049149)) (node (node (lf 1253401) (lf 16644866148) (lf 1253401) (lf 1253401)) (lf 105016045559979) (lf 1859683) (lf 3211535)) (node (lf 2214830105) (lf 1859779) (lf 109412288176133265261609002) (lf 3195211))) (node (node (node (lf 4630618117) (lf 16107233392) (lf 4630618117) (lf 4630618117)) (lf 58827831894059) (lf 1745107) (lf 974931)) (node (node (lf 3288473609) (lf 131953878499386) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 9224371956933029675162) (lf 115457101795695841518534718)) (node (lf 1269787) (lf 68723570745373) (lf 13134568226422339960868) (lf 3375389)) (node (lf 2617548835) (lf 1468216364241534982) (lf 62129722662989) (lf 3211609))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651596) (lf 990910679573217476) (lf 140754200363224)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 103366442385556) (lf 123709890928797) (lf 141304359002361)) (node (lf 85837127663781805736280084) (lf 8523341871) (lf 131407143526599) (lf 3326251)) (node (lf 95119098552483) (lf 1695949) (lf 132507057823917) (lf 3539303))) (node (node (node (lf 11342651529) (lf 138548935098396) (lf 11342651529) (lf 11342651529)) (lf 3288719399) (lf 1777753) (lf 17114816747)) (node (node (lf 14295441557) (lf 17047347326) (lf 14295441557) (lf 14295441557)) (lf 171527639466008) (lf 15101321375) (lf 3252619)) (node (lf 6375596059) (lf 8657559601) (lf 16175145191) (lf 3326271)) (node (lf 56627600613411) (lf 5167947789) (lf 69826438324327) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 11275395112) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 15101206733) (lf 111225898279995991730552880)) (node (node (lf 1433745) (lf 15033794604) (lf 1433745) (lf 1433745)) (lf 3288719405) (lf 136904298930329) (lf 139104127525053)) (node (node (lf 48932092911641) (lf 16644882534) (lf 48932092911641) (lf 48932092911641)) (lf 1126004373065261210) (lf 7181492323) (lf 3326223)) (node (lf 123705863954589) (lf 11953868503918561476612) (lf 16040943843) (lf 3342667))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 1728659) (lf 1007667)) (node (node (lf 10805715081) (lf 1695939) (lf 10805715081) (lf 10805715081)) (lf 132503030833321) (lf 68725718605853) (lf 140204578824383)) (node (lf 10404369013426501148690) (lf 103916399599773) (lf 1062977070778040484) (lf 3522845)) (node (lf 11476967587) (lf 15637995717) (lf 62129722466349) (lf 3277151))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 990910679573102740) (lf 1153058409375531192)) (node (node (lf 15944596496403) (lf 1835087) (lf 15944596496403) (lf 15944596496403)) (lf 12617810068) (lf 139103053717709) (lf 141304358969569)) (node (lf 121506572230805) (lf 12819325103) (lf 1071984270166769830) (lf 3522861)) (node (lf 125905692565667) (lf 1794255) (lf 139104127590573) (lf 3162479))) (node (node (node (lf 24740957888517) (lf 11274838056) (lf 24740957888517) (lf 24740957888517)) (lf 4228243499) (lf 1777877) (lf 16846119099)) (node (node (lf 14295408773) (lf 131955623329876) (lf 14295408773) (lf 14295408773)) (lf 12416524441) (lf 9371954918371161129118) (lf 3391749)) (node (lf 12819112095) (lf 11806492702015303909424) (lf 15638257833) (lf 3440961)) (node (lf 10847144907794593103878) (lf 14832738501) (lf 110621361574202983892762670) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 1695879) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 123709085556881) (lf 9445818464107210014928)) (node (node (lf 1695903) (lf 16644407340) (lf 1695903) (lf 1695903)) (lf 26941055115281) (lf 6376087579) (lf 1139548160517701820)) (node (node (lf 84628054252200188107194376) (lf 138554572243056) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4094124077) (lf 15772475619) (lf 3227927)) (node (lf 123705863938193) (lf 13758931077) (lf 9224444023324234498218) (lf 3260753))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 102816082649251) (lf 51133264076821) (lf 13651140118577370775602)) (node (node (lf 14027202705) (lf 15302418532) (lf 14027202705) (lf 14027202705)) (lf 1080961229026328720) (lf 123709890978005) (lf 1153061709118423230)) (node (lf 120407060603027) (lf 16980091053) (lf 1892455) (lf 3227943)) (node (lf 1017906985415508131) (lf 15637979273) (lf 68726792233005) (lf 3391845))) (node (node (node (lf 9740061023700435124228) (lf 13087506460) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 103915460010125) (lf 14564253847) (lf 8389615707)) (node (node (lf 46730922074117) (lf 15436734566) (lf 46730922074117) (lf 46730922074117)) (lf 12819161239) (lf 8265136760400524181660) (lf 141304224686305)) (node (lf 8117414157133615939732) (lf 17114325151) (lf 57731273498665) (lf 3227961)) (node (lf 11342749829) (lf 1925339) (lf 8855504637150434525356) (lf 3408241))) (node (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 16711950553) (lf 14020102025499227553852)) (node (node (lf 1252017190627065862) (lf 15302656100) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 16711622825) (lf 141302345441441) (lf 3211529)) (node (lf 14966579355) (lf 11806492700915523780640) (lf 16712016101) (lf 3547567)) (node (lf 11745419427) (lf 14832738445) (lf 140203907735783) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 15301927012) (lf 872488965) (lf 872488965)) (lf 32438747504683) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 1140957193) (lf 13893058618) (lf 1140957193) (lf 1140957193)) (lf 3288670225) (lf 16846135515) (lf 115457138711704186634747966)) (node (node (lf 7969822190145161576596) (lf 139654889193596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860061) (lf 13134568226422340206660) (lf 3424537)) (node (lf 1008894837821505680) (lf 125908377247941) (lf 68726792478821) (lf 3424597))) (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 1417261) (lf 12544182333624451366932) (lf 16779067602)) (node (node (lf 82814444134824463330082835) (lf 2031683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685090981) (lf 121510733455517) (lf 70927023841393)) (node (lf 981886983952629915) (lf 1564735) (lf 108202919607636519910162470) (lf 3424553)) (node (lf 55528357404707) (lf 1044949476048404616) (lf 130307900350637) (lf 3359079))) (node (node (node (lf 11342520453) (lf 125354795368476) (lf 11342520453) (lf 11342520453)) (lf 8707709976289488486540) (lf 122060287918230) (lf 17114833147)) (node (node (lf 117108525670547) (lf 2031823) (lf 117108525670547) (lf 117108525670547)) (lf 12349390998) (lf 1576329145188204574) (lf 1157563659344281824)) (node (lf 1302559) (lf 4228325425) (lf 136904835916005) (lf 3440955)) (node (lf 15369347237) (lf 6241787981) (lf 69826572574827) (lf 3539313))) (node (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 16711884953) (lf 141304224768237)) (node (node (lf 1253527) (lf 16913268860) (lf 1253527) (lf 1253527)) (lf 94905178124558541550665770) (lf 9445746397716005191840) (lf 3195149)) (node (lf 1318945) (lf 811075) (lf 16175145129) (lf 3211591)) (node (lf 1384489) (lf 778319) (lf 8855513644349823500462) (lf 3408255))))) (node (node (node (node (node (lf 1106053) (lf 10201653272) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 1958095) (lf 111225898279995991999184976)) (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 136903762026649) (lf 141304224653533)) (node (node (lf 18143619751945) (lf 138553766936676) (lf 18143619751945) (lf 18143619751945)) (lf 105016045559963) (lf 6913040483) (lf 3244303)) (node (lf 2214830097) (lf 1613893) (lf 16040960235) (lf 3244363))) (node (node (node (lf 4630814725) (lf 2031623) (lf 4630814725) (lf 4630814725)) (lf 58827831861283) (lf 14698586323) (lf 974899)) (node (node (lf 5436088337) (lf 16644522042) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 1810525) (lf 141304358985967)) (node (lf 32437673631771) (lf 12685107373) (lf 130307497681093) (lf 3391773)) (node (lf 2886000675) (lf 1892551) (lf 62129722662957) (lf 3227993))) (node (node (node (lf 1237127) (lf 131951596797976) (lf 1237127) (lf 1237127)) (lf 90673421238057828838834188) (lf 990910679573217428) (lf 140754200363192)) (node (node (lf 14161207443) (lf 17047249022) (lf 14161207443) (lf 14161207443)) (lf 12617973924) (lf 139103322218701) (lf 141304359002353)) (node (lf 85837127663781805736230924) (lf 8523341855) (lf 1071984270166999238) (lf 3391789)) (node (lf 11342749859) (lf 1679555) (lf 139104396091597) (lf 3211625))) (node (node (node (lf 6198790635083801870468) (lf 139648446742556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 23086178388) (lf 17114816731)) (node (node (lf 10537312389) (lf 15034122324) (lf 10537312389) (lf 10537312389)) (lf 1515689) (lf 140202833862815) (lf 3285391)) (node (lf 4228112407) (lf 8657559585) (lf 132506789404841) (lf 3350935)) (node (lf 56628003282983) (lf 7315496973) (lf 69826438291503) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 11543830572) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 16174948557) (lf 111225898279994892218925104)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 3288719401) (lf 16711884953) (lf 1153060609606910172)) (node (node (lf 84626873552489231146975240) (lf 138553901154406) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1126003273486385306) (lf 15504023779) (lf 3358995)) (node (lf 123705863954585) (lf 11953940561512599404548) (lf 16846282987) (lf 3178833))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 1744981) (lf 811091)) (node (node (lf 11879456905) (lf 14228676692) (lf 11879456905) (lf 11879456905)) (lf 132503030833297) (lf 68725718556749) (lf 140204578693311)) (node (lf 87421711769747) (lf 139100906021037) (lf 1044961022799544484) (lf 3178785)) (node (lf 15235063971) (lf 15638143175) (lf 68726792429645) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 103915728511141) (lf 14967054547) (lf 2056315)) (node (node (lf 46730922074131) (lf 1835215) (lf 46730922074131) (lf 46730922074131)) (lf 12819308711) (lf 121510330736797) (lf 141304358904033)) (node (lf 121506572230797) (lf 12819325087) (lf 1071983720075411622) (lf 3457327)) (node (lf 15369281699) (lf 1925327) (lf 130307497500845) (lf 3211631))) (node (node (node (lf 42334217805837) (lf 13087604776) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 16711885013) (lf 9372081034554964132026)) (node (node (lf 7822122132367603810436) (lf 16644735060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622825) (lf 141302345490653) (lf 3514795)) (node (lf 14966595743) (lf 11806492702015303909408) (lf 136905372803301) (lf 3473729)) (node (lf 11342766243) (lf 15906480325) (lf 132507192090855) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 16175079633) (lf 9445818464107210014896)) (node (node (lf 1695919) (lf 138550008840236) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 6107586587) (lf 1153060608667254972)) (node (node (lf 84122774184073) (lf 139654083887216) (lf 84122774184073) (lf 84122774184073)) (lf 4094124061) (lf 15504007331) (lf 3277079)) (node (lf 123705863905425) (lf 15369674949) (lf 1941613) (lf 3342673))) (node (node (node (lf 11074183301) (lf 102264782405656) (lf 11074183301) (lf 11074183301)) (lf 129205167022243) (lf 51132995510293) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026295952) (lf 139103322218715) (lf 1153061708313116862)) (node (lf 120409073885339) (lf 16980091037) (lf 61029942616135) (lf 3309863)) (node (lf 1351717) (lf 15638077577) (lf 132507057873125) (lf 3424613))) (node (node (node (lf 92918464454789) (lf 13892812828) (lf 92918464454789) (lf 92918464454789)) (lf 6936768500368374268044) (lf 14161600663) (lf 8389615675)) (node (node (lf 10268876947) (lf 16107044943) (lf 10268876947) (lf 10268876947)) (lf 104465954029718) (lf 9298154428528259072156) (lf 141303956250849)) (node (lf 8117414157133615939724) (lf 1144019321196232862) (lf 62129454243881) (lf 3326265)) (node (lf 15369314469) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 3441009))) (node (node (node (lf 112709673787525) (lf 15033761832) (lf 112709673787525) (lf 112709673787525)) (lf 91277957943850287122169894) (lf 15101272217) (lf 14020102025499227422780)) (node (node (lf 10268893331) (lf 15436873830) (lf 10268893331) (lf 10268893331)) (lf 16711622809) (lf 141302345375905) (lf 3227913)) (node (lf 12819095703) (lf 565315) (lf 15638241449) (lf 3178821)) (node (lf 15503515811) (lf 8707854109071898083468) (lf 132507192058031) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 1728595) (lf 9445818463007429755056)) (node (node (lf 3288473613) (lf 15033909306) (lf 3288473613) (lf 3288473613)) (lf 7583703081) (lf 14832853147) (lf 115457138711704186634616894)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 13134568226422340206628) (lf 3490073)) (node (lf 1008894837821472912) (lf 125908377182341) (lf 59930565189677) (lf 3473749))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 59926672416805) (lf 12544200348022960848916) (lf 8523800679)) (node (node (lf 10134659219) (lf 2031811) (lf 10134659219) (lf 10134659219)) (lf 12685090965) (lf 139103053766813) (lf 8658083965)) (node (lf 981886983952621714) (lf 4228341807) (lf 108203214755541699262988326) (lf 3522857)) (node (lf 24741763391493) (lf 1044953874766020744) (lf 139104127639725) (lf 3408231))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 8707709974640019669132) (lf 118761350283414) (lf 16980599019)) (node (node (lf 14295408787) (lf 16912449615) (lf 14295408787) (lf 14295408787)) (lf 12752044182) (lf 15101321435) (lf 3187075)) (node (lf 4228128799) (lf 4228325409) (lf 15638257893) (lf 3506491)) (node (lf 15369281669) (lf 7315529805) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 112711552966797) (lf 16644374568) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 15101272277) (lf 141304224768221)) (node (node (lf 10671546515) (lf 17047486590) (lf 10671546515) (lf 10671546515)) (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 3244301)) (node (lf 18144022470681) (lf 1614019) (lf 16712016041) (lf 3227975)) (node (lf 22542605918217) (lf 909391) (lf 9372026984762365821102) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582280) (lf 1712209) (lf 111225898279995991999184944)) (node (node (lf 1187975) (lf 13892943916) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 16711950553) (lf 141304224653501)) (node (node (lf 48930482233365) (lf 139653278580836) (lf 48930482233365) (lf 48930482233365)) (lf 855787295844155546) (lf 7181475939) (lf 3260687)) (node (lf 2214797329) (lf 55531042086981) (lf 15906726115) (lf 3260747))) (node (node (node (lf 78582687194285503361908741) (lf 2031751) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736874783114616866) (lf 14295916691) (lf 1007715)) (node (node (lf 10805715085) (lf 138550948364346) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 68725718605909) (lf 141304358887615)) (node (lf 32437539397651) (lf 12685107357) (lf 128108474179749) (lf 3440925)) (node (lf 87650737709102135901454371) (lf 14027382981) (lf 68727060930637) (lf 3359067))) (node (node (node (lf 1368199) (lf 16644243480) (lf 1368199) (lf 1368199)) (lf 90673421238059478307602444) (lf 972894631594852500) (lf 140754200232120)) (node (node (lf 945840594210685075) (lf 14227767375) (lf 945840594210685075) (lf 945840594210685075)) (lf 12617973908) (lf 123709890863261) (lf 141304359002337)) (node (lf 88521223397525) (lf 69823216705567) (lf 1071984270166999206) (lf 3440941)) (node (lf 125905424130211) (lf 1794253) (lf 132507057627309) (lf 3359083))) (node (node (node (lf 1155085) (lf 94569274638376) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 23086178328) (lf 17114816699)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (lf 1515673) (lf 17114587355) (lf 3326211)) (node (lf 6375596055) (lf 4094107697) (lf 16712016103) (lf 3375425)) (node (lf 56628003266595) (lf 14832771277) (lf 110620845065368920025317422) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 12483354682) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 14027432081) (lf 132507192107241)) (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 7583703087) (lf 1794139) (lf 1153060609606910140)) (node (node (lf 84628054144109948558278664) (lf 139653412798566) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1126004372998013082) (lf 15772459235) (lf 3424531)) (node (lf 88521223381137) (lf 14295867589) (lf 16040943787) (lf 3211601))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 51133264076883) (lf 811059)) (node (node (lf 11879587985) (lf 1835075) (lf 11879587985) (lf 11879587985)) (lf 132503030800529) (lf 68725718556701) (lf 1153061709118554334)) (node (lf 102815008792731) (lf 139100906021021) (lf 1062975421309026468) (lf 3359011)) (node (lf 11476983971) (lf 14564253833) (lf 68726792429613) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 94568469331996) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577765) (lf 14564352151) (lf 8523849851)) (node (node (lf 15944596496389) (lf 15302516836) (lf 15944596496389) (lf 15944596496389)) (lf 12819308695) (lf 139103053717661) (lf 141304224751857)) (node (lf 121508719730843) (lf 17114325179) (lf 1908841) (lf 3522863)) (node (lf 11611218085) (lf 1794243) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 9887797112474236461060) (lf 11274936360) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 14564368537) (lf 2072701)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 16711622809) (lf 141302345490593) (lf 3547567)) (node (lf 10671579287) (lf 11806492702015303843872) (lf 16175145189) (lf 3506497)) (node (lf 11745435815) (lf 13758931085) (lf 140203907735787) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 1835015) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 15101206673) (lf 8892402629997261095088)) (node (node (lf 927837191354318982) (lf 139649520484396) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 88520954912905) (lf 16913465468) (lf 88520954912905) (lf 88520954912905)) (lf 8389107771) (lf 15772442787) (lf 3375385)) (node (lf 725166411895472272) (lf 14295801989) (lf 62129722712165) (lf 3375445))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 1053937981860438178) (lf 12544200349672429731908) (lf 2056403)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 123709890977949) (lf 1148555359906676926)) (node (lf 837756402579759250) (lf 139100905906333) (lf 108203214782563847118798918) (lf 3326247)) (node (lf 24741763391523) (lf 1044953874766020804) (lf 139104396091627) (lf 3457381))) (node (node (node (lf 9731907717) (lf 116558702215196) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488486564) (lf 14966907031) (lf 8523833435)) (node (node (lf 117108257235091) (lf 16107823216) (lf 117108257235091) (lf 117108257235091)) (lf 12752191654) (lf 1826911) (lf 1157564759124345056)) (node (lf 8117414155484147122316) (lf 4228358201) (lf 62129454227497) (lf 3359035)) (node (lf 125905424130181) (lf 1679437) (lf 1957999) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 2040025) (lf 14020088513050138345532)) (node (node (lf 10671562903) (lf 16107962480) (lf 10671562903) (lf 10671562903)) (lf 136901614182553) (lf 9445746397716005191888) (lf 3326217)) (node (lf 14966579351) (lf 581699) (lf 16712081641) (lf 3227973)) (node (lf 15503581351) (lf 663631) (lf 140203907735727) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 6107603027) (lf 1007735)) (node (node (lf 5435957261) (lf 125356808634426) (lf 5435957261) (lf 5435957261)) (lf 7583703057) (lf 14967070875) (lf 115457138711704186097745982)) (node (lf 7969822190145161576584) (lf 8389107757) (lf 13134550210374361710628) (lf 3522841)) (node (lf 1008894837687255184) (lf 8412670172895966150788) (lf 68726792478765) (lf 3490133))) (node (node (node (lf 319495) (lf 15033630744) (lf 319495) (lf 319495)) (lf 59926672416781) (lf 12544200349672429617172) (lf 141303956185305)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 12416491669) (lf 123709890928845) (lf 8658083953)) (node (lf 1286173) (lf 4228341791) (lf 108203214782563297027211302) (lf 3195179)) (node (lf 55528357437477) (lf 1044953874766004360) (lf 139104396091621) (lf 3424615))) (node (node (node (lf 10268844169) (lf 131951865233436) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488437388) (lf 122060287819926) (lf 16980599003)) (node (node (lf 10537345173) (lf 16913129596) (lf 10537345173) (lf 10537345173)) (lf 1515577) (lf 140202833862875) (lf 3195139)) (node (lf 2080595991) (lf 8657559609) (lf 128108608659625) (lf 3522875)) (node (lf 8412490009117514285188) (lf 5436448781) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 918820095555379332) (lf 138549740404776) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 136904298930389) (lf 141304224768189)) (node (node (lf 1237139) (lf 126459138850916) (lf 1237139) (lf 1237139)) (lf 94905178124558541550600218) (lf 9445746397715736690848) (lf 3326221)) (node (lf 2214846493) (lf 1630403) (lf 1925227) (lf 3342663)) (node (lf 26940786663433) (lf 1712335) (lf 9372022478413690945710) (lf 3473791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a48ec3950885 0x6ac11b83d187a2 0x15940f88214923f 0x64c0c580969243) (w 0x1c043f287508317 0x248e32a86728ea3 0x1a32492c3d309a9 0x1f843c249278982)) (q (w 0x24a600183c10dc2 0x24ae25a84c507a9 0x1da4496c7ed0f31 0x1dc63778770925f) (w 0x1b82498c7d90f6d 0x1bf4370c0030dc6 0x5140a18071024e 0x1b7c3f387028dc7))) (q (q (w 0x49437ec003010a 0x5140a1806b024e 0x24d63f1876a9267 0x77a49bc1ad0a31) (w 0x1eea49cc0070022 0xbcc32247bb8ff2 0x24f617486449277 0x1faa49fc41b09f9)) (q (w 0x25063b487eb8fda 0xdb24a1c7ed0ed1 0x6ac11c49459282 0x24ea4a3c25f04b6) (w 0x1bb43cf49498af2 0x24be49784389297 0x25362e181db0a55 0x1ba604286e90e15)))) (q (q (q (w 0x3a4165470b8efe 0x1c043f286f0929f 0x18ca378c08500a6 0x65404b49518fba) (w 0x2556257867492a7 0x35e06b84270889 0x1f744abc7f90fd1 0x1c623eec6330cea)) (q (w 0x108c22c49598fda 0x25763fc876692b7 0x17f24afc4250c75 0x15242a58513050e) (w 0x116a4b0c1f105ae 0x60c1b949638846 0x259e2ee860692cb 0x25a6286855f0a8d))) (q (q (w 0x1fda4b5c6610c75 0x1f8c3df496d8ff2 0x1fde4ae87f68f7f 0x1f424aec0dd058d) (w 0x1fac3e9496f92da 0x25ce211845c92e3 0x25d617a84850c91 0x149e31f8527088d)) (q (w 0x11124bbc94106e5 0xe1422349798986 0x25f63b8837292f7 0x1c0c4bfc7e70f05) (w 0x191a4c0c0850782 0x1444296498388da 0x261e3fb836e930b 0x23b24c4c2e90c8d))))) (q (q (q (q (w 0x262e47288f10d96 0x226644c880f002d 0x1d1c3dac7e30f69 0x263e21380c6931b) (w 0x264640a88c9012d 0x1c92456c8ad002d 0xe4429749939286 0x1cfe3f3873e932b)) (q (w 0x1eca4cbc5730c91 0x35416349439286 0x266e06e898e9333 0x148a3a2c7ed0e89) (w 0x26362d78247131a 0x1eca4cec1c50589 0x267e3e987b38fda 0x1d263f887d90e91))) (q (q (w 0x25a395c6ef0e55 0x268e13d89a182d6 0xb6a4d2c7b10fe5 0xe5429649a783da) (w 0x26ae3ec87f09353 0x1d2612387490ce5 0x26b632785af0ce5 0xc3a4d7c3a508b9)) (q (w 0x196c34649b18cce 0x26d619982c49367 0x85a4dbc35305b1 0x65a4dcc1cf0556) (w 0x5b627b850102da 0x185a4ddc5bf0a55 0x1fb439249bd8b2a 0x26fe0e489b48e4b)))) (q (q (q (w 0xccc4e0c1c90595 0x271614080969387 0x95a4e3c48d0c95 0x7bc04b49c9845e) (w 0x27364b687e89397 0x122428049cf8d3a 0x197c1ea49d1882a 0x11124eac65d13a7)) (q (w 0x15dc32149d78c72 0x276e1a782d893b3 0x27124eec2a3012d 0x2716185830d02d6) (w 0x277e33086671235 0x278626784230889 0x116a4f1c22f0619 0x138435949e58c6e))) (q (q (w 0x1ca24f4c6c713cf 0xd2c18446ed8dda 0x27ae192830a8e53 0x14aa4f6c7830781) (w 0x129c21e49ef8a22 0xe5429449f1883e 0x1ca6116872893e7 0x25c097834d0615)) (q (w 0x18ac33a47298e52 0x1e6e3f1879a93eb 0x196417d49f78fde 0x1a8430f869e93f3) (w 0x664044819e8d3f 0x16dc2e289d28333 0xc220cfc6950d22 0x16142fe82870506)))))) (q (q (q (q (q (w 0x1a860b881368bfb 0xf024e9c64f0ce5 0x1dd24fdc6dd0f02 0xe361c687810fca) (w 0x1e06057827d012d 0x110a4fec3a508bd 0xa9c04b49ff871e 0x255e4ab87569403)) (q (w 0x280e26e842908b1 0x14b2502c4dd09ed 0x281e28683950aba 0xd2438387cf0ec1) (w 0x1e342044a09810a 0x1b7604287010dba 0x282e052820304de 0x283605f849d0271))) (q (q (w 0x67c34783eb13a9 0x19ac0b78138833f 0x19ca4eac309060e 0xdaa507c51d0c4e) (w 0x284e3398a119282 0x19ca50ac55f0421 0x15742a449cf939e 0xb6a50bc50d074a)) (q (w 0x6344a94a1981f6 0x19dc313851c831b 0x286e49a871a92a7 0x3bc19d811106d2) (w 0x1a3250ec2db05ae 0x24ae31a850f1256 0x97a50fc16f0279 0x78429e4a2180fa)))) (q (q (q (w 0xf0437287869447 0x1e1e189836a8dcb 0xb5a512c1bd0411 0x15ec30e4a2783da) (w 0xbbc24586469453 0x28b62b986429457 0xb62517c47b0c8d 0x169428e4a3181f6)) (q (w 0x30c50f4a338a0a 0x28d62468648943f 0x3ec22e4a378afa 0x28ee3d987389473) (w 0xdb23ccc9590f31 0x1e141e049598306 0x256618a89588f0b 0x1cea51ec0ff05b5))) (q (q (w 0x1b4447e4935926a 0x29063678948947f 0x1cea521c1db0595 0x24d4104473b8fc6) (w 0x291e17282c4948b 0xb5a524c333039e 0x29361728a4b83e2 0x15f4527c4770c91)) (q (w 0x2464529c2f314a3 0x1e343f2870094ab 0x78416b4a57810a 0x1b444c44a598676) (w 0x246423b88fd14b7 0xcec5184a5d8cb6 0x2986243864694bf 0x2622531c6d11231))))) (q (q (q (q (w 0xba41624a65890e 0x29a607482c694cf 0x212535c0e3058d 0x1bbc38f47038e06) (w 0x1c6e3f1871a8ddf 0x1c7238fc5a10ce5 0x26ac3db471d934a 0x1d463a880848f6f)) (q (w 0x26ae33989710c19 0x10e2536c1e30a79 0x29be33b89f793ee 0x10e2538c6310871) (w 0x121c3254a738c52 0xc9c1624a758aee 0x116c1d7846094ef 0xb6414289a0875f))) (q (q (w 0x11f422549a185b6 0x12e42514a798986 0x108c235844494f7 0x29fe17482d894fb) (w 0x192432385770dad 0x2a0e19282ca9503 0xf02542c2f30c91 0xfcc03f478b8f16)) (q (w 0x2a2617982c2950f 0x2ac014811700c9 0x117c21484ea822f 0x145431d4a8b88ba) (w 0x1bd63f086f4951b 0x8523bbc7e10eed 0x2a3e157821580c2 0x2a460e1822f04a9)))) (q (q (q (w 0x17fa549c58f046d 0x25a54ac50d0a1e 0x15bc294480f901e 0x2a662868544952f) (w 0x2a6e2d785a91201 0x1e7e3cf89a50cf1 0x269620283ff0c35 0x47a1e4c3c91249)) (q (w 0xd4c04b492581f6 0x7c42fd4a9d86a2 0x1acc202858d05ae 0xdfc1db458d8d6a) (w 0xe141db4a9f86fa 0xfc42c283d49543 0x2a82551c61b0c3a 0x3dc4e54aa18742))) (q (q (w 0x152a4e5c2d905ae 0x1162552c4050802 0x27943594aa7874a 0xe7a4f2c4e108e2) (w 0x2a7c551439f86fa 0x2a8e327869c953f 0x127624d849d0615 0xf02383c7cf0e0d)) (q (w 0xf2c26a438d871a 0x193c33a44d58786 0x3e4271845e9553 0x9641f885d081f3) (w 0x1c043f2872c8ba3 0x1d5c17d472d810a 0x1862555c7f90432 0xc221f3c3e707e2))))))) (q (q (q (q (q (q (w 0xcac556c6690462 0x203e44d880e955f 0xb56022804705a9 0x1b82558c0fb08bd) (w 0x27dc33a4ab38032 0x2ade27086b6956b 0x2ae6022804705b9 0x126e24d84990d65)) (q (w 0x1f3255dc10105b1 0xf042f387830fce 0x1e0e20b84f88bcf 0xc2255ec6690611) (w 0xa9404b4abf845e 0x1fe44a842a5855a 0x2b0623884f692a3 0x2b162708ac3882a))) (q (q (w 0x268a563c0ff05b1 0x1fe43ab49a3815e 0x1d7e3b9875e8eaf 0x83a564c4f91199) (w 0x1b7c0014acb80aa 0xf044bf87a88dbf 0x199c35b47a989b2 0x1c1e383808492ff)) (q (w 0x14e2566c3a50a89 0x2b22567c5dd0a0a 0x2832564c40307fe 0x10c08b4a0d8296) (w 0x2a4e1418a92822f 0x14622ffc4050bfd 0xe0c49b45198706 0x13ae20184ea926f)))) (q (q (q (w 0x7e22fdc4050bf5 0x10c03241f9808e 0x1e06202878080cb 0x25fa53ac6d514e9) (w 0x101454a497f869e 0x3ce01e80f2952b 0x102226dc3fb09b5 0x1041d1440987ee)) (q (w 0x14601d80508083 0xe2a029c03b00a5 0xfec26c438b86ea 0xfee1fe85ea8747) (w 0x7a226cc3fd0bd1 0xfc0f541e9807e 0x17a62128a7a83d7 0x24aa2f5c57b151d))) (q (q (w 0xec378492b8706 0x17f620285fc8de3 0x179a0cfc37d033d 0x269454f45e787fa) (w 0x272e17589ca934b 0x24ca4b0c2e512c1 0xfdc50543198632 0xe37380029267)) (q (w 0x212013c6eb004d 0x1c0404246e78e0a 0x21638480848dd7 0x2ea380c7110175) (w 0x1c3405d47058e1e 0x69e39781a68177 0x9d2384c74d04e9 0x1e241e042758e9e))))) (q (q (q (q (w 0x125e3d384968783 0x160a386c7c90b05 0x1f7c31945838f8e 0x2ee3fc80ba8c67) (w 0x125a0d3c7f9034d 0x1fe42c144978ff2 0x1c3e3ec87c08b07 0x1c22388c7d90fad)) (q (w 0x1f6438647098fb2 0x1c063d887008e1b 0x9a397c7ed0eb1 0x1fb431940278fda) (w 0x1c163f187048c67 0x1cf23a5c7730e95 0x1dcc13a473d8ee6 0x1d363f2877884eb))) (q (q (w 0x1baa3a7c7e50f95 0x1f9c37d46eb8fca 0x1b7e3f386de8df7 0x1df23acc7e713d9) (w 0x1f8438947738fc2 0x1cce3f087328e27 0x1e923a9c7e10ea5 0x1f3c3c947798fc2)) (q (w 0x2163d680848efb 0x1bda1e0c7ad0781 0x1d9437f46f78eca 0x1cde3b287368dff) (w 0x1d523a1c7650e85 0x1d943b147558eca 0xe3b280028ec7 0x5a1c1c383002d)))) (q (q (q (w 0xf1400b437d86fa 0xe061c08016878b 0x5a1bfc37f002d 0x22ac00b43cf879e) (w 0x1e2644280168ecb 0x5a3c9c86d002d 0x22cc00b47a5918a 0x1eb642980168f4f)) (q (w 0x5a3d8c8b5002d 0x20dc00b47c1917a 0x1f2646080168f8f 0x5a3e5c8b1002d) (w 0x4c1ea40179172 0x2e00583d48027 0xf5200ac01507a9 0xddc02043d59022))) (q (q (w 0x204c3b2404187f2 0xdfe024837e87f3 0x17a21eac81307a9 0x20343c445e98cbe) (w 0x1e2640587928ecb 0x1e9a3c9c82d0f49 0x201c3d647a59036 0x1eb640f87b08f4f)) (q (w 0x1f023d8c8151159 0x20143e347c1904e 0x1f2641487c88f8f 0x5a3e5c8190f95) (w 0xcac39440179046 0x1f3e0ae89328e53 0x111a019c03300fd 0x19443c2407f8c6e)))))) (q (q (q (q (q (w 0x19e433984ab0962 0x21dc2d0887a8faf 0xd3c33383088fb3 0x4bc1a683068fbf) (w 0x102c25f83f4825f 0xd3c4d847e1871e 0x1f96287863a8fc7 0x523f3c66b0945)) (q (w 0x18723f6c22f157a 0x26023fcc41b0d9a 0x1402402c28f0b32 0x1bf2403c41b0d9a) (w 0x1bf645788cb102e 0x28ca405c6370889 0xa54306480d837e 0x5400987c09023))) (q (q (w 0x20663d583a2902b 0x206e00a80130f4d 0x207e00a80131131 0x197432f85cf1029) (w 0x1a6a411c6910d2a 0xa443c3482992da 0xbf439787688f0f 0x1cbe148831306d6)) (q (w 0x5543a28067048d 0x1cbc1b581230ed2 0x222a41bc2910626 0x18e422c48538f0e) (w 0x22161d2854510db 0x22ae36785610c89 0x197432f85cf0015 0x117a456c6910d2a)))) (q (q (q (w 0x36416348b18742 0x26fc45ac7cb1167 0x72416248b9866e 0x39406c87c0917b) (w 0x26fc19982c71183 0x24ce2108438918b 0xa4e1498069048d 0x1ec40a81330f81)) (q (w 0x236c4e1815902a6 0x2302099c5cf0b7a 0x236c1658a21002a 0x270e2a78acc9363) (w 0x208e46d88ad1045 0x207a40ac00b1029 0x6b431d481f8016 0x27b623b8a2c915b))) (q (q (w 0x282e31e85dd0d35 0x11dc516c5670c91 0x29ee368883e9467 0xba4547c4770c8d) (w 0x2b4620384fc953f 0x282a53dca7b153d 0xd043fbc36b0fee 0xba45194ad38cb2)) (q (w 0x22e407282c695ab 0xc4445cc85905d2 0x1b44429836b12b2 0x1964505485385c2) (w 0x25b447a88fd15af 0x1b0c36888530ece 0xd0447e4853853a 0x2b5436186d110a6))))) (q (q (q (q (w 0x2b66174864890a7 0x29ea56dc28503f1 0x13ac22c485390a6 0x267c30344eb8202) (w 0xa140d481f8933f 0x24d41014add85b6 0x214c44e493586e2 0x78450e48538da2)) (q (w 0x1b3c42988f6943b 0x60c42c48538da2 0x2b862c285fa95bf 0x2a7a571c1bf0a39) (w 0x27ec3c6485390a6 0xd0c1a286e695cb 0x1d9c4b6869e95cf 0x13ae275845c95d3))) (q (q (w 0x234a40dc00b1035 0x3c43804aeb8a9a 0x3bc16e4701824e 0x49c36f4aed83c2) (w 0x2bc619a869095df 0x3b2579c34112b1 0x44044813d02aa 0x97c13b8239056a)) (q (w 0x205401b83ef04ba 0x18d432e865f0a5e 0x76c2e582cb0d26 0x23e213bc8db0666) (w 0x2bde48c8af58d8e 0x2be617087870682 0x242c57dcad315ed 0x2054214863b0a1a)))) (q (q (q (w 0x236c33d85c90b72 0x2bf614e831305c2 0x197c29483911029 0x2bf434986350cba) (w 0x10ac3e04afd91b6 0x2bfe31d81dd039a 0xb8457d4b018a56 0x2c0257dc29d0626)) (q (w 0x1a1c57d890b0a1a 0x242a33fcafd0cfe 0x2bec485468795a6 0x1a4a33fc67f0aba) (w 0x224a57dc65d0b72 0x211c45282770cfe 0x12840aa42778c02 0x7d40d9863b0496))) (q (q (w 0x205415f88c10a2a 0x1a4c2de85cf0266 0x4ce462833311b6 0x4f40fa817105b9) (w 0x55446080d9143e 0x197c40a807d02b2 0xccc46d81330cba 0x92e4b786068267)) (q (w 0x12861a085dd15ae 0xa74349859515ee 0x240c48583330aae 0x24404482b48cff) (w 0x36409e89b10123 0x1f40ac8155057e 0x197432f867b102a 0x2316462833311b6)))))))) (q (q (q (q (q (q (q (w 0x9dc45281330cfd 0xbea099c601118a 0x1d0c00182270572 0x6e40e083870f16) (w 0x18ec281851d0a36 0x19642ed85e10852 0x23e436389190682 0x173c3038815091e)) (q (w 0x22ec34985950b7a 0x155c46d88d9104a 0x1ecc3b387570476 0xdcc3b687110ed2) (w 0xa7417083150306 0x23161d285488cff 0x95c12e80a90569 0x7d41018239036a))) (q (q (w 0x1162054c1e103ee 0x175c34f84d708e2 0x1a1c05483a50a9a 0x297433d86d90682) (w 0x18d431b865b0cba 0x1dac4b6873b0cfe 0xc540c183730ece 0x23b4199813310c2)) (q (w 0x180442382e1114a 0x9dc4818557053a 0x1bc06587008153 0x1cd437d86df010a) (w 0x14141c481eb0e62 0x87410d862f0c5a 0x80c30683df013e 0x91c120851d0a46)))) (q (q (q (w 0x1d143d9873b0e22 0x1da43b5876d0ede 0xc4c57c85a5037e 0x240c2ab80a91126) (w 0x23b445d829d04ee 0xb8445288d9104a 0x101c1fa409f908e 0x23e2054c067070a)) (q (w 0x27e04f89110da6 0x32e1c8855d0a51 0x1434099c4290c75 0xad627386ae84ef) (w 0x2b4c30389190bae 0x205413b890b0aaa 0x165446d85c90b72 0xdcc3b687110d1a))) (q (q (w 0x1a44188818305c2 0x12a43ac4277853a 0x14140f583190e62 0x9c4036821d043e) (w 0x91c120851d0406 0x155c0df86070526 0x1cec38882771206 0x1db439287450f66)) (q (w 0x3441b987690ed6 0x2184170829d0306 0xccc19a85951126 0x22ec348868d0622) (w 0x2182138c8d9104a 0x20dc397873115de 0x86c011862f03d6 0x148c28e8203043a))))) (q (q (q (q (w 0x1ecc39d82470482 0x1e1c3b4876b0e8a 0xb841a083130942 0x155c14a88251176) (w 0x17244498903037e 0x193434a88230b2a 0x236c32f881514ba 0x229404f82710cba)) (q (w 0xfd213bc8ed108e 0x2a42914319870a 0x16940df860d048e 0x1c4406589030aae) (w 0x1da43b687450f66 0xd0456989591216 0x224c43082e1053a 0xc4419983350d02))) (q (q (w 0x197c52e881504ee 0x23b413886350cba 0x27c45288db108e 0x171432f88148153) (w 0x236c34a86910b6e 0x1ba407881108197 0x14043c584630006 0x87410d821f082a)) (q (w 0xa4c47c806d00d6 0x6fc24782470482 0x16dc2e28903102a 0x22ec34685950b7e) (w 0xc4446d88d9104a 0x2a5a001c0d10196 0x24fc47c40f18722 0x17d4158869f09ae)))) (q (q (q (w 0x184c30e890b0bae 0x231210fc54f0aa6 0x13f447c42718ac6 0x242c31e869d09ae) (w 0x87c10181e104e2 0x10340788903037e 0x297434088150682 0x18d4326865d0cbe)) (q (w 0x1d1438d873b0006 0x1d9c3b4876b12da 0xb84148818306e6 0xccc19a889310c2) (w 0x2a448880cb0622 0x236c42388ed013e 0xd1c34e4003914a 0x176c2cb8606813f))) (q (q (w 0x177431e86988153 0xe4298002843f 0x293a138c73303d5 0x3643e442778ae6) (w 0x225443181d90392 0xc4c18a8a67058e 0x28b21a3c2e90622 0x2b4c4868391890e)) (q (w 0x212436b82e1068e 0xa7434b82e90c02 0x123e36588fa881b 0x812206c40d1236) (w 0x3b416444a19476 0x191c24388fa8953 0x103645382e9081a 0x244c1748a7511f5)))))) (q (q (q (q (q (w 0xe0018917081a 0x21d2206c34115ad 0xb0a2cbca9f0da2 0x165c43e45f583b2) (w 0x27a001c00310fe 0x10e204fc65902ce 0xdb20b3c41f0922 0x5a248c181067e)) (q (w 0x1c1c40c459781b2 0xe041c1863a8cf7 0xccc19a884e8cff 0xf6c1ec843e8d03) (w 0xfdc1fe860a87b7 0x1a661a087868d0f 0x1c0644581db11e5 0x1cbe06c80e50f8d))) (q (q (w 0x1dbe101801d040d 0x44a40cc1a303d5 0x226241bc04f030e 0x1472429c0d901ca) (w 0x105427e48998372 0x25be20884fc918b 0x15324d8c5bf0d19 0xe142974a2d874a)) (q (w 0x293e52e86909477 0x1ba54bc2b90dc1 0x6f61208243037a 0x81a576caed040d) (w 0x81a577c04f03d6 0x82257bc2090346 0x1b9a57cc04d0382 0x1345124afd830e)))) (q (q (q (w 0x14342ae852a944b 0x142628488989603 0x226625685a70ce1 0x216406c80e50f95) (w 0x23cc36689069607 0x15bc2954b059202 0x2164198888a960f 0x217c19888909613)) (q (w 0xa6c0c383729617 0x208445b8980961b 0x20ac4618980961f 0x2a5e54b82fa9623) (w 0x2c4e3ac878f0811 0x151e28a81f50a8d 0x1cfc3814b158ac6 0xa341a1836a962f))) (q (q (w 0x17bc33186ae9633 0x2c7613385e69637 0x2c7e32a831b12a9 0x18ce15c84210c65) (w 0x2c8607280d90f61 0x2b8a591c07702b1 0x76c5804b258a0e 0x217406c87ac964f)) (q (w 0x1fbc3cd84368f5b 0x1fbc3cd843e886f 0x2cae03689809653 0x165a596c9770ce9) (w 0x299c16381d90392 0x5f40a1459785d2 0xa744b2417d824a 0x2cbe17482c892cb))))) (q (q (q (q (w 0x2cc607f842b135d 0x1eb642e80e50f59 0x2cce42788b30ec9 0x2cd60ed81dd039a) (w 0x15cc59bc48715b1 0x16a414a89aa9673 0x129c21b86749677 0x7245814437883e)) (q (w 0x2c244458a67058e 0x14444a64b3d85d2 0x2d062398642967f 0x2c7a5a1c5af15c5) (w 0x2ca606884af1652 0x2d160ed833114cd 0x181633989710c09 0x2d1e49887f10ce5))) (q (q (w 0x2c825a4cb430b5e 0xcc41638a670392 0x7244294b2185d2 0x220c42882c5058e) (w 0x2146188831f0642 0x274c429c9710c0d 0x25de4bb86789107 0x256a5a5c639088d)) (q (w 0x2d2c2964b4d89c2 0xb9c16d4b4b872a 0x16762ce8b24969f 0x2c9602680cf0225) (w 0x29fa5a8c415077d 0x1c2c0204add95ba 0x7f430185388e17 0x180e282851f0a36)))) (q (q (q (w 0x14e429b81e50e15 0x1c437d87028e17 0x2d4e0a1814502c2 0xdc25aaca6511f5) (w 0x1eec3b5853914b2 0x177414e87170e36 0x1c3c3b64a598c7a 0xcec0f083710a72)) (q (w 0xee25abca7f05b6 0xe842038603070a 0x1ecc38885370c16 0x1d9c3b4876d0f76) (w 0x3b2301c04b0a0a 0xc4453382c7006a 0x43407f860312ca 0x40c52c8b5701de))) (q (q (w 0x18f4068842d027e 0x60c14e85050bba 0x15cc486890505c2 0x18fc365891b0ace) (w 0x153c5aa86b90c82 0x180e2bb891311f6 0x29660e783250589 0x180e301857d10fd)) (q (w 0x8da500c2af1401 0x4c41854b55835e 0x2d5613f8b5496af 0x14f436f877b0081) (w 0x29625acc6230842 0x25043394b5b85e6 0xa642d4836f16bb 0x12bc4fb8b1e96bf))))))) (q (q (q (q (q (q (w 0x15f454249f781a2 0x214618b885096c3 0x26c24ddc5711375 0x29141b949b194ba) (w 0x2d8e17482c6948b 0x191a5b2c6c30c8d 0x2d9e17482c70d12 0x29fa5b4c483088d)) (q (w 0x18d42944b6b95b6 0x67e2df868f033e 0x26225b6c4830c91 0x11fc3234b6f8906) (w 0x2dce235891c96e3 0x60c21c87990221 0x2dd63688a608f33 0x19743474b7785d2))) (q (q (w 0x2dee2d2860696f3 0x24f25bec5690c89 0x12e42224b7f8aee 0x2e0e289863a9703) (w 0x1ba5c2c4230885 0x26d25c3c6eb0df2 0x5e455d4b89839e 0x14da22fc45f1516)) (q (w 0x2272545ca0b0c4e 0xc7c1b54b8b96ee 0x2e3e1748850971b 0x1b2c45485dd1105) (w 0x153c5c782e914c2 0x2d025c7c29d0d82 0xbd451a4b918aee 0x2e4e36a889c946b)))) (q (q (q (w 0x227c43485a1171d 0xe442b9857d1142 0xb22450cb8b114e 0x2b3a5c7c0e303b6) (w 0x2e4c4514acf8aa2 0x1a5c45086d69727 0x19063208b8b0c02 0x190445486cb1139)) (q (w 0x2472320c89d166e 0x19045c948a18846 0x1a9c14383548c83 0x2e2e2b4854a966f) (w 0x2e4e2f085db1301 0x26045cac6510ce5 0x2e52402c28f100a 0x15f45b64b958b32))) (q (q (w 0x2e6624189d8972f 0x28ba5cdc57d1279 0x190454f4b9d85d2 0x2e7e2ad86488c83) (w 0x25225d0c6530ce9 0x1b2432249498d92 0x282c2ee824a8c8b 0x2e9625389809747)) (q (w 0x34e06680d30dbd 0x25e2125c24b0d35 0x1b545a04ba781d2 0x2ea6281851a9683) (w 0xb124bcc42712f1 0x1edc4e94bab8622 0x2ebe2a88ba2975b 0x15f4321c6cb0c85))))) (q (q (q (q (w 0x167c3394bb188e6 0x11b42224bb38ca2 0x25a5dbc423176b 0x186435a841b09ca) (w 0x138436686ae9773 0x2ef6235895a9777 0x2b323a6c74d0f19 0x2eea2f6c5ed0a26)) (q (w 0x98c29c4acd8be6 0x1ccc373426384ce 0xbac07b811e977f 0x12ae2558ba09783) (w 0x2e8607d846f12e5 0x19ca5e1c62d0a35 0x253a5e2c6510b36 0x7341624bc78662))) (q (q (w 0x4ce33281329793 0x2f2e2b583a50a95 0x236c2e285b71029 0x16e42e488148b8b) (w 0x1afc5694bcd91b6 0x206e42a881a95a7 0x248242ac1f11479 0x25c33f8a0100aa)) (q (w 0xa1c31a851512c2 0x114c5c585490d4e 0xb5c022817510aa 0x2df40f88aa505b6) (w 0x1522229c5690c92 0x14340eb81c706fe 0x8440568212838f 0xb6016839e815b)))) (q (q (q (w 0x220c3f4835b1051 0x193c31e85dd13a6 0x1a9e0fa82da8427 0x20a626f86650d65) (w 0x88e3c282230dcd 0x215619483411149 0x14e2490c061042d 0x1eec4b0c5050aa2)) (q (w 0xb0a552c5dd0fd2 0x18f45524b7d8662 0x2a962d0864f0ce2 0x2e2e28285510a39) (w 0x3741be4bcf8b42 0x2f3a5e8c4450886 0x23aa5d6c5a1175a 0xe7a5e9c8ef0d9e))) (q (q (w 0xc7c4d6439f87da 0x23ec36788f697ab 0x2f6616f8a5097af 0xc2a544c1d31511) (w 0x216a5edc6610652 0x2ad25eec7a501b2 0x2e2c4794bdf895e 0x10e25f0c1b503aa)) (q (w 0x1e7e06884af0f3e 0x220a5f1c72b16a5 0x3945444be58b42 0x2fa632a864097cf) (w 0x2ebe32785a1175d 0x16e02d81d7042d 0x1a6a0ebc0fd136d 0x2fae31e83430bca)))))) (q (q (q (q (q (w 0x1ccc29f81a503d1 0x1b9c2cd85e30b06 0x18f43dd864f1302 0x7844b041a58a0a) (w 0xcec3e882d70f76 0x16842a88baf0c0e 0x274a2c1c63d0bba 0x1dc0aa4bed8b52)) (q (w 0x2fc60f882da97df 0x2fce21380bd0891 0xaa402a81d1042d 0x16845a38bce97eb) (w 0x7bc1a882d6968f 0x84405682b297ef 0x11402382da8567 0x146c3db867897f3))) (q (q (w 0x111c2228385094a 0x2fa65f4867297f7 0x2ff60e281d30701 0x24a25ffc4270592) (w 0xc9c5f44c018376 0x3945ee4be98622 0x5d416b4c0390b6 0x4c40ab417585b6)) (q (w 0x3fc2304c058656 0x5c41aa4c078856 0x27364e68ad69813 0xe0a02ac055042d) (w 0x110c2228037017a 0x7bc1a582d69817 0x11841d6845a981b 0x7460e88aca875b)))) (q (q (q (w 0x115e22b84510771 0x2592230c42311d9 0xe145d4496585c2 0x1e4a565c3b70a8a) (w 0x2ea647180150026 0x303e25984bf0029 0x192e2bc86d50c95 0x442608c1df0595)) (q (w 0x1edc33b4c139436 0x30562de868e8f6f 0xb22118c2310619 0x30660708c1783a6) (w 0x7e23ccc4af0f31 0x2c5d44c1b835e 0x4c43c94ba991c6 0xcac0ac815300f6))) (q (q (w 0x195410e8300983b 0x229632088a48603 0x2052019c3ef0065 0x226c40f43ef91b6) (w 0x1cbe06f872e902b 0xd1a2f6c5630bd9 0x1afc2064347862e 0x3c62e080f0881b)) (q (w 0x114a2e0c6d51721 0x15d402d445385da 0x74615481d080b7 0x2c3240fc2e1106d) (w 0x194c21b483785c2 0x165e1988596886f 0x2eba0e3c55f038d 0x1aec5d64b0d8d76))))) (q (q (q (q (w 0xc0615b83009723 0xa4d0cbf91341 0x23545874bad83f6 0x2c464708b10961f) (w 0x2f925d7c6391815 0x1aec4414be58d76 0x2d7e3608b5e9107 0x2ee21fec3fd1725)) (q (w 0x1aec1094b938d9a 0x2d663168b588427 0x2a92402c29f1009 0xc7c5af4aa58d76) (w 0x1e66068879896bf 0x20121bcc37916b1 0x12e434648058d82 0x4d43f34b5994ba))) (q (q (w 0x122c17b864a8fcf 0x7240ec87c88c97 0x62639681889773 0x2b4a396c57716d9) (w 0xf3c3364c0b868e 0xd5260fc67f07a2 0x5d416b81b30502 0x135626a8ac88503)) (q (w 0x2b264758bd313b1 0x1c56383871501e5 0x2af25e9c5b70d1d 0x4d41854abd8b12) (w 0x16d42954c218cd6 0x3096334830c9847 0x1d22613c50f1351 0x30923a4c5af037e)))) (q (q (q (w 0x107421c4c25846a 0x293a615c63b1853 0x17744cf4a4f8992 0x24ce0668932933f) (w 0xcac09a866b13c5 0x23e4366891093c7 0x205a617c919185b 0x19ca618c82b0d96)) (q (w 0x1b2c44b4c338c3e 0xfc43484c359126 0x1b0c32d8c378d1e 0x30ee2d085229873) (w 0x21dc43d855110f1 0x154c2ab8908987b 0x23fc2aa8900987f 0x5261ecc3d187e))) (q (q (w 0x7245e345cd8b9a 0x173c2de8014987f 0x5433487289883 0x3c4f1807d00ee) (w 0x17362dd85cc8e53 0x310e43a829d11ed 0x72e0e585cd04b9 0x240c48885a1122d)) (q (w 0x2a4415489dc8b9b 0x17745f249dd801e 0x9c61388ae69523 0x972622c1c904a9) (w 0xcac11787290392 0x31261778a18988f 0x299a1d5c3ab0a99 0x310448b824f0656))))))))) (q (q (q (q (q (q (q (q (w 0x1ca462289e3188e 0x28b2127c32b045e 0x7240d94a2d8b0a 0x3106117851503ea) (w 0x311e2438567077d 0x155c0e083891875 0x6cc16682c49877 0x8bc19585170392)) (q (w 0x278c00a832b0fda 0x312e0e48a668fdb 0x432626c2df0589 0x2e8c4854c4f9436) (w 0x314648889190c9e 0x3144629c6c11221 0x97453382890b2a 0x72c61e81c904aa))) (q (q (w 0x27743ef824f13c6 0xcac394822f025e 0xa942e3825a84ab 0x8bc3948c448b8f) (w 0x267c5c54c458656 0x1b0435e8914933f 0x242c2ee891898a3 0x258262bc60718ab)) (q (w 0x242c48c89030c7a 0x315c62a87d10f76 0x6cc2ca81e11222 0x31440e4825d14ce) (w 0x2afc31a8c450512 0x171c61e82550676 0x1fb43ef812f13ba 0x8bc39481cb049e)))) (q (q (q (w 0x4be195800f13c6 0xbcc4ce41cb9882 0x2e344a089ac849f 0x303404b4255863e) (w 0x78462445c782ea 0x1b4426486908e53 0x134425e80148fbf 0x27764a089d28fdb)) (q (w 0xfe24bfc97f11c5 0x2a624f1c2db017a 0x260254cc401080a 0x25fc40a4c0d852e) (w 0xf0c20286550c9e 0x20561e583cd0806 0x235e46b85c11199 0x7e4288844f0c75))) (q (q (w 0xba456c8a7f05ae 0x1532227ca99012a 0x7641fc4c4185a6 0xbc12f43f98392) (w 0x21b6436854c988b 0xb1a62ac1db1505 0x6ac1654c578652 0x316e17382c698b3)) (q (w 0x2d2262ec0f505b5 0x235c46d4c5f863e 0x156e2ad8a9891af 0x2baa54cca651199) (w 0x77c5a381a9035a 0x235c2008405119e 0x7e44f14aeb836a 0xd4575855b1792))))) (q (q (q (q (w 0x259e2a7896693c7 0x100c5338c0707f1 0x1b4446643f98802 0x2a62630c8df15d7) (w 0x278c1634aeb95d6 0x2541748a67102a 0x221c57588df063e 0x2a6435c81fb07f2)) (q (w 0x140c2b3854487f3 0x100420288151692 0xfe41888a990d72 0x156c46788d70aae) (w 0x2b2a2a2ca9918c2 0xffc2028567091a 0x20ec2ad88cf0802 0x1fbc3b887b512ca))) (q (q (w 0x168432a86730fea 0xc9440d88df1136 0x151444383310666 0xf0c2ad88cf0aae) (w 0x2a6435c83cb079a 0xffe1fc831111ae 0x100647186cb1199 0xc4414e8a991522)) (q (w 0xffc469855507f2 0x5ec26a454591ae 0x18fc1b78331171e 0x113c41d8771110e) (w 0xb7c17088010b52 0xd045698ad71106 0x238c33683550bba 0x24c1e688cd0d96)))) (q (q (q (w 0x1ae40fd83cb012a 0xfe4188829d1532 0x235c1ff88d30aaa 0x226c2a288cf0cde) (w 0x77421383808127 0xb242938095839a 0x1002227c2f512ea 0x1db438886070bba)) (q (w 0x113a200c6b911ae 0x17744bf444f81c6 0x19e43f887110c0e 0x20ec22788c9095e) (w 0x221c2d4840112ca 0x24c19383251036 0xf0c2028545119e 0x204c1e583cd0806))) (q (q (w 0xc4414e8a990d72 0xffc469855507f2 0x261c56b409391ae 0x2a640498c608787) (w 0xf2e06f8c5a8127 0x7aa08bc1170771 0x24c46d43cd977e 0xfe619089648127)) (q (w 0xf2a1ffc29d06d5 0x169c33c44018662 0x10162418b4a8807 0x21c41728a5111b5) (w 0x16a444140938126 0x1ccc57344d58532 0x151619a83ca8a4f 0x2eba2adc6d10c8d)))))) (q (q (q (q (q (w 0x256c27580450932 0x18e41d2846b135e 0x1d3c3c644998a2a 0x3ce38980f289d7) (w 0x23b443084cf122d 0x242c50b89028c7f 0x1afc4ec89128cdb 0x102c1db47138d72)) (q (w 0x15b45a0474f8726 0xfbc32e8c149027 0x205641184c5096a 0x18842d2855715c5) (w 0x1f9e21487e69047 0x20ee4b982d10a91 0x197e32e865f07dd 0x126624c83a51075))) (q (q (w 0xfba2b4c5691509 0x1112265c4b90996 0x1f0241dc443006e 0x144c28a83ef0e9e) (w 0x2cc41d28a030a92 0x1d3e0f8856b08e2 0x2852438c8151125 0x16f45d44887838e)) (q (w 0x24c0c5489b897a 0x25e04980968317 0x632464c0931389 0x24c495418d8126) (w 0x233e04989a0919b 0x272a152c0930549 0x24c54e48d38126 0x236e04989a291af)))) (q (q (q (w 0x4a00ac0930029 0x24c00540138126 0x237e0498a008017 0x2e4a0cfc093033d) (w 0x24c22f48e38126 0x24ae0498c0e88bf 0x72a097c093025d 0x24c2e341cb8126)) (q (w 0x24e04987ec8b8f 0x123a3f6c42316e5 0x28fc48d448f8d86 0x1b2c479448f891e) (w 0x15f44404973920e 0x25d62fb80968afb 0x235c35986b109d2 0x114024845c89d3))) (q (q (w 0x25fe333863a88bb 0x261e26284b507dd 0x187430980490f01 0x130445049a1876e) (w 0x12e41f748a188e2 0xfba25cc691186e 0x541be49a381e2 0x272e1ea89c58026)) (q (w 0x1f2a1cdc39d0736 0xe76009800b002a 0x2c009837f12b5 0x24ae25f84691256) (w 0x18ea4ecc34f05b9 0xea422449e38a1a 0x16e429743a9888a 0x12f426883ee8893))))) (q (q (q (q (w 0x28061a789e68b73 0x1aba495c4b31255 0x1f0250ac65b0d8e 0x18f44214a17958e) (w 0x15046244a3f9096 0x226c44b4a919742 0x1a4461b868f10ca 0x2a465488b6c9137)) (q (w 0x150662485411471 0x19ca0a0c14105f9 0x17c04b485390a6 0x66e045819a9533) (w 0x234e5fc88d711a5 0x2a7604b88d71575 0xfba2a4c1f50a91 0x8944c04ac7897e))) (q (q (w 0x8c11186e10442 0x1ab422d422187c6 0xe72356c63705b2 0x1a3a565c88b0b7a) (w 0x1b2c47b432d865a 0x2f345804aeb8d92 0xad633282b49683 0x2dce48d863d1219)) (q (w 0xb5a5c7c66716ad 0x1f025c9c7c103ea 0x3dc4db4ba1806a 0x14be2dd852e936f) (w 0x15321e6c03f0799 0x199400a45bb8a2a 0x4c40634baf8cc6 0x374075867e977f)))) (q (q (q (w 0x1584367893c981f 0x278607489e0982b 0xeee01580390775 0x2e0a2a4c5150a91) (w 0x2e841624c618cba 0xa025d0c99d058e 0xb940f88515038a 0x191c2b086d698c7)) (q (w 0x1f02632c2e915b2 0x316a633c1c503a6 0x1f02634c0df0622 0x1b9a635c0d501c2) (w 0x2b9a373c17f030a 0x2c5c1134c6d8536 0x354070867e962f 0xca43308c5b18df))) (q (q (w 0x7e2638c2e717f2 0x31ce16e830904fe 0x31d616e81af0611 0x2a62583c5bf160d) (w 0x31d463940438086 0x28605081889533 0xb5c13fc27f1835 0x19841964c1b8612)) (q (w 0xb6c56d82d8865b 0x31ce25e839c95b7 0x31d647b8c4315a5 0x46263bc0f515b5) (w 0xb2208cc05d031e 0x215448b418f81c2 0x31ee63582c898f3 0x31f60e281d30f95))))))) (q (q (q (q (q (q (w 0x66e0b5819b06a9 0x83c15182a9012d 0x141448141c38386 0x46c05588ce98ff) (w 0x320e07d811d1903 0x6a4642c3290589 0x321e07d8adb05b6 0x322628285531685)) (q (w 0x46c645c0f50f81 0xdca646c1dd039a 0x2c64373836d18da 0x323e192889498db) (w 0x3ec22f86a706fd 0xb9c63880110012 0x320c3538c6a98e3 0xdfa648c2e701f6))) (q (q (w 0x325606a8c9381c2 0x3ec641845f0d4e 0x3ec22f4c9785ce 0x326e14e8ad29933) (w 0x321a64ec29d0b05 0x299a638c2ef18e2 0xecc0904c87966a 0xe040d482d70336)) (q (w 0x112c2228039084e 0x38c5b38c570592 0x15141778bf915b2 0x25840f286ea8767) (w 0x15cc20488f30f1a 0x182c0c2817f07ba 0x1dc4387871106de 0x10345d188010ffe)))) (q (q (q (w 0x205c46588f50bba 0xd0432c829d0a9e 0x31c444e8567062a 0x1ae45eb854510b2) (w 0x11e433786470c92 0x2a0443a88f905de 0x2d9e23c88f905de 0x1a443478abd0b71)) (q (w 0x233c5e04c71865e 0xbac46f82af01ee 0x35407a811c9783 0xa0418181b2993f) (w 0x7b451385110607 0x32644d38c929943 0x327c17580fb1906 0x324e23c8b6705d6))) (q (q (w 0x7145fe837d088d 0x4741648c19008a 0x18c649411d81c6 0x233c08d4b6796ce) (w 0x47260cc0f517fb 0x4761758063193e 0x320c22d80c91851 0x2d9c47e4c2981f6)) (q (w 0x2efe2158bbe96cf 0x4c45ab8637018d 0x32661c4851e9927 0x2e320c4c0a50311) (w 0x22641fe4ca38522 0x25145544ca58c9e 0xc741b549458642 0x15b40cf4ca78522))))) (q (q (q (q (w 0x67e33788f717ae 0x31be3308c6f18ad 0x142654c1d90595 0x1f023b7c2070ede) (w 0x3262655c1cd03ba 0x7643e041c18382 0x22944498a830396 0x272264cc317063e)) (q (w 0x3843c449c98392 0x22c429e4cad81aa 0x32be21481389163 0x8c609882310025) (w 0xb1a658c5671469 0x191a659c0df05ea 0x7243d34cb585ea 0x17d607085f4996f))) (q (q (w 0xa742ee8ae906e1 0x5c60b8813895d3 0x32e6184830d0852 0xb140d681ab0c76) (w 0x32ee330832918de 0x31be65d801118dd 0x229a1ccc3990a61 0xc32298cca30d32)) (q (w 0xb120b8c30902e2 0x31ac163469983aa 0x2a260708a88914f 0xb0a65dc5a51745) (w 0xc441634cbd839e 0x2e062128b80997f 0x19bc47b8bd717a5 0x112628784489983)))) (q (q (q (w 0x1a446608c3718e5 0x26643e54c73865e 0x2a2617b824f1512 0x2a2a660c0d50591) (w 0x2a2e2ee87bb12da 0x1e4a661c4af10b1 0x111a662c0d501c2 0xe541658095812a)) (q (w 0xe5404a8a06998f 0x2df606f8b7c812b 0x332626885cf0d25 0x134a150c7510541) (w 0x1984639449d893a 0x1272269c66f17ae 0xe2a24ec691186e 0x12bc4a247518eee))) (q (q (w 0x1af442c8adf128b 0x30365d98c0c97af 0x1a4a639c6f70f29 0xbcc16345c98b92) (w 0x10640b4819c9997 0xc41dd815702b2 0x2f45b58a3c8063 0x5a65b3883e82af)) (q (w 0x50a1ddc4bd0fcd 0x106618e83731326 0xb9462b80bf1741 0x264e17282c68fcf) (w 0x72c06c80e50f11 0x5a5b5c84d10ce 0x19fa666c0d901ca 0x299c5fc80350356)))))) (q (q (q (q (q (w 0x2d8c05f8ccf85d2 0x31c1428c0899a3 0x3fc2158a3d1813 0x74c0e28c67142e) (w 0x1a40a24cd38592 0x267458182c699ab 0x22e44454cd785ca 0xdc245cc859066a)) (q (w 0x17f42a64c139826 0x11544cf869311ea 0x18042ab85a50296 0x1984269830d12d6) (w 0x1974615414b866a 0x5ec00184a50126 0x164a22ac66f1826 0x191c049867d0d0a))) (q (q (w 0x11540ce84630006 0x22c1438769125a 0x52c44e83550f0e 0x32443a82910cde) (w 0x1ae4547409381de 0x5d416b88f30126 0x6a40d681cd05b6 0x2d8c5338b030356)) (q (w 0x24e42c833505d2 0x22e20a5c4d10b91 0x23e40b48b670126 0x2d5c66783088127) (w 0xd043208b630cc2 0x22d20cec3350676 0x115612782f317ce 0x115443a82e10125)))) (q (q (q (w 0x5a442c8335033a 0x155c49a409391f2 0x22ac47b8c430d7e 0xb6c14281e103f2) (w 0xd407680bd14fe 0x26d44df8b630e02 0xba443a888b0666 0x18ec33e8002833b)) (q (w 0x1afc49e850d12d6 0x67c2b9828503f2 0x3040ef8a7f05b6 0xd40768011017a) (w 0xba43378b6314ce 0x15dc1fe88f6833f 0x24f4094806900da 0x1a2420c817d028a))) (q (q (w 0x19bc001869b094a 0x1d9c4b68817115e 0xc741b487690e4a 0x19640c188750522) (w 0x8ec0cf8329113a 0x15dc47b419f827e 0x1ae435f81f9927a 0x4fc0ce819f833e)) (q (w 0xc220cec0d10306 0x19841948bdb19a2 0xff619d83410c82 0x7545f085a511e5) (w 0x1da419487b314ce 0xa6456983690c82 0x222c47a88f7063a 0x134e52484531482))))) (q (q (q (q (w 0xc342d282190481 0x31f40ea80bf11e6 0x17263308c57058a 0x6760c184d30339) (w 0x2b5c32083290b91 0x1d9c3b4896d0e8a 0x1afc14c831d06de 0x114c47b888b11ea)) (q (w 0xb8443a8a411712 0x6641fe819d05be 0x23e4049813f0306 0x1cba049cb6702d2) (w 0x72c46041698396 0x19c42eb89bc833b 0x1da44b687eb0d36 0x116a1fec64f0ece))) (q (q (w 0x20ca229c42b01fe 0xc7c4288cbf02d2 0x1cba0b4c321105e 0xc9c5b18a670352) (w 0x95c1168a948b93 0x76c2e1894d0c2e 0x29644ce8b3284af 0xb6407f87888b87)) (q (w 0xb1416380350392 0x170a33ec32514b2 0x21441628b6b006a 0xc4418f8321197e) (w 0x1c0601e87148b87 0x1c5619281db0589 0x28f42158c0914fd 0x7740e68c1f01fe)))) (q (q (q (w 0x307a397cbf90592 0xb1c45980350392 0x1f22455c331058a 0xb1c45980350392) (w 0x218245ac331058a 0x21820cec893033a 0xb8442348b99182 0x245c64288a4926b)) (q (w 0x2f40d487ca929b 0x29fc5b182d7006a 0x2cb24dec2e914ce 0x23e2520c291095e) (w 0x2cb619d8a95937a 0x2b7c35e864f1481 0xc9c47d888b10b2 0x2cb41888329064a))) (q (q (w 0x20fc1708341113a 0x2d8a520c69716ce 0x222c0e58b899606 0x24c47d8bd7027e) (w 0x2d9c41f82e11482 0x27ba5f0c697085a 0x15b45c489ef839a 0x19cc2ca85a911ee)) (q (w 0x9543b488f30fd6 0xa44651831f1813 0x4fc32786bd17c2 0x10b404988fb17ae) (w 0x2d9c41f82e11482 0x312c4454be18d2e 0x29045eb813f1712 0x23ec5b3883f05c2)))))))) (q (q (q (q (q (q (q (w 0x2e2634b842d0126 0x2e2429882911811 0x4fc5f08641062e 0x23ec35e864f17ae) (w 0x2d9c41f82e10126 0x14c634b842d1482 0x14c45c4c1b514cd 0x2f5c47d453191f2)) (q (w 0x1c0a5f0c3330662 0x1a5c3974c09830e 0xaec2ca89ef1606 0x15b44f78b03165e) (w 0x2fa42ca85a911ee 0xc9c3b488f30fd6 0x2f5c5c68255027e 0x222c148866f0d7a))) (q (q (w 0xb84520853117c2 0x15b634b8b67107e 0x21640cc80d1033d 0x7ec2b688fb066a) (w 0x29042988be11116 0x2d9c41f842d05c2 0x23e20cfc8f90d2e 0x115447c453197b2)) (q (w 0x2d9c41f853117ae 0x2cb40cf88750d2e 0x6d453388f88adb 0x10b42b688fb0126) (w 0xd0444e40938d2e 0x4322b6c32517c2 0x1ac16c80ef0de2 0x1cac1b98145052e)))) (q (q (q (w 0x19d43fa87710dde 0x1af432784af01a2 0xb9447d885915be 0xd1444e8329064e) (w 0x232c19d83410686 0x15b4445831110ea 0x8440f68b028e5f 0x912520c2f3165e)) (q (w 0xe1c37e8b87043a 0x87640b88cb0712 0x2a8c10e84370745 0x1fa43fa896d0e96) (w 0x2dc47989ad0b5e 0x29040da8c7d03aa 0x1ebc2bc8a8508c6 0xa5c14c86e911ee))) (q (q (w 0x2e3424882890516 0x222c18888171196 0x227409f86bd0ada 0x14c43978bd7064e) (w 0x2d9c41f819f10ea 0x2cba05bc6970126 0x23cc0ea8ca11606 0x2dc3b487eb17aa)) (q (w 0x4fc35e856d1116 0x24c298872f17ae 0x1a5c1798b67107e 0x2de47c819f10ea) (w 0x14c439784d311f1 0x2b7c42c819f10ea 0x23ec5b3883f066a 0x24e0498697016e))))) (q (q (q (q (w 0x29fc0e480bd0f8d 0x29fa05bc0351066 0xb1405b819f81f6 0x296441840b7858e) (w 0x2dc41a8833126a 0x87616f833b0682 0x1f0421bc0f505b1 0x134e44981d90392)) (q (w 0x219c0ec81c90f11 0x7140e987648a63 0x134a298c531039e 0x87416f82c505be) (w 0x2de19d82df016e 0x87641a83251065 0x87419d82df1461 0x323a05bc341016e))) (q (q (w 0x1724076421d8652 0x2d8c16b80bd006a 0xb7c626884714fe 0x134e1a088350676) (w 0x153c2ce85090451 0x16bc120848715b2 0xb8c59c8841037e 0x2b9c38187530e7e)) (q (w 0x2cbc064814500d2 0xd741a283430682 0x20e4401835706b6 0x10840954229895e) (w 0xdc5a8412b892a 0x8a442344958052 0x1fd43a5872b0126 0x12bc33a87ef0f6a)))) (q (q (q (w 0x2dc2698327105e 0x193c1a08835085a 0x144102422986ae 0x1bd42438ad90a9e) (w 0x21043a4806915ce 0x200c049801903ba 0x19d43fa873d1072 0x8160da864f095e)) (q (w 0x29fc10280ff0f8d 0x2f6441842058676 0xb5c0f081a9040a 0x20bc1ad833b05be) (w 0x10b405b84d3064e 0x8a41ab8341106a 0xb7c19d8a31108e 0x21a4193884c816f))) (q (q (w 0x8a6633887c840b 0x20d442483291899 0x6fc2d2899e89a7 0x172663c82c48adb) (w 0xcec16f84d3033e 0x1f1a269c0b70682 0xd418480bf0356 0x315c194866117b6)) (q (w 0xc2237ec8351092 0x245c63586610356 0x1cbc62b89168e5f 0x67c63c88a505be) (w 0xcec16f84d30dfa 0x2f9205bc0b70682 0x21120cfc5dd0aa2 0x16a441944d394ea)))))) (q (q (q (q (q (w 0x155442082130e2a 0xb7c0b4829d161a 0x20cc455882e8dfb 0x20d42d487eb163e) (w 0x177437e88830ff6 0x211414e8a0b0aaa 0x2fe405b809314ea 0x5a4327866f0d2e)) (q (w 0x158449e46fd85be 0xe44421473f8daa 0x1bf616f80930dfa 0x20c437e8b751091) (w 0x19d237ec2df0126 0x2f6437e4753894e 0x14f4550851a8dfb 0x1fa43f787bb0f6a))) (q (q (w 0x211a401c50513a6 0x6d44a646fd8dfa 0x16945d1899f0cb2 0x186a434c29905be) (w 0x5d446f8097050e 0x26ea44ecbf905ae 0x84a4ddc5bf119a 0xb7c2c185a106ce)) (q (w 0x2a8619286409483 0x312407d81e11161 0x1eec4b68aa309ae 0xc8425786750fd2) (w 0x317c448840110be 0x153c3278a4110f6 0x2b6451586d50a0a 0x2b92458c0930916)))) (q (q (q (w 0x6142d184090cae 0x181c30580a91416 0x1dc43e887fd06de 0x17743e187bb0f7e) (w 0x5fc0c286dc8153 0x1dc4388836f0c16 0x2ee20bfc8010ffe 0x2b3a32bca671332)) (q (w 0x195c18880a90e52 0x15b444a840110c6 0x2374489887f053a 0xb7c2ad88b1117e) (w 0x2b642a78a2b0daa 0x1e2a054c0930916 0x21bc17184a70eaa 0xa7433a8b9510d6))) (q (q (w 0x14da171c89906ce 0x2c4a1bbc37706f6 0x19d41b784a7014a 0xf2c59a885a86f7) (w 0xdec18883211756 0x182c2cc85a906ee 0x22641718ba30d0e 0x1dc43f5870f0e22)) (q (w 0x282c40087fb0ffe 0x2b642a782df0bba 0x1bf405480930916 0x2402171c64f016e) (w 0x28ac36a82e31672 0x2dc37e80a90126 0xdde59c890485c7 0x156c05b80a905c6))))) (q (q (q (q (w 0x24c37e848b05be 0x19bc2e640a994a6 0x84c1b38ba285c7 0x100443043678c9e) (w 0xc844aa437b9126 0x195e18f8bec8803 0x1fec3f5868786f6 0xd9a394c64f1416)) (q (w 0x1ca21b3c5510b42 0x282c3fd87eb0802 0xe8451147298c9e 0x122407d8ab1169e) (w 0x7640e48c8a8eab 0x64406f8b7d0236 0x2a8c26b87548f7f 0x24c3f487bb12da))) (q (q (w 0x12243df47558a0a 0x10045ea889310c2 0x193c16f80930eaa 0x154c43e47559206) (w 0x30a23aac9030eaa 0xdbc373877908ce 0x122446c88250522 0x12bc55184d70126)) (q (w 0x2cfc63d47bf8642 0x323416447fd83b6 0x21840bd88b181be 0x1e6c5f587bf06de) (w 0x1fd43f7896d0ee2 0x24c244864f0fd2 0x1ff44498291063e 0x22c23dfc9110ade)))) (q (q (q (w 0x1efc20088610322 0x193c049887d0912 0x2a43aa872905be 0x85a0c8c0b70dfa) (w 0x15ec64f8c671782 0x209c488848900c6 0xb7c04987290322 0x64605486fd016e)) (q (w 0x1ca619989bf114d 0x31ac0f9c1f306a9 0x320c5a782d909c6 0x320c4d38c6a8eab) (w 0xdba3dfc47501f6 0x3541c047fd852e 0x2fe44d388a781c2 0x11d407d8c831472))) (q (q (w 0x9e413d82d69163 0xfbc2e285f10c32 0x13fc26284b5031a 0x9e6369882709ee) (w 0x32c34784b50b89 0x193432c88a50652 0x3ec3aa45f18da6 0xfbc32e868f0652)) (q (w 0x16544e884c5096a 0x1ecc1b78ae302f6 0x1a7440087fb0ee2 0x105413c84d70be2) (w 0x154c2b689110da6 0x122434b89030a0a 0xa442a28861063a 0xb7c394889310fa))))))) (q (q (q (q (q (q (w 0x79410d82748eab 0x20045d185ab02fe 0x24442ee8a0b0aaa 0x14446428b07114a) (w 0x209406a8c6b1956 0x5fe148831d11b2 0x32ac07a8c81193d 0x12240bf82c903cb)) (q (w 0x1ca4449854510c2 0x32144cc8caa82ff 0x5fc32c88a50652 0x1efc16f887d0eaa) (w 0x5fe04982df122e 0x61618e81850ff9 0x320c45889a71929 0x5fa13ac47501f6))) (q (q (w 0x1bf405b80a90322 0x320c3538cac8153 0xc0a05bc47501f6 0x31ac5c981f50a2a) (w 0x35407082c50722 0x48407b804282ff 0x646244818d0236 0xc0e0ec81c90f81)) (q (w 0x192402183b101f1 0x2d3c14284751216 0x32422d5c0fb05b2 0x63408f85ab0722) (w 0x2fe45a782d9050a 0xb7c049847501f6 0x25aa054c6fd0152 0x242a37ec6611972)))) (q (q (q (w 0x122c5cf47559672 0x354655817e8ffb 0x3174655417f8ffa 0x1ff40c882c903ee) (w 0x5fe3aa8bf902fe 0x2dea3aac2750125 0x1b4c4dd47fd8532 0x22fe5e1843c9163)) (q (w 0x24c51582df09a5 0x134e05486bf0d72 0x138c5a781f305b1 0x9e434b8c8501f6) (w 0x7ce6358489082a 0x12d41f785c516f1 0x7ca065c0cb098a 0x122464180cb0582))) (q (q (w 0x244442382df03e7 0x1af448b86b90126 0x2a605486bf09a6 0x17141f784c50d19) (w 0x134e0ea88b084f3 0x22c620083411399 0x2d1438a884d0c82 0x1af43ec85a910ce)) (q (w 0x30f246ec87b0c9e 0x21ec46e82131672 0x29d443c82df0b86 0x21fc1c882e105be) (w 0x244a4aac2e105be 0x25524ddc6bd0d7e 0x2dd4054809317b2 0x21824e6c2df0126))))) (q (q (q (q (w 0x84a458c8a51162 0x1af42a8836706ae 0xd9e3a7890a86af 0x24c48185cd06ae) (w 0x180448b82e110fa 0x22c21abc9cd0152 0x27bc44988c10e2a 0x193c35e85950b52)) (q (w 0x124c034867a9163 0x21842578143028a 0xd7452c83271126 0x87c5f588a5068a) (w 0x25b4395840d1416 0x22c433987e90fea 0x193c35e88d9104a 0xb2406482c50b86))) (q (q (w 0xb7c170887d03aa 0x24c1ab857506ce 0x273448b82e110fa 0x2ca4430421f8152) (w 0xb1452c8331114a 0x33543784357839e 0x1f044308019095e 0x3bc05e88c1021e)) (q (w 0xd141ae82d9144e 0x21f446c82df0676 0x200a087c0c905c2 0x1d6439881e908e2) (w 0x147428d81bb070e 0x16bc28288d91176 0x1b40b181a48377 0x12bc0c281450286)))) (q (q (q (w 0x1fd439587710306 0x2f543f4896d17d6 0x8420b1c64f0d7a 0x7b40e2817511be) (w 0x14d40b188611182 0x1a742f181670376 0x209c16f810f0d36 0x15ec46c88251176)) (q (w 0x244420a82e110fa 0x1bbc0648093043e 0x1ed43cd87f50e56 0x1fa44b68beb0fde) (w 0x245c32786bd17aa 0x273444980a9139a 0x58e5138a16821f 0x319c3e081ed0421))) (q (q (w 0xdbc26b828908a6 0x12540b1833b0d3a 0x1dc408784630216 0x2f543f487f512da) (w 0x1af416f80931126 0x21f42bd89170c9e 0x2a410f891105c2 0x274150410b939a)) (q (w 0x1cac1b78beb028a 0x1fa43fa83fd12da 0x60c20084af02b6 0x7bc1a08861012e) (w 0x84403088a50662 0xaac4dc8a59058a 0x170c085823b039e 0x2364412882705be)))))) (q (q (q (q (q (w 0x15ec48b864f0d7a 0x244420a82e110fa 0x24c4e680a9043e 0x11c4229410b8192) (w 0xcec34e84d7021f 0x74c4b6864f142e 0x24c16481c50452 0x1fa4170887d05be)) (q (w 0x2a44e686bd17aa 0x6165ab822882cf 0x15ec46f8921012d 0x3f409680c6834b) (w 0x6940f78210818f 0x224a07ec57b11be 0x242c085891702ce 0x73c164412d939a))) (q (q (w 0xb7c485810b025a 0x273448182e110fa 0x28f4114410b8152 0x237c0b3c211025b) (w 0x42c2b281f102ea 0xb8443e882705be 0x2734054821f1222 0x125422987c08217)) (q (w 0x15c4650847109c6 0x75407e82c9058a 0x244408581bb904e 0xb7c0498697043e) (w 0x2a44e682e110fa 0x9ec014820e8217 0x321419a835501da 0x5d405e8c671742)))) (q (q (q (w 0xf0a014c2d705b6 0x71635f8341062a 0xb1419a88610306 0x172210fc1d5129a) (w 0x15444cf8869036a 0x1afc16f89030b4a 0x19bc16f821f0532 0x21f452488930532)) (q (w 0x24c488836705c2 0x2a4170887d0216 0x11c424a421f939a 0x162c309427b8af6) (w 0x1a0c34580130c76 0x5e446284c5096a 0x2f406082d9119e 0x30604484150da6))) (q (q (w 0x186c30e85b70bfd 0x9ec06080ec8543 0x209c08182c101fa 0x32c19a842d0af6) (w 0x82c15040c18da6 0x17ac44e41ef83de 0x30416481ef04f7 0x105443e857b0d2e)) (q (w 0x7c413d40c18da6 0x1b4c2bd84150182 0x273443e810b043e 0x24c16f80a905c2) (w 0x210c64e88408153 0x3064dd8849108a 0x19042d483251119 0x17740cf8c9b1106))))) (q (q (q (q (w 0xae44a8410b853a 0x70432086e106f2 0x1dc43da832518da 0x1fd43f788910f76) (w 0x10040d08b490fd2 0x240442f80170a0a 0x42c41088d5116e 0x67a085c64f0152)) (q (w 0x6a400b87a5053a 0x42e0f0810b14ce 0xc845d581a90f4d 0x1cf437a876e83df) (w 0x17843fa80a50dce 0x12bc20089ab12ee 0x217414e85a117ca 0x2074468890911fe))) (q (q (w 0x2a432781ef0216 0x2a84533410b83c2 0x15b40d48c0b112a 0x243448287c9053a) (w 0x26ec054810b1226 0x7be14e87f68217 0x38406a810b1891 0x42e61e80c101be)) (q (w 0x25b43998ae71415 0x6843f48aa503d2 0x100414f828f095e 0x193c2c1884d0f12) (w 0x21dc06f80e101aa 0x21bc43f887b10f2 0x26ec08588311012 0x5a06ac0931672)))) (q (q (q (w 0x320c060410b8392 0x87e049848701aa 0x21ec43c8b9110ed 0x2cbc0da821f10fe) (w 0x35606a8b630622 0x35210fcc77002d 0x7a206ac0931672 0x2504200427b8a4e)) (q (w 0xb6e19089650543 0x2d8a1aec31f09a9 0x2234193812f1806 0xc9c643412f90b6) (w 0x4be0978715109e 0x4ba1bcc487132d 0x193c2c182db06ba 0x4be2ee8555053a))) (q (q (w 0x72407680bd15b5 0xf0e5338b63006a 0xff644a821d116a 0xddc24ac5550ad9) (w 0x4bc081842d07fa 0x24c14e8c0b0c82 0x4be06a89bb0152 0xdde2cb83250785)) (q (w 0x24041e1c50518bd 0xd400b43fd987a 0x224459c83fc89ab 0x40c21683770a3b) (w 0x6ef 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544757697216952384430357348476),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(19,126033025614159698469126149),(20,5152358511948625754451213775208597),(22,1026937276964839561),(24,328070753867466946023031864130231908597893),(25,108312365498509),(32,2670663),(33,95668116070537),(40,1188963496839159812),(41,1188972292932182020),(42,70124486732194071404748933),(45,1031425481550143621),(50,756688309946753156),(63,1130522268021588116),(66,14942214005766452543494),(72,131953274978463),(73,123153826103381),(74,8523427205130031890566),(75,95668115996806),(79,115457138711701983651422231),(80,193132549993065123368197496838),(84,69826907906105),(86,8560118005452542083217),(91,8523409173136316506152),(93,124824616366432827151122451),(96,5111761500860725101251350847889432),(99,945843343459516563),(101,9445872512800632086716),(105,118780098020886115820675078),(106,41875732781496898143174352082947448856),(107,990910679572750483),(120,132506520928461),(121,218255071567890),(124,1013428676703019161),(126,8892159398779179745414),(133,8855216368835628138608),(135,15101313171),(139,65289668996545128242094229),(140,55616823408919120069165201),(142,118761551372441),(149,10404346509174138716187),(150,1116993873799061544),(151,2810232856133817053912140122222652462889345065),(153,17114611931),(160,6368978701026023118460197177401373),(165,9335178527111715979421),(171,75264118602039273804963987),(177,1116997173541937284),(179,74961960934116309865906216),(180,828745902708989976),(182,633893310309008307950823080080),(184,75565907353110006476275858),(186,12349391007),(190,703177749821822150881258446868),(191,9371977437466527473766),(194,619044980054115772013380608040),(196,200569862114963179866100531206),(197,1013405584475791494),(198,1013405584475758726),(199,101166076862597),(200,8301863591168514883718),(204,123156108116120),(205,9371954900776827232412),(206,1116995521924661276),(207,38388006967746293205008432),(210,72844569817319787793203334),(211,124825206662251983023669283),(221,76775940216082931910115497),(222,408383371633673373053801974378318516158480),(224,107598235323386772274356229),(225,455614226734465457947457683590),(226,38387564200828335089254429),(227,8523427179288354660498),(229,102815948365981),(232,6789181034780523896965),(235,140200081875091),(242,74961850397771453462421652),(244,1324083581899038754),(245,1324114368627269666),(247,2596462902913799227166771235979305),(249,633901773822875877821193068671),(252,140754200297584),(258,851272692442398748),(265,314474553079800153585719148601),(266,8560118009301034123409),(270,103916399198252),(271,594280738880768886062349058160),(272,122514613464146438346968994666926160584710),(273,65798611401359282513404559324264660998),(276,136350516002856),(280,619035913626977496358974627987),(293,21270224100671354795375788899416129584),(295,136901815509155),(298,316951038063971030928843997229),(299,5152328796552606924261443448996013),(305,108203214755541699262816303),(312,2576118583008154340842962262556678),(314,123707407540377),(315,16711983288),(316,633901773896694388112871923930),(317,2576059157352169602714803810467846),(319,126455314186407),(320,76775128311620966213255331),(329,742796666782169733297973993489),(336,11843386224801500274717),(338,1085464828586475654),(345,594281343343705720473332793508),(346,140754603065563),(362,12752191623),(365,316950433490434815010904711193),(369,1117024664285061229),(384,94905288805022433112514586),(385,136351053029522),(396,8707854109071897624645),(406,1153060608666984621),(419,138555175706683),(427,41209800261077799398925799567938584601),(430,4686036006805437218861),(435,136354542723174),(443,1526545169035215649303852760642131944996016300706322784281),(444,136904567431352),(445,136349709860892),(446,887298196832829572),(447,109412279795844),(448,950348591616016516),(449,1022406185653944452),(453,1459212463857246212),(454,262473514794756239832709087236),(456,136904701649080),(460,1062977070777532549),(461,1053968221517553861),(462,128657894621388),(463,1067478470241067140),(465,192420910940190),(468,990909030104359060),(469,8781699644807685120166),(470,128108004524182),(471,122059884773513),(473,76776124719549716641783961),(477,1139532766213791901),(480,14942340130748496445506),(481,316950433490394292513889689641),(482,923326993851793540),(484,1135036313546424476),(485,12617752729),(486,30830486299435568262791184),(487,986377388634980484),(488,1058434982672908420),(490,128657491853447),(493,12544182333624384331796),(499,9445818464106203160752),(503,136355147104460),(508,96718788498665282201690137),(509,13503584176538450182190),(510,326709292173785117432204815207115023294505),(511,96718788444594050402025513),(512,14020102025499227365405),(513,114852675792884723245228092),(514,9187523509729283571860),(516,184723389906960),(518,1720444884228038715),(524,2596376227161374888951291530395668),(539,104465953923219),(548,1139539913710534820),(551,9482747976102301606022),(553,14899937427),(554,1121519465135415453),(555,1004417079267483784),(558,14497235079),(559,9371954914521528074390),(560,16644726868),(583,141303955308668),(584,96718788205901620615307289),(586,316951037621258201799009345577),(587,124826092304153396034289690),(588,76775349875233827547947193),(589,1153061707172241598),(590,5192923331760834853076527809519772),(592,107900466539568310081847304),(596,64079857580070582371893380),(597,14020102025497146785821),(604,77380587633873826204000444),(613,1139547060871864533),(617,1139543212245655721),(618,8855180338389543174256),(620,13503584177088541573166),(621,192422991355934),(628,9445881521099397791878),(629,3006801),(644,13134568226422339739683),(652,1053968771944571042),(654,2776769486509175528925427857921825511006068777),(663,8671001163216125796516),(664,90719507546152),(672,9187528014428624273561),(674,16979828889),(675,130857454854307),(676,127558852591779),(685,1139547610023657656),(692,136904701575337),(702,1144051210187161640),(705,455600624769283616101435744304),(710,633902377990552192322054242473),(715,1121528260221706352),(718,13134563722822712401961),(725,8486515684987890638950),(732,1139547060871864477),(733,1071983718196101283),(736,16712081633),(737,101163458863144),(738,1139547061341757658),(739,6899911038818682273926),(742,1135043461647204461),(744,41875550224954581708901281488092561548),(755,277332120402588647808542720046),(756,1139532766214004890),(757,1085468676608802961),(758,16175161575),(760,9335169526510872682619),(762,846777896626495621),(765,1080995317913796782),(766,76776013998561125484429499),(767,1144045712696983726),(769,76171514163677233965932569),(770,2596457951153642117196160751501372),(793,126035018231857714397929491),(799,1117014211944939548),(800,16711630906),(801,1148554809748234456),(802,1148554810352271544),(805,1121528813467279513),(811,14020102026598940549165),(815,139105067270348),(822,136350582751332),(830,855786745887039528),(831,1125988977083465860),(832,139100904849436),(835,940909388902985333066970308636),(844,125906699354281),(847,14093889002892771967038),(848,860289793879400594),(851,127005942374550),(854,1148555908185784470),(878,24483625881570601938845702),(879,14499438098204019703812),(880,14647012050793696116740),(881,212522434562944746281378621978594027842483066687766532),(882,14794766178158820032578),(883,14610172612439882047494),(884,15089787958356128956422),(885,14351918195407746891782),(886,3514653),(887,3547417),(890,3252489),(891,3350793),(893,3219725),(894,76472896865726157710131346),(895,3350797),(896,2877899257575767162896),(897,14462598659850004201478),(898,127242468005662085500534803),(899,14794640053176776130566),(900,128452426897000134244384806),(901,487303957775044286251988642946269130653702),(902,128452869835063674763231274),(903,3481959),(904,3481969),(905,9298280528212743151740),(906,125906632245421),(909,3449113),(910,3121433),(911,114852675792889672457035836),(914,3416349),(916,1139547057516028057),(917,3547421),(918,136905372639416),(919,614075690398798346800852017276),(921,3252519),(923,3350823),(925,3449129),(926,3547433),(927,136905372786913),(929,3350827),(930,3416365),(932,2596457951153199170125421045161996),(933,3547437),(934,2761031),(935,136354945835177),(936,1787975236655292420),(937,114852675792889670980509756),(938,6789163011583303925845),(939,3383611),(940,14499618272979467206722),(943,3547451),(945,3350847),(946,774708206148550700),(951,6004246906455774687785471782879248),(952,3547457),(953,3252551),(955,3252549),(956,3252569),(958,3285329),(960,1076457628526428294),(961,8302034753247350358161),(962,14610298737421724516418),(963,96718788214908819870162985),(965,15053020595190753755202),(969,1144003375592931454),(972,309511609325692409054964686870),(973,3449173),(975,2596457946921479298736985873817625),(978,1026909785281298532),(980,32040039506528530462162974),(982,1035916984737120284),(984,954852191243370580),(985,3416421),(986,3449189),(987,13171538285659498971196),(989,3383655),(991,1117016414995423385),(992,136350314676356),(995,729666712316706840),(997,123156175143044),(999,402911604041399708471387877294498717638662),(1003,8032775076166156777010240961347613),(1004,8855464068462991482920),(1006,2596457951153826530584904748990514),(1007,9335178538108174434461),(1008,1062973221413429388),(1009,140200283291802),(1010,137454725931218),(1011,9335169497371264753819),(1013,3416445),(1014,15369732309),(1020,77077913394053208400593041),(1022,111225898279995991730724909),(1026,517249969199395741771411336492162601959430),(1027,77077913344507014825640081),(1029,1130524467246309524),(1030,107598567378293647781240873),(1031,837765198806908986),(1032,911162558709718157057434427433),(1033,136905372770529),(1034,9445872512799558041773),(1036,1324114368627269669),(1037,1053962173263609884),(1039,10330573020586223763473),(1041,13134617770966043172905),(1044,1153061707440677054),(1051,11806492700914516959249),(1053,990910679573217413),(1064,102266930438205),(1065,2596457951153642117196160751337520),(1066,1139547057851195455),(1078,8781690632659956973734),(1080,9445872512799558041644),(1090,1071984270166966488),(1091,69823915520289693616095378),(1100,114852675792889672456904781),(1101,633902076238838734267370274844),(1104,139103590686933),(1106,1523770),(1107,950348592085901446),(1109,76776087542312799579644038),(1110,137453047685283),(1113,103366442328211),(1116,136350314700828),(1118,103366442459299),(1119,7221379650771543236788617770205204),(1120,136350314766485),(1124,75564800543947689550807174),(1126,9445872506202757030113),(1127,101165875511440),(1129,1148519071391883408),(1131,140200551514246),(1133,105015240040582),(1134,41377089602723096972512502285693788200),(1135,1085464828318040198),(1137,5172611207969905655086658834776198),(1166,1031445275444158674),(1167,52594619603403980974112900),(1169,14020102025498287636539),(1170,972878685320454280),(1171,9445872513899808170197),(1172,2150158270771006118228631549427716),(1173,1053966022762799317),(1174,3416405),(1175,11843224074871466770452),(1176,3481957),(1177,12544200349672429264915),(1178,136349642858537),(1179,1053968771944571045),(1180,1026915284316102803),(1181,140754200363177),(1182,17181909224),(1183,77380144799411771899379857),(1184,3121473),(1185,2924865),(1186,316951038063898973334805938205),(1187,584378427639960483573290868876),(1188,140204444623017),(1189,3514709),(1191,117110606168221),(1193,7708197100478522779962659396091940),(1194,623997043733894176946673623065),(1195,3121467),(1196,96718788214908819870031897),(1197,122060287942854),(1198,117110606332051),(1199,137454121869525),(1200,108203214796077944535818278),(1201,122060287942806),(1202,96718788444592949615108121),(1203,911194293565970936627158900784),(1204,1071983720276500646),(1205,139103389237435),(1206,3383679),(1207,77380144799411771899748512),(1208,3121521),(1209,1157562008733728868),(1210,9408924976504311513222),(1211,316950432973831391611973926944),(1212,8302007727797335916691),(1213,972894631594459205),(1214,15975456861573882445856),(1215,140202900865211),(1216,2150158270771006118235229424582662),(1217,140754200207544),(1218,1044961020786016419),(1219,1139547060871897309),(1220,17181909208),(1221,141301472280660),(1222,2535558722512516134796365530431500),(1223,959351393092796563),(1224,954858789118541908),(1225,12617851028),(1226,1062975421309100196),(1227,136904567357624),(1228,103366442295443),(1229,117108324352147),(1230,103366442426531),(1231,2596462900193531670119260864512036),(1232,5192893616968946801228202122682526),(1233,9150670556728364122330),(1234,633898146455031147736273125552),(1235,101166412488854),(1236,1044961022799683748),(1237,2596457951153642108186760862728240),(1238,114852675801898520173576237),(1239,127008090243222),(1240,9445872508951536042110),(1241,1153061709319864540),(1242,139100570362020),(1243,140200081875097),(1245,138554572284031),(1246,136904231600316),(1247,139100570362019),(1248,103365704179860),(1249,130857387704425),(1250,8634058123378244501636),(1251,1153058409375269017),(1252,8707709982337003790499),(1253,1053962173263945860),(1255,2596462903820825700850355348684860),(1257,14020102026598940508220),(1258,57430913249733199866814610),(1259,1022438076189417620),(1260,140200283259030),(1261,140200283406486),(1262,11843386225901213417532),(1263,138001259675772),(1264,139102718173341),(1265,137454457495762),(1266,1153061707440439446),(1267,1153061709118447806),(1268,1148557009979449534),(1269,1126004372998037658),(1270,17181909221),(1271,129757943210147),(1272,12544348970109400285204),(1273,1062977070778040533),(1274,14020102025497213894707),(1275,316950432235930115561029345305),(1276,94905362591999278646181930),(1277,14352044320389790793794),(1278,127008492945558),(1279,990910679573217485),(1280,1153061709118447803),(1281,123709756735686),(1282,9445746396616426455248),(1283,127008962683044),(1284,311984466277949301900057903110),(1285,115457138711704186299146302),(1286,121506639339669),(1287,7708197101385844351988185782779940),(1288,14056995479007869206576),(1289,316950433490412284369659428912),(1290,1148557009174143198),(1291,1116997173541879940),(1292,12349391001),(1293,2629913),(1294,3732181262654775130684594311077908),(1295,119859250946199),(1296,71334187369106840803901597),(1298,732891937394506636878170759173),(1299,104465954054307),(1300,9445818463005818880169),(1301,140754200305817),(1302,1067482319807070374),(1303,140754199969945),(1304,12752191641),(1305,16711999672),(1306,16712007833),(1307,136901547073689),(1309,1062975421308764229),(1310,12349390995),(1311,1144040759390822424),(1313,125906699264148),(1314,2596405938931538719113444791156744),(1315,12617851044),(1316,16979959977),(1317,127006345199785),(1318,15503704233),(1319,9445872500152691040382),(1320,16711614633),(1321,2039977),(1322,17047036030),(1323,12433456811741953523718),(1324,102816686645417),(1325,139104932864216),(1326,16980598910),(1327,12349284415),(1328,140754200305848),(1329,1157564759191330942),(1330,17181909217),(1331,16711647396),(1332,117110606332061),(1333,117110606332057),(1334,886400735277397600362400391203),(1335,2535603290470436162648534027829268),(1336,12544200349672429477908),(1337,12544339963460102823956),(1338,136905372737720),(1339,102816686571677),(1340,1013427027301343380),(1341,139104932266008),(1342,14765695124),(1343,16711663766),(1344,9372081033454781399224),(1345,102815948374164),(1346,136904768684201),(1347,995381289220677764),(1348,1121519465135415449),(1349,8376952117345945655770400118325310),(1350,137454457340067),(1351,17181909176),(1352,1121523315103957145),(1353,131403183644834),(1354,15033942204),(1355,540420573343902236399103891997682659540996),(1356,75566350083975525657018518),(1357,1080989263283986477),(1358,1148519071727353990),(1359,2097401),(1361,115457138711705835902058558),(1363,127008492945618),(1364,14020102026598940377148),(1365,124827900211156914381742130),(1366,1058450378654703789),(1367,1058450378587480221),(1369,14647313809561989824518),(1370,2596457951152867254853227287904276),(1371,1148555359906701502),(1372,1556615),(1373,12752191647),(1374,1067482317055295675),(1375,9224227824150619988131),(1376,1153045214564942032),(1377,1153054010859307228),(1378,1153061708514468060),(1379,9150639026582633267413),(1380,9187451442783423692884),(1381,9335119977568653639724),(1382,1148555360108077281),(1383,108203546859990918712041510),(1384,9445746397716004733009),(1385,38387564200828885583462448),(1386,2040039),(1387,115457138711699237825396795),(1388,16712007896),(1389,1035929080640585878),(1390,9187514477787997315222),(1391,123155771564057),(1392,1080995318115123374),(1395,14610393306415822405638),(1396,2596462900193347157619984486965280),(1397,141304358969456),(1398,732917931070551812927830286344),(1399,402943173672859391873485260999282112274449),(1400,1153060609606779037),(1401,96718788507642795649114137),(1402,141304359002360),(1403,89464347826477860678557704),(1404,732891939054749633958316810245),(1405,1139539913710731452),(1406,119686534041107513800335366),(1407,1126036261654249637),(1408,129757876101284),(1409,123156175167516),(1410,1157550457016418404),(1411,1139543212245663908),(1412,123157986246684),(1413,1080967821934297116),(1414,38388006967746293205024816),(1415,594245072691046850945888796688),(1416,628911625031406149845175746576),(1418,132507124949155),(1419,2150128550537476016981492537360390),(1420,96718788507643345405075497),(1421,1153061708514549982),(1422,277332120402588647808542720049),(1423,14020102025496744124445),(1424,1121512867058917460),(1425,66497856833787026402869393),(1426,693273020434064477219677478917),(1427,129757876101293),(1428,316950432235930107864447950873),(1429,144294678971621859886364232303472342573062),(1431,16711450772),(1432,15503917203),(1433,56826302698414901534490652),(1435,1157556508693053598),(1436,16711983329),(1437,2596457951153642090159166871412777),(1438,136904230404124),(1439,1085495068914458787),(1440,9335169521013583724708),(1441,107599010100150317097525289),(1443,316950433490434824910536146980),(1445,8560320693277451124884),(1446,1148541614534860998),(1447,11141324950),(1448,8892375602351109079176),(1449,212522434585259103273066868442397856799337966311882756),(1450,128654404575399),(1451,9224227824150619857043),(1452,9445872506202085826686),(1453,136901748433065),(1454,11843386224801500463164),(1455,4612235519708495192096),(1456,16711876777),(1457,16711647380),(1458,1148557009912266936),(1459,139653010366582),(1460,1121513419298078868),(1461,6899838970221339934748),(1462,136904768659640),(1463,17181909205),(1464,1153058408905744568),(1465,1144052859253260407),(1466,139104932864184),(1467,16980582625),(1471,17181909233),(1472,1139531116745236628),(1473,137454725947602),(1474,120960776315076),(1476,16711647269),(1477,13134590746619634556964),(1479,9408695264887715373203),(1480,38388006967746293205008420),(1481,9150625496539814051972),(1482,14020102025498623565884),(1483,136903493353641),(1484,140754200436949),(1485,17181909161),(1486,17181909145),(1488,1116996074030309522),(1490,170158797617887948390144828080598986915846),(1491,1013428677710069917),(1492,1144042962843959422),(1494,544757697216916351233681227817),(1495,140204578537635),(1496,140204444491945),(1497,14020102025498220527661),(1498,1121517267790217364),(1499,136903963353236),(1500,1135002224927326332),(1501,1148555360108134625),(1502,14899912902),(1503,842259452048605331),(1506,14020102025498220863548),(1507,117109599535261),(1508,125906699354275),(1509,130857387237542),(1510,1139547061073256666),(1511,13134644792563942072356),(1512,66498890031626627358703748),(1513,9445872513900143796412),(1516,16711491641),(1517,139100973129882),(1518,8412444962673665015836),(1519,2596457951152719667388187985289236),(1521,324017471493959025096989576960657655802849748150435844),(1522,314474553079809160784839671856),(1523,1121499672650948741),(1524,114857140193205128780554348),(1525,14093889002893577347119),(1527,66497856833787026402918545),(1528,127005942423702),(1529,990909029164441747),(1530,8560118007651766509701),(1531,140200082006185),(1532,1507463),(1533,294039359974751091526189386406822727663676),(1534,7969822186296669536400),(1535,7859263336088056529030),(1536,144296506903534699018170847171352025153540),(1537,1026909785482362908),(1538,66497819940297229112336524),(1539,14899789971),(1540,118477608221492884625629190),(1542,34712091304457789124856521018530167258847365021702),(1543,1126017015703838854),(1544,68915708468517083506966660),(1546,139104932995303),(1547,101166412365957),(1548,7969822186296535310480),(1549,75566350083975525657149608),(1550,5152276789468475225108085965226110),(1551,76776087542300703139610756),(1552,986392784616775837),(1553,8892389116999154548900),(1554,1058449279075770522),(1555,1058473471150563492),(1558,141304358961264),(1559,141303888199792),(1560,141303955308551),(1561,14020102025499026227260),(1562,1157548810836099116),(1563,1153060609606656188),(1564,1148557009912176828),(1565,107599010140682712871411717),(1566,1080990369708310633),(1567,117109599527069),(1568,8781690634857772212375),(1569,131956429094961),(1570,71333560125763489279156357),(1571,9187519003930297663624),(1572,16711467161),(1575,97018363203539180187713544),(1576,139654083911805),(1577,136355549028477),(1578,125906632155284),(1579,139100771778708),(1580,103365569962132),(1581,12617719956),(1584,139103993389266),(1585,1144041311428747427),(1586,9372081033455251226840),(1587,136350784594066),(1588,10537345085),(1589,136350314733717),(1590,65803276479377540573066549720170864646),(1591,9334894775592891392134),(1592,77380587633873823250997405),(1593,2760969),(1594,594278924901558973733324415032),(1597,1116993873664819353),(1598,123156645060754),(1599,136354743509091),(1601,118759605084308),(1602,139100771778724),(1604,13134644787066249257001),(1608,136354945761433),(1609,57430913249726052638556307),(1611,1144041313979269273),(1612,9150292207075094143037),(1613,38387564200828885583462441),(1617,96718788498637245661945897),(1618,4237315833396711931479075551540147848564834310),(1619,96718788214907169864491037),(1620,103365704056965),(1621,136354811125906),(1623,950346393264021650),(1624,16711999641),(1625,136901815410841),(1626,140754200232089),(1627,6383316629213726933020),(1629,21270224100669843306028348237674840109),(1630,846777896626626708),(1632,101166076862611),(1633,1008892086827327573),(1634,1144003376062832766),(1635,8449581680389092704390),(1636,9335178513916435472541),(1637,136901815509140),(1638,1080952981548081264),(1640,1126036808658149531),(1641,9372062984418970902676),(1643,123157920161820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478410,get4 s2478410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1472293c1831289 0xd04293885f0b2e 0x244c32783770c82 0x26ec0548093025e) (w 0xcec12a412f81aa 0x6a447f888f05ae 0x2d8c3d681cd0392 0x250432b437794ce)) (q (w 0x190444783410f0e 0xa741bb83270662 0x14d616d851d90ba 0x4bc48689090c9e) (w 0x35606a89bb0152 0x7844b08b3910ed 0x25b4505833b05ae 0x170c33987e90f76))) (q (q (w 0x1774327809311ba 0x1c74088412f90f6 0x21fc09788788adb 0x42a06ac9bb01aa) (w 0xb1c162899901c2 0x2f2426a410b864a 0xc9c16282c71166 0x8c43348012825f)) (q (w 0x135625b84c70463 0x1dc464866b0461 0x1354602815300fa 0x10d408942318262) (w 0x146c33881fd0862 0x10d602786dc83fb 0x8c206ac2e901a9 0x76400b8231801a)))) (q (q (q (w 0x18222b8cccd1506 0x2bb408645978812 0x13c3b5871b0e76 0x24a2e4c187106e) (w 0x35617480d50722 0x19c43fa873d0edd 0x13540a9461b8b42 0xf6c21a41538262)) (q (w 0x41601d8109020a 0x414103803f04e1 0xd0c2ab85091356 0x1ed43cd873d068a) (w 0x1dc41b988370fde 0xa7432786730fea 0xba41c841098b42 0x1b7c210843c84e3))) (q (q (w 0x1c0c256838701a6 0x1424306804f086a 0x1ed43888af9040e 0x1fbc3f8873d0f36) (w 0x4321edc5570fea 0x1cd40698085009e 0xb740f580ef0e62 0x1bbc3da81e10a12)) (q (w 0x155c3fa87ef07b6 0x7640e48bdc810b 0x216c1988a6716c6 0xf341034435911a) (w 0x18340c08187020a 0x1ed438883710a12 0x1fc43b8873d0f36 0xa7405487f50fde))))) (q (q (q (q (w 0x2bbc20443cd8aae 0x1e2c3ac87370f1e 0x129c44c85db0152 0x92c2f083cd0ce2) (w 0x14243b5873b0c9e 0x1c4430687690f66 0x135614e85570eda 0x2a0c0ec82310f49)) (q (w 0x216c44681cb1806 0x329425386708463 0x17840c08187079a 0x18321e6c24b06e2) (w 0x1e6c3888207020a 0x1fd43f787f10e7a 0x219c5b58a82840f 0xc9c0e585708a13))) (q (q (w 0x2bf22edc85f0ae3 0x1704049467b8302 0x15b420040d581aa 0x28aa2b6c18301a2) (w 0x12d440d46838daa 0x173c34a46dd8b7a 0x1b743474695898a 0x6a43d246dd8d22)) (q (w 0x80c2318a1c8de3 0x24f4174854f0c8e 0x4405f8c108e3b 0xc361868171000e) (w 0xf7c0288c730811 0x91c104860d00d6 0x1d1439d87110526 0x1e1c3b4876b0eda)))) (q (q (q (w 0xd0435f85570b4a 0x24a028c1bf0522 0x2d8206ac0d516ee 0x3540498731890e) (w 0x1684428867281ab 0xfc0d1827a8e6b 0x1eec4b68acf0d36 0x1fa414f828f07ee)) (q (w 0x274c5c8819f0c0a 0x15442ee85a10c9e 0x68e0c08c08807f 0x9ee2bc86d51275) (w 0x1f7a14fc5870a31 0x11cc32443f7866a 0x181617b83788af3 0x17745f2829d007d))) (q (q (w 0x1e261738a5e8edf 0x1dbc43b884103de 0x35405489110c9e 0x1e9e2998c3d1376) (w 0xb140708cb7109d 0x5a462d83cb1332 0xf2e190831f0622 0x3543d3884705ce)) (q (w 0x240a3d3c0d5122e 0x2b3a3b7c0d50ede 0x1bbc3d987eb03fa 0x1f443ed87d30f76) (w 0x2c34303899f06b2 0x177432780a9053a 0x35443e85a10a0a 0x7f4118889e83fb)))))) (q (q (q (q (q (w 0x1dbc18883170642 0x30f404985dd06ba 0x16b433841fd8a66 0x15c4451476f895a) (w 0x3540fe89108ae3 0x1eb606a891683fb 0x7f64dd87a703fa 0x1c541e58c9b1149)) (q (w 0xd74423889305ce 0x177406a80a90aaa 0x35448880d510fa 0xf2e06a891703fa) (w 0x31523d3c3171935 0x1f2644988a5033a 0x1f4641b8ba51551 0xb6c1ae87a70f91))) (q (q (w 0x193c06a80a90aaa 0x1e9e06a887d0bba 0xc7c18b85711121 0x3543d389108ae3) (w 0x3540fe83cb122e 0x1bd430d41fd9376 0x62457381e1095e 0xcec1a280a505ae)) (q (w 0xb9c3b8836b06e6 0x274c4d585e10fea 0x209414e864f17ca 0x2962ab884711b2) (w 0x2941908c6910c1 0x2a448185cd108e 0x31ea052c9bb01aa 0xb5c07a81f51956)))) (q (q (q (w 0x62619d82e705b2 0x1da43f584010d0d 0x35432780a906d6 0xc5c19087c88797) (w 0x6241e585e1863e 0x62606a88471216 0x29201dc03b0141 0x7f44dd829d0312)) (q (w 0x21e417380b68143 0x7f404980a11062 0x1f46028c988143 0x2abc33883ef094a) (w 0x6746108893010a 0x2294188831f06b2 0xd041a183450212 0x209445d829d0676))) (q (q (w 0x193c16d886111b2 0x21426a83cc810b 0x236448185cd0aae 0x35405488bb104a) (w 0x29614e864f1376 0x81c0828af703d5 0x1fd439e85a91676 0x270a05bc7ef0f36)) (q (w 0x41620486090bae 0x2af45ab8cab0a55 0x4141eb83ef0cd2 0x1ccc3ca80b70a9e) (w 0x20dc1b98ae70dd2 0x1fd43f887710e22 0xc7c32b85a91842 0xd1445287c9064e))))) (q (q (q (q (w 0xa7419d83410686 0xb6c43088d9104a 0x2de485850d0c9e 0x328c1b583170f91) (w 0x274c2ca8b00820b 0x224c3e481db062e 0x4143b487eb0cae 0x354054890b016e)) (q (w 0x29432782db053a 0x21f405081fd1376 0xb9c51840a181aa 0xc842b8885e814b) (w 0x3540508910820b 0x1efa050c0d5122e 0x354049884705ca 0xbc43aa41098142))) (q (q (w 0xa6450886568313 0x296444941eb863e 0x1fd43b883730532 0x7f60c183210802) (w 0xc9c449819d1979 0x1a64481434590c2 0x242c1a2831f007e 0x7f443083271496)) (q (w 0x35405488a505ca 0xd0419d864f03f6 0x7f608480a11376 0x291a1a2c2e50689) (w 0x224c43081cf0662 0x149c0f580a101aa 0x2a408489bb03fa 0x42617882748143)))) (q (q (q (w 0x28606a80a11221 0x7f60c180d10221 0x2d2050c0a10f59 0x1cbc16242758826) (w 0x19bc42a82e718b6 0x35442388a50676 0x1022178c3410142 0xd66303860b07ba)) (q (w 0xf2e0228101012d 0xf3c09c80f705b1 0xb5464280e10356 0xb9c62d8309086e) (w 0xb56330832917b6 0x211a1e6c02300e1 0x6b437e43cf81aa 0x8ec4138c6b123e))) (q (q (w 0xd2c1738999190a 0x35462d80e105aa 0x1ca216ac329027e 0x28ec21e43dd85ce) (w 0xf761ee8892886f 0xf3c05080d505aa 0x13562a2886085ab 0x272207cc47501f1)) (q (w 0xcdc664452b864a 0x15c635e8712866f 0x70a305c2eb11a5 0x1b4c06541c3801e) (w 0x54e19581528197 0x95230dc1cb1839 0x2fe42e342558d7a 0x150623d85408b8f))))))) (q (q (q (q (q (q (w 0x1f9a32bc63d1515 0x1af429346718652 0x1a1e3308c708a4f 0x12622c1c6bb0b05) (w 0xc7c606449988d6 0x1aee1778a908d33 0x28b237ec2950929 0xa2c34c47138a26)) (q (w 0x5fc02889028d33 0x35434b82e707ba 0x7bc1e780930142 0x196418a82f10d7e) (w 0x2a430082d5114a 0x224a028c0d510fa 0x624028417f9492 0x35426a4051879e))) (q (q (w 0x1441e786010142 0x626117817080a3 0xb561c385a3117d 0x211a178c50d15fd) (w 0x47a1e7ca3f1466 0x32d436b818d0b56 0x28c407d847b0696 0x13565198bf90c02)) (q (w 0x143664188a70a81 0x150648584791921 0xec408f44d589aa 0x1b5c0b580f90b47) (w 0xa1465a8ad906aa 0x28c407d8c4908f6 0x319207cc6010a82 0x11ec2b4416b88f6)))) (q (q (q (w 0x156e245855a8ad3 0x2b6422f819b0b45 0x151407d847b1462 0x1514637419b8ab6) (w 0xf3a0cdcbf90336 0x1a5c028884705d2 0xb9c26a80f8879f 0xf3c028863d0d2e)) (q (w 0xf3c17386970336 0xf3c028863d0a82 0x1a5c29a8b7280a3 0x28431e861f0d7e) (w 0x14417082e90c02 0x294443c40f995aa 0xba430080a10c7a 0x3e61748a3301f2))) (q (q (w 0x1afc48185cd0109 0x180405089170c7a 0x18f405b805105c2 0x1804050891705c2) (w 0x2efa042c6bf00a2 0xc0c54140b781fe 0x224c0ce80b70337 0x2184170808503d6)) (q (w 0x14430f891705b6 0x3e430080a10d7e 0x165459385cc810b 0x224c3b487eb1866) (w 0xd0418b81eb06d6 0xa741708085114a 0x242c48b80510d7e 0x1804050863d01f2))))) (q (q (q (q (w 0x171c2b580ac810b 0x2f2a05bc2e503e2 0x319c05b8355050e 0xb9451e82d702ea) (w 0x242c042887d03e2 0x28431e869701f2 0x2dd447a40858c02 0x354174863d1466)) (q (w 0x2bec1f740a1810a 0x19842648c210296 0xc743b88964816f 0x172c30388930fb6) (w 0x224a07cc29d0b2a 0x12d420c83ef155a 0x34434984a5098a 0x2dc430818301f2))) (q (q (w 0x1afc48585dd0aaa 0x198402882e1053a 0x39465740b7810a 0x14643e082cb12d6) (w 0x224c55f8aad0606 0x2f6c4858903092a 0x7ec54c80ff0202 0x1afc0a5c3290cc2)) (q (w 0x21419d80a1053a 0x2c00a867e879f 0x48c05b83ce8833 0x284042832917b6) (w 0xd04452833b0126 0x4040b989fc879f 0x11c45988a030272 0xb2a0b9c13f074a)))) (q (q (q (w 0x14541c188c10056 0xe94238854d0772 0xcdc1f483ed16aa 0x1a4c55e85fd07de) (w 0x21845ab84c91842 0xc245ed860102e6 0xae41383290cc2 0x24c05080850d2e)) (q (w 0xd0445283cf0676 0x2f6c09180b682e7 0x28414e86bf0296 0xd6205bc0850652) (w 0x195c38880410e9a 0x60c1b887670eda 0x144170829d0d7e 0x2c8a0a5c5550bba))) (q (q (w 0x21840ce84c90316 0x240c24a88930296 0xca4413829d0d7e 0xb2a0a5c099010a) (w 0x30941e88449006e 0x114c1f781391956 0x135c26284b509e2 0x3e4574868f0d26)) (q (w 0xb8435f813f0306 0x19842aa85dd104e 0x13741dd40f98652 0x21842648693179a) (w 0xd2c04b814b01f2 0x198419480b7069a 0x5cc049808500a2 0x2de050890b104e)))))) (q (q (q (q (q (w 0xdc4264817b1759 0x200418a877110c2 0x2dc452840d15a6 0x40c35f842d1216) (w 0xb8414e80850cde 0x5cc04980a100a2 0x2d542dd8236816f 0x17f42c483ef0b9e)) (q (w 0x163c62040f98cc2 0x13b41f789fd0a26 0x3e43478693098a 0x11c45988a0302e2) (w 0xd2c330813f074a 0x7d44608c5681f3 0x15c22b414b859a 0xe0c1f789af0726))) (q (q (w 0x153438986390a2a 0x11c459884f91406 0x52c4138417074a 0x13240c586930bfa) (w 0xd2c04b80f910c2 0x1984194802b069a 0x214300869700af 0x2dc05088270126)) (q (w 0x6fc4da889281f3 0x7841688203036a 0x157431c89030a9a 0x27f444284590a9e) (w 0x1a7434d84d70bae 0x25b439d83a508e2 0x1afc4ac87670ed6 0x144170829d010a)))) (q (q (q (w 0x3e445286590126 0x52e0508173016e 0x5c61d2847110d9 0x1a7434d84d70bae) (w 0xdc40fb876712da 0x13245d6817b0316 0x229432c814b10c2 0x10b441380b701f2)) (q (w 0x21433781030d7e 0x28402882e1053a 0x127205bc1730126 0x198401586d90d0e) (w 0xcec1a08855114a 0x1a5c0428601085a 0x2dc050863d1216 0x209c30080568057))) (q (q (w 0x3e66558b4080af 0xa08bc4f5022d 0xbc08b825d0d0a 0xc0c16580ed006e) (w 0x208c4498333102a 0x280c10c80f91206 0xe942388b3113f2 0x1d9c3b487570f66)) (q (w 0x10b44308959062a 0xb840fd866f0206 0xac02b88a50c4a 0x214050863d1216) (w 0x2dc34b86bf00a2 0x145411581b28007 0x114c18182cb1182 0xcd440a84f309de))))) (q (q (q (q (w 0xbe413818b03ee 0xbc44988230cd9 0xdc40fb87690f66 0x13245d6817b0316) (w 0x1afc21680570006 0xa74042866f0206 0x242c34b805105c2 0x28405b88270c7a)) (q (w 0xe05088f90056 0xd04452867117b5 0x22cc5d0402b8676 0x43c5d0402f866a) (w 0x1a7c45284d70652 0xb9448585dd15ae 0xa462b8cd280af 0x25b402b802983e2))) (q (q (w 0x2a404983710ece 0x40c35f8697085a 0xac52488930532 0xb9401788610306) (w 0x284042800310fa 0xa4485405780a2 0x21f417280570c7a 0x40c34b842d0142)) (q (w 0xe001808500a2 0x22cc46082290585 0xb62014c87d133a 0x6c428c405185ca) (w 0xb945f840578b22 0x57c05c8700810b 0x15bc63f85368143 0x17c08f40b78a9e)))) (q (q (q (w 0xb9c04980fb08ea 0xd2c0c6834d012e 0x209c4238093014a 0x1de4233405f81aa) (w 0x10743b88bdf18da 0x138c20083af0fea 0x6341aa8861023e 0x21f414280c901be)) (q (w 0x11d40848b4f1906 0x2a434b80fb1462 0x236441388250126 0xc5c32c884705ce) (w 0x17c45280d5122e 0x17c36981f280bf 0xc488809305ce 0xc0a02fc0d5108e))) (q (q (w 0x7cc48840b982a6 0x1ae406a80930006 0x211c06a86bd122e 0x35442382e701aa) (w 0x143456c405f80be 0x242407d847b0d4e 0x15dc56c40f9908a 0x20fa084ca3f08f6)) (q (w 0x4242b0873f146a 0xc34b8bf901f2 0x3e6174805f0c7a 0x18f407c8541108d) (w 0x774164405f80be 0x43e2ee835c81f3 0x14e431781410ce9 0x1d7c3f5870f03c2)))))))) (q (q (q (q (q (q (q (w 0x1fec3ff85110502 0x2b5c0e287c71002 0x20d407580dd0682 0x20cc0ed8715165e) (w 0x15542ee829d021e 0x19bc34b80c1108a 0x18f4299864f0d7a 0x43a060c72d02d2)) (q (w 0x1cb4422410f8aaa 0x29a41988833021e 0x20f442380c1105e 0x15cc47340c180be) (w 0x122c14e858315b2 0x2d9c07188ed11d6 0xff208bc6970c7a 0x193c35e81fb021e))) (q (q (w 0x42c44841418a66 0x22341928b628217 0x177414e8be51206 0x14cc0fd8c3d0216) (w 0x52e0458c188217 0x7640e48191002e 0x24444488481165e 0x54e5fc805f11d6)) (q (w 0x46c0e480f5183d 0x5ec2428b2f03b2 0x71417188e7111a 0x177414e824b17ca) (w 0x42c452834102a6 0x19bc0fd8c3d0282 0x2d9c299864f0d7a 0x2fe419086970c7a)))) (q (q (q (w 0x42e02f80c1022e 0xdf43d8848500fd 0x2b6c07a8cab0cfe 0x42c16481cd03ba) (w 0x7ec02f8bf9022e 0x240a03fc0c10a66 0x54c14e8583086a 0x1a5c31e8b670282)) (q (w 0x17c060811700fe 0x222424289788217 0x43c1bd884f0eca 0x7340ed81dd043e) (w 0x17c08b810b0592 0x3045b3853303f6 0x1fe03f86970c7a 0x1204181814b0321))) (q (q (w 0x42e5fc80e30592 0x240a08bc5530785 0x42c449811703ca 0x23b407182c90902) (w 0x3045b3807f0d06 0x1af402f86970c7a 0xe4441f407f8c9e 0x30603f88471086)) (q (w 0x320a085c39111d1 0x42e245810b01c6 0x23b407184811905 0x30403f805f0216) (w 0x242c2378c968217 0x42c36b8a2f11da 0x1fc337805f0d2e 0x5ac084410b8182))))) (q (q (q (q (w 0x42634b868316ce 0x506485846f1921 0x304085810911da 0x1fe02f866f00fe) (w 0x1f1a060c47f14b5 0x20fa084c0eb01ba 0x20f442388490182 0x2252085c05f00fe)) (q (w 0x2ff407a8bb90dfa 0xb2448281910116 0x23bc48980e3089e 0x28ac245855b0d72) (w 0x1a5c31e8b670d06 0x1aec486414b97f2 0x1fc085814b11de 0x11ec64b415380be))) (q (q (w 0x12141d9415f91d2 0x52c0a9855b02be 0x42c03f805f0d2e 0x54e35f8cba8297) (w 0x244436985c50d19 0x32ac481855302a6 0x13045c0880b01ae 0x1a5c31e8b670902)) (q (w 0x19640a0829101c6 0xb2462b8855114a 0x245c07183dd058e 0x1fc085814b11da) (w 0x18f401f407f80be 0x2e5c418403f8d7a 0x1fc02f883d108e 0x23ac01f88e681af)))) (q (q (q (w 0x18f45b3864b0c0a 0x1a5c439856911d2 0x38c2428c828217 0x35c03f85c30216) (w 0x18f45b3410b80be 0x23bc2b4855b11d2 0xeca0a0c69710e6 0x121408e887f0182)) (q (w 0x17c34b810b0282 0x472060c0d700fe 0x304476887d08de 0x17e02f807f01ae) (w 0x148a03fc29104a9 0x6fc2d28ca71286 0xc0c16540c18aae 0xb9c42340d78666))) (q (q (w 0x27ca02fc05f05d2 0x2c5a085c50f0b6a 0xdf208ec2910536 0x12cc56341418072) (w 0x54e2878c228297 0x1af42d089dd12c9 0x3a45ff8ba682bf 0x5ae1938a6882d3)) (q (w 0x110c41d80db06f9 0x5ce41d8bd081b7 0x22520c6c2911489 0x299c4ae81919772) (w 0x6ce1748311063a 0x1112073c0e702b1 0x255443940db81b6 0xba409741e585c2)))))) (q (q (q (q (q (w 0x9c4484412f90be 0x7ce00180d50c7a 0x7de07580dd0f95 0x87e00185c11225) (w 0x131c03e8c050605 0xcac61083ef1506 0x67405c8bc68457 0x224c0bd818310c2)) (q (w 0x674556822a846f 0xc7c190889310c2 0xc9c4a7424b8622 0x21840ce822a8503) (w 0x62c05c422b9126 0x6741a5894f0173 0x209c190824b10c2 0x224a166c893064a))) (q (q (w 0x632115c22b155e 0x8a4056418d837e 0x7c42b280ff0796 0x2b617281fb010a) (w 0x3fc15382290421 0x2140f88565015a 0xb7c054863d1216 0xa9e001891103f6)) (q (w 0xb22171c95d1741 0x58c47681d301d6 0x5aa195c2df054e 0x107c55a416b85ca) (w 0x19a41cd4337894e 0x32ac6498bf316ae 0x3a4193894f1842 0x167c3c5434d8986)))) (q (q (q (w 0xb9453b435d8b66 0x3743e0437b83aa 0xe8c4e7437d81d6 0x1c1c37487ab06ba) (w 0xdac0c081870516 0xe6e32786bd06da 0x21ec31e8c1510f1 0xb8a1d7c00301aa)) (q (w 0xb9417143b385be 0xb841d9887c85c7 0x17c5ec81e48767 0x239c0af88ea83cb) (w 0x7cc1ddc8ef10e6 0xc4402f8b610b82 0x7cc42b43c3890e 0x2ce41e183270b82))) (q (q (w 0xc9c192884e8787 0xf0e19483c2879f 0x1cd21eec527043d 0x23ac3b482f30fd6) (w 0x2bcc47788e70776 0x26ec32c834107ba 0x7ce2e081f28777 0x23ac19881eb1111)) (q (w 0xeec0f988ef10ae 0xc4402f85c11376 0x7941e188a50682 0x7962438a5b1672) (w 0x21ec43c8c3d0425 0x2f641c8887f0fb2 0x7ae02f82df05c2 0xba4087839111fd))))) (q (q (q (q (w 0x2432087c9ad10ee 0x101c2ee8385188e 0x18343fe85230096 0x16942ab81bf031a) (w 0x1ecc087890510fe 0x1db438887690fd6 0x26ec0f5829906e6 0x2422109c7310b82)) (q (w 0x1cc41c8887b07fa 0x84c489864f05d2 0x219a109c5c11376 0x2234448815f0e62) (w 0x17040c18213043a 0x876192831100be 0x21741ddc56715b1 0x218c42f8299033e))) (q (q (w 0xc9c10e83cf10b6 0x87618885c1090e 0x16942ab81bf0a45 0x1fac087890510fe) (w 0xa641b587690f66 0x43e2e081eb1376 0x244c480807f10f5 0x29e41c28b61021e)) (q (w 0x121c11d833901d2 0xd0418885c103d6 0x23fa087c21d114a 0x1fac206871f0776) (w 0x2bcc3b3876912da 0x219a1e1c65900be 0x216a1eec84d0662 0x1fac38f888d0662)))) (q (q (q (w 0xf7414e836b0ed2 0x19641a083110786 0x103438f88fe8787 0x1d9c3b4896d0fd6) (w 0x2d841e143dd8cb2 0xeec48643c3890e 0x2bcc3b3896d081a 0xf0c44a833110c6)) (q (w 0x17040f589bb090e 0x874452831100be 0x89c54b43c3821e 0x6e61c5851f0372) (w 0x89e0dc84651649 0x242461e8beb0a0a 0x208445b86590682 0x25b43ab81831202))) (q (q (w 0x1c6c3b487b30ece 0x21ec02f8af30ed6 0x1d0c3ba82710e62 0x1e2c4fd87850f46) (w 0x19cc25585ad0eb2 0x2bcc3b487eb178a 0x22dc46a8b0b1202 0x196408783c31226)) (q (w 0xc440f5821d114a 0x17c2e089bb085a 0x2d2c15e8378821f 0xde210ec573090e) (w 0x794087821d0576 0x193c38f410f96ee 0x15dc23b8ad883cb 0x43c34b86d7043b))))))) (q (q (q (q (q (q (w 0x159c24c4271953e 0xebe1d7887286f3 0x15dc2b38c7511e9 0xaf45db8bac8787) (w 0x24f432486b90d12 0xc4443a82e10786 0xca445284770cde 0x40c13883350332)) (q (w 0x1ff2087c10f00be 0x2d8408741998bba 0xfc43d410f88ee 0x5ca138c87710f2) (w 0x2a0215ec6390a2a 0x2ce447343c385d2 0x23a20cfc29d033e 0x21cc475819f0776))) (q (q (w 0x67e0f985c108ee 0xb5c452827f13a9 0x43c19d834114fe 0x72444841f385d2) (w 0x57c28e4017802e 0x193c03f801703de 0x7bc47f401785d2 0x9c432780171202)) (q (w 0x257407581eb03e6 0x299c1748b631672 0x17c2e08571021e 0x11dc0cf8423174e) (w 0x24ac15f8c26802f 0x27b43f68cc709da 0x108c22e857304ee 0xeec00b419f88ee)))) (q (q (q (w 0x2c8442b401788ee 0xc190831f1112 0x7ae2e08017020a 0xba42c18a3306ed) (w 0x216c42682e1053a 0x7ac211819f174e 0x170400b8321020a 0x11dc2b8810f00be)) (q (w 0x11dc34b83c2802f 0x84c0c84017802e 0x299c174818312ba 0x108c0cf8ba710c6) (w 0x43c02f821f11de 0x5c47d801708ee 0x2e9c0d98862820b 0x11dc10f88ef0846))) (q (q (w 0x1a5c1e18105002e 0x1bec1e6401788ee 0x110c1c789ca820b 0x2ddc00b41919076) (w 0xba40088156833f 0x35431e890882af 0x1bf444440d58006 0x2b2447388e91642)) (q (w 0xd40ab80ed01aa 0x1ae436782771466 0x26241748a6716c6 0x19bc087805f0206) (w 0x35623b8017075e 0x22920abc6cf16fd 0x21640d6896b038a 0x23dc62188f50f96))))) (q (q (q (q (w 0x2574075805f15be 0x27841748a6716c6 0x108c241819f02ae 0x5e087801701aa) (w 0x1a5c00b83791465 0x303a00bc0d5033e 0x294c00b40d58a22 0x43e1158860802f)) (q (w 0x6741a580b90595 0x224c1988827021e 0x1dbc3e840b990c2 0x236441288bb00be) (w 0x55e32786bd002e 0x2ad43ee82b701a5 0x1f041c9802c833f 0x158c2a483b7077a))) (q (q (w 0x14f2016c3a51662 0x284020810d03fe 0xdcc63681430ee6 0x1dc4377872b106e) (w 0x12bc3f487f50f76 0x43c0c1840101a2 0x17c1708553022e 0x193c35e88d9104a)) (q (w 0x141431e80170496 0x2aec0e980fc822f 0x45c43e82e502c6 0xd0c452802d1216) (w 0x240c413833b0682 0x23b40018911082a 0xbfa07ec471002e 0x78c1d1811d0926)))) (q (q (q (w 0x1c2c29e8aa30bc6 0x1af43ab87bb12da 0x1ebc18b863d0c9e 0x2364374877f0082) (w 0x55a08bc017104a 0x124408b87e9178a 0x17c41b8b1906d6 0x18f405485050d7a)) (q (w 0x29b208bc3170aa6 0x1e143b986e10082 0x1dbc5548bc5094e 0x1ecc3f586330382) (w 0x45c3b387690f76 0x154c05c88a5062e 0x236441288bb00fe 0x141400b864f0d7a))) (q (q (w 0x17c31e80a90a4e 0xb941938028822f 0xe244f8411d90fa 0xc0415c81070dbe) (w 0x107c24987dd033e 0xdb41cd81a3094e 0x25b43b8879b1546 0x1fa43fa87ef0eae)) (q (w 0x17c4d682550516 0x5c46c88251176 0xc5c054864f0d7a 0xb0c0f688c0820f) (w 0x73c15583310422 0x47445281071126 0x45c43e857b05ca 0x1414054852710c2)))))) (q (q (q (q (q (w 0x17c016890b0c7a 0xc48884151206 0x3f4238801711da 0x5c47c8017122e) (w 0x3c40a983ee8153 0x3f62b78511039a 0x2d5c31a86691345 0x3f446082cb1956)) (q (w 0x95a07ec3271842 0xa241488893064a 0x10043fa877106e6 0xb8407e88610306) (w 0x6ea07ec5e10ade 0x3f4083c87d05ca 0xcec1a088a5082a 0x193c35e805f0d2e))) (q (q (w 0x3f600b80031222 0x17c17082a710f9 0xe643e04117802e 0x2a8a08ec9ef1956) (w 0x114c48584d70c7a 0x1654238811d1662 0x1da44b687eb13a6 0x15bc35e8ca30ece)) (q (w 0x5c2f080031222 0x1a5c083811701fa 0x41e00b80031222 0x76c19888c10595) (w 0x15bc0838893167e 0x149c43080031222 0x5c07e805f022e 0x5c48b80a911da)))) (q (q (q (w 0xcaa054c01711f2 0x17c170887d0676 0x7b43e040fd802e 0xb2410880eb01ba) (w 0x2cc4282890a820f 0x109c22383850a42 0x41c0da8c670582 0xdbc48882890af6)) (q (w 0x5ac430818316be 0x21f416f847d0c9e 0x1dc42d780fd05c2 0x26b43f787b50fea) (w 0x17c05483b30622 0xce400b89170d7a 0x21f40b483b30476 0x11f416f805f05c2))) (q (q (w 0x3f600b88270152 0x24442bd82ab020d 0x318c485803f02a7 0xb2407580dd0f82) (w 0x3f44498a59039e 0xb841d9887d0622 0x245c02f869705be 0x56207ec0a9002e)) (q (w 0x218407484c3064e 0xdcc033817b0306 0x55e18f82910e92 0xb04290842712f5) (w 0x15ec08381b518ce 0xfc1b989110512 0x218448581830a0a 0xb8c1728169149a))))) (q (q (q (q (w 0xd04452815710fa 0x193c413805f0676 0x16bc07e80a908fa 0x1fbc3da87f50ee2) (w 0x245c35e831f135a 0x5a4430403f802e 0xdb443e818305ca 0x209c02f803f00fe)) (q (w 0x1dc407e80a908fa 0x1af418f89ad0fea 0x66a01fc017122e 0x5cc31b8427181e) (w 0xe3c1f7407f904e 0x2afc31b866b0886 0xc94556814b00fe 0x5c19d8341114a))) (q (q (w 0x18441df410788fa 0x974032816d0066 0x240e4822f055a 0x12942ca807f0a56) (w 0x244455489d3082a 0x21f43b4815f0fd6 0x8dc171813f06da 0x40c16683250172)) (q (w 0x245c23e86bd00be 0xfc449810701fa 0x792019c0a9002e 0x19635e829d1422) (w 0x242c2828beb0371 0x20942a7856315f2 0x2444054842d0c9e 0x1d9c4b6875700ca)))) (q (q (q (w 0x1ddc3b5873b0f66 0x12ac1e087410f0a 0x12c445d88d9178a 0x2bcc3b487eb1552) (w 0x245c35e831700be 0x1184553407f802e 0x1a7c31e84d71216 0x2be40dc40b98d36)) (q (w 0x2094282855317d6 0x1d5c054842d0c9e 0x1cec3d9876712da 0x1d043c287770ed6) (w 0x23645e284ab0782 0x1fac55484b11176 0xc5c02f8af30ed2 0x55e00b89170d7a))) (q (q (w 0x18dc212859307dd 0x242c15e8b1502e6 0x92412887e102ae 0x1054413807f0c2e) (w 0x2aa425280651222 0x1da43f589d30b2a 0x25b405c85d7062e 0xcc44308af30ece)) (q (w 0x3f401988a500be 0x11f401f8893020e 0x1af432780a9085a 0x43203fc017122e) (w 0x6e404f804d019e 0x18f428285530dd2 0x1fc1338b1d0536 0x1e2c3bb87410172))))))))) (q (q (q (q (q (q (q (q (w 0x2f1425887850782 0x1fac38d8aa90956 0x1dac3ab896d0f66 0x60c57987670ed2) (w 0x22ec02f833110c2 0x193c35e88d9104a 0xc5c032847d085a 0x224c0838033114a)) (q (w 0x245c07e80a9007e 0xadc559407f802e 0xbec2138381024e 0x2c54136817305fe) (w 0x209c412890b0bce 0x23643c285d71222 0x2fac113409f9176 0x1d0404f85050aa6))) (q (q (w 0x1e141e087770ef2 0x12ac5e284a50962 0x1fac38d80b91552 0x1dac3ab896d0f66) (w 0x60c57987670ed2 0x236441288bb00be 0x11f4216864f0d7a 0xcc452831700ca)) (q (w 0x2a401f8893020e 0x19600b891701fa 0x2e9c4a784270605 0x11f403f806510c2) (w 0x5c01f88930152 0x318c1ee815280cb 0x3ac06e8af30f82 0x73c19882c910c2)))) (q (q (q (w 0x19443e82e305ca 0x1a5c01988a5062e 0x2a448b86bd00be 0x240c01f889301fa) (w 0x18d406a4033802e 0x15d40ea852d1696 0x259c485403f872a 0x109c6558a071352)) (q (w 0x19e4252891d0c72 0x42c0a540658b52 0x244403fc56f0fda 0x1db43f5871100ca) (w 0xb8414883730ed2 0x21840c1803f10fa 0x17c083834d1126 0x2a423e86bd104e))) (q (q (w 0x5c48b80330bc2 0x1961a088a50676 0x281c04a80dd1955 0x1fc48881ef1216) (w 0xfc032887d05c2 0x193c35e882700be 0xcc2f080a908fa 0x5c47c8017122e)) (q (w 0x215406588f88067 0x5c47680031222 0x11c447c403f8066 0xc43e04065802e) (w 0x15fc3d440318596 0x5141f7812900da 0x131425a817d0286 0x22ec26b84f7094a))))) (q (q (q (q (w 0x1fe39280d111b2 0x25631e802d1215 0xa4430e857b10f9 0x1a2c1b4809f8512) (w 0x135c03f84f70ed2 0xc4420a86d30306 0x1a3432e85fe80ff 0x22c05785c50c32)) (q (w 0x13dc280816d09ba 0x1a459540a98da6 0x5140be85e50252 0x25b439286a30286) (w 0x15fc1b487670ed2 0x12d434583ef013e 0x242c05484a5098a 0x224c04a807f005a))) (q (q (w 0xc441948333114a 0x1b4c20a85f10196 0x209445d81030d2e 0x45c001891111b2) (w 0x4fc019803f00ca 0x23b402f80d10306 0xb600b88f9002e 0x15242dc88c10061)) (q (w 0x158c59883a50bda 0x32c049863d1216 0x40c0168861066a 0xc488803300be) (w 0xb6032801711da 0x1b4c2e2868b1409 0xfe19a80ca8063 0xac40448355142d)))) (q (q (q (w 0x27bc26983290576 0x934309827d0d2e 0xe406584150c3a 0x1b4c4668529160e) (w 0xc488856f0b7e 0xcc016801711da 0x902016c01711f2 0xc243b482190e8a)) (q (w 0xa642d281bf12ca 0x224c43e8661063a 0x41c42a802b114a 0x5c02f833b0682) (w 0xae35f802d0066 0x130431b89ff0cbd 0x1094186406588fa 0x9041c282190886))) (q (q (w 0xb8c43e81bf0182 0xc7411d813f0652 0x18ea03fc9030b4a 0x103448582bd08c2) (w 0x10b4413807f114a 0xb4032847d0982 0x1d143b3896d0066 0x240c01583710ed2)) (q (w 0x17c0c186bf002e 0x5cc546890a80ff 0xfbc30384250bba 0x16542de85cf0aae) (w 0xccc524869310fa 0x1db4388807f1126 0x17c0c1882706e2 0xb4032847d0982)))))) (q (q (q (q (q (w 0x240c01586bf0066 0x5fc43e402b802e 0xd9a03fc29d0532 0x21f419488a5038a) (w 0x1fc01582e10766 0xcc02f8183002e 0xc4493402b805a 0x244436984150196)) (q (w 0xb423e80650056 0x5c47c80170066 0x242c1d585468057 0x1ed42c287d50332) (w 0x148c2e988930352 0xe5c06b87c10aae 0x6d42ca8385071e 0x275c21386b910fa))) (q (q (w 0x253c349891114f2 0x3a45d38af105c6 0x21844818335007e 0x19bc216802b0c7e) (w 0xcc016806508fa 0xae00b88f9002e 0xb401588a111f1 0x1f1a015c0170066)) (q (w 0x264a016c00d000a 0x2b3442e4031864e 0xfe432885910be 0x100a02fc6530ea5) (w 0x1b344f34065895a 0x222c44886670127 0x199c4f34095912e 0x241c58288f30153)))) (q (q (q (w 0x142205cc0951486 0x21344408b8f0a62 0x16b405c40c1879e 0x332c1a240b980ca) (w 0x1b2c05440cb879e 0x205c61880a8819f 0x2dfa054c8251056 0x230c45b80d78d92)) (q (w 0xf3c5b140fd9176 0x41c08788f8820f 0x27d40d38928820f 0x286c41b410b80be) (w 0x2f9c427410f903e 0x2d6c179824f1666 0x32e1e780cb033a 0x23da08bc6cb13cd))) (q (q (w 0x8c447941538bb6 0x29d45814157879e 0x54c53382bf0392 0x283a0a9c3cf012a) (w 0x76c0ab85570b42 0x55e1e78a67036a 0x55c44b80cf1115 0xdcc3b487b30fd6)) (q (w 0x41c0ce8153053a 0xcec01580cb0182 0xb8406580c082a7 0x30619d802b02a6) (w 0x32e2b686290f31 0x28c00d83e516a5 0x1bbc3958113028a 0x100433c8a730f42))))) (q (q (q (q (w 0x32c01e84af01a2 0x6c1f18b5282a7 0x44c0a2843f0146 0x1fbc377872b0f36) (w 0x12bc06881530fea 0x100201ec0cb007a 0x1da449687eb14e6 0x12bc068803d06e6)) (q (w 0x3b42988c44807b 0x28e19289eb017e 0x54e4498b6110cd 0x225c4458c3513cd) (w 0x1004091864d13d6 0x12bc39287eb0286 0x7e00f805282b3 0xd240408165021a))) (q (q (w 0x1b943c287610dea 0x1c9c3cd843d06ea 0x27ac05c81230286 0x40c0a980a3064a) (w 0x4fc17c833b085a 0x19e42ca805f01a2 0xf8421e40a3895e 0x86405d879b0216)) (q (w 0x1c9c10081ff009a 0x50c08683090e46 0x2540b08165064a 0xa6c14e8a0901fa) (w 0x189c31486510146 0x10044fa86790c9a 0x1c640548463095e 0x5643b483730512)))) (q (q (q (w 0x30406882f9007a 0x282201ec02b0676 0x50c0a28161013a 0xdcc01e87f50e56) (w 0xac05481590ed2 0x30425780d10676 0xac0ac403d85f2 0x9941b9409581a2)) (q (w 0x30404a8769007a 0x2f64433403d8676 0x27633e80959126 0xcec01e82df05c2) (w 0x217c0498858807b 0x22da051c32710ca 0x24e45788c30126 0x2e654d837b10bd))) (q (q (w 0x2eec42c837b11e5 0x21ea05cc5af0172 0x2e605c88751776 0x2192060c37b120d) (w 0xc633388810062 0x220443285af0181 0x30632686670ce6 0x3f645d894910d5)) (q (w 0x1a6441289491011 0x2ecc5888b0f01fa 0x3f614882970532 0x2c0c45c86cb0d61) (w 0x115443a410b8596 0x57e57589e682a7 0x54c0af8b611101 0x141c285803f0cda))))))) (q (q (q (q (q (q (w 0x54e00e8244807f 0x23f448a827b1231 0x5ae33381699102 0x21820b6caeb0d61) (w 0xc9c432885f1292 0x19e20bfc2f9040a 0x3f602f80fd0b66 0x42c5b1818510c1)) (q (w 0x5fc0b583091526 0x5fc0b5830918b2 0x66620780b4830b 0x4e404b8079028e) (w 0x127c0078233002a 0x1c342eb86b70216 0x9145aa81b5007e 0x1d64037857f0ca2))) (q (q (w 0x8ec02986f30df6 0xc2410c809302d2 0x5fc0b5830b017e 0x6c0a9403f8096) (w 0x5ac1848219007e 0x66400a403f82fe 0x3b46108149028e 0x163c004800f012e)) (q (w 0xfc05c8a930506 0x44408684630096 0x1fd43f886ef0e96 0x324184842d0206) (w 0x8ec0b48185017e 0xfe0bf816b0616 0x6841228b891171 0x1e2c37f892900de)))) (q (q (q (w 0x8c01282448217 0x18a405d843b0216 0x2ecc06486730c56 0x9c2108928804b) (w 0x2d41c2804b0876 0x51c00a841307ea 0x25c0768c210292 0x163c004800f0342)) (q (w 0x8fc05c8a930506 0x24b40128595047a 0x44438b87190e8a 0xa2411d842d0206) (w 0x32418482190246 0x2a545d9830b017e 0x2ec3a2810a804b 0x14c08687170e32))) (q (q (w 0x9e3c586f70192 0x14e45c8b390f49 0x8d400a8275012d 0x1484029800f0466) (w 0x7412287470f6a 0x6410c804b0036 0x104c5758500803b 0x8d400a866d012e)) (q (w 0x14c00781af0466 0x1ecc29f85590a36 0x43438b87190f76 0x30840a48147003a) (w 0x6400080ed03d2 0x19cc3158627004e 0x86409181031866 0x1e2c39b80bf0192))))) (q (q (q (q (w 0x1dec0208a950f8a 0x2a6a000cbb30eb2 0x64c4038911025e 0x24007809701da) (w 0x405c8a930506 0x942318431085e 0x1d643e684d9152a 0x61405f803f1766)) (q (w 0xc24504815b02ca 0x2a40b480930616 0x129425384ad02d6 0xbe419d842d0206) (w 0x5fc13282890476 0x2a4c0b688b88003 0x165418c843c803b 0x1fac33a86790c52))) (q (q (w 0x12c0868719125a 0x51c00a8413016a 0x3b404b81350292 0x240078233046a) (w 0x32450680bf003a 0x28240c2815b02ca 0x5a454a830b0612 0x10b4081816b0152)) (q (w 0x40bf82f90676 0xa64144823b0056 0xf41488265052e 0x7666889188003) (w 0x57c012cc2f13cd 0xc2c184801d152a 0xcec01580c102fe 0xdcc3b487eb007a)))) (q (q (q (w 0x204c48340278002 0x23f448a89190b5e 0xfe32686670ce6 0x299c06481b50e39) (w 0x740128b6315d6 0x28c1858309152a 0xf419d802b007e 0x1dac39d87690fd6)) (q (w 0x9e013800106e6 0xfe04180810691 0x10625685b312ed 0x219442c811710c1) (w 0x2adc47c4053864e 0x190c17988748103 0x2462051c0810c92 0x28e0518881150a))) (q (q (w 0x2e645d8bb110d5 0x1bfc3b1803f00dd 0x2a5400e80b90f16 0x904010830b05f2) (w 0x14c18482190486 0xdcc3b487450676 0x22bc08b88c2807f 0x20c1a440b99176)) (q (w 0x33438281bd02ca 0x1e2c49486ff0ec6 0x8401f81b70172 0x48c10c82430482) (w 0x2a4029830b0612 0x1dac17c833b0056 0x18a41b987690e8a 0x16a4339862b0c9a)))))) (q (q (q (q (q (w 0x17c5d98041004e 0x41b987690fd6 0x5845044001807a 0x3443fa872b0286) (w 0x10f2013c265095e 0x1c6c3cd810d003e 0x5940a286f70e4e 0x3f4314823f06ba)) (q (w 0x9c02f84010cf2 0xac054816b0172 0x12bc06882f90676 0x99414b82990002) (w 0x10f200fc03d0522 0x19343148093071a 0x51402f840100d6 0x167c392892d0fd6))) (q (q (w 0x25dc3b485a90b5e 0xac00f83730082 0x12bc068803d0676 0x3941e240018002) (w 0x21945d480d9144e 0x19ac0188881105a 0x165a00fc6670cd2 0x2182013c08304e6)) (q (w 0xbe4193820517b2 0xf4401a8a668063 0x2fc0d78b551172 0xc2c18482c705ae) (w 0x2ae416f801f0062 0xc60b68080803f 0x30ba01fc58f16a9 0x4e424f86b315d6)))) (q (q (q (w 0xfc187816f0186 0x5a44ed82d70062 0x9c3be87208083 0x1fc4388879f0256) (w 0x20e0b084af0cf2 0x28c43e8a271525 0x153c041846315b2 0xc3c50482730c0e)) (q (w 0x48c0b0806900da 0x1cac3888143028a 0x16a433c87f50fe2 0xbe419d80a90082) (w 0x12bc068813f0476 0x22045ec89188083 0xb7c020866700d3 0x4170801f06b6))) (q (q (w 0xac19d803d0476 0x904010806e8003 0x1f4c013401f8486 0x1e3c37c801f0e8a) (w 0x2ecc032875913f6 0x299c012402180be 0x1bfc3ca4027952a 0x18241ef8409003e)) (q (w 0x90c12081b5004e 0x1fc438887f50e96 0xb5c01f8030803f 0x82013c02505d2) (w 0x7401385a9003e 0x2e41858309152a 0x9cc11d833b00a6 0x6a43c9401f84d6))))) (q (q (q (q (w 0x22cc53382c7006a 0x246417482d7064e 0x2822010c66710ca 0x8417c80a9003e) (w 0x6040c1802b0676 0x7e0008361030e 0x55405f80e50f25 0x72c263807d0c36)) (q (w 0x23f444b88651752 0xf3c33386690cd6 0x7408b819c8043 0xc241858107152a) (w 0x7c010801d879e 0x60c0bd833b0056 0x39433f40018002 0xc84015801c803f))) (q (q (w 0x7619d8001063e 0x4c416581d90789 0x72c1168307028e 0x225c4328ba90316) (w 0x19ac010882d11fa 0xac00e86670cd2 0xc7c19083110676 0x2fc07640018002)) (q (w 0x765338b6303b2 0x23e2010c0e51951 0x45c0fc402793ce 0x1b0435c833b004e) (w 0x31442e089188063 0xac018803d91fa 0xc4333803c8063 0x2382000c02b0002)))) (q (q (q (w 0x2364465802b019e 0x58a000c33b0002 0x8a417282c301ca 0x3fc028403190fa) (w 0xb2a018c87d0062 0x19b40fa82f11172 0x15542ab890b1206 0x2042eb86070062)) (q (w 0x474481403d827e 0x242c2fd85510b0a 0x153c52682e517ee 0x2c041eb85d4807f) (w 0x240c20485f905e2 0x1062aa85571216 0xfe02880ff007d 0x21f441b8a570081))) (q (q (w 0x1c443048607007e 0x19cc3fa87f10ee2 0x1b342eb85a90532 0x19bc4f38081004a) (w 0xfe44988d9104a 0x10632a83170056 0x14633989710079 0x1fcc4a581db086d)) (q (w 0x17244c084a700be 0x27bc31d854f083a 0x290c06488b90a22 0x16542e685a70b32) (w 0x1b34170829d00a2 0xac4f38031004a 0x236441288bb0cde 0x2602028c331027e)))))))) (q (q (q (q (w 0x324029c10f066e 0x17342d385991486 0x236441288bb0cde 0x144020406f8c02) (w 0x1064528655062e 0x58c54e81d300a9 0x23e2028c82705ca 0x163c12c40418082)) (q (w 0x2a742fd82a90b0a 0x73c52682e517ee 0x204300896510fa 0x23e44138025007e) (w 0x1dc4395814500ce 0x34458f84af0fea 0xac02088610306 0xfe4528655062e))) (q (q (w 0x29fc35984511311 0xba452888748083 0x20601f811700ab 0x19cc1ed827711e5) (w 0x22bc40b888b0b52 0xc5c47b829d1196 0x2a52041c2e10caa 0x2c244de40938662)) (q (w 0x20c11d88f705b6 0x78432a80410d92 0x45c04082e905ae 0xcfc19e833b007e) (w 0x9a01fc001114a 0xcec01f86b90082 0xfe015857c804f 0x19cc3fa820712f9)))) (q (w 0x219445588970b52 0xfc17082db053a 0x15e436a854f122a 0x20b4470866f14c2) (w 0x195418b803f8056 0xba416b81e1114a 0xac47e802b1232 0x103)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,842241855499788313),(1,8523751509),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,2039935),(14,75263454537269767147053208),(15,9224101706316073025670),(16,103365704130693),(18,77078245489485880061050992),(19,9408965446223895453721),(20,1116996074030211112),(21,127),(22,89070643503128),(23,1139547057515995293),(24,1116997173810274344),(25,2064511),(29,23575750731575332442406921),(30,500938018321203539014852500194890445848624),(31,190088112059927260373741992614099063337454364577218585),(32,1153061709118644414),(33,95668116070537),(40,77078171630432748792299689),(41,6428518516107315750530362359001417131664478636413775004205062),(42,16711942184),(43,126459139874987),(45,1031425481550143621),(47,14020102025497146990652),(50,114852675792884722775466044),(52,139646432911400),(55,1520376270644478542377325107365899627858694690977557495833),(63,139104864837681),(64,5152202512762226273746875515650073),(65,186345845762536053418206397102594077283862099160973337),(66,15503532182),(72,131953274978463),(73,123158054412445),(74,94561825554472),(75,95668115996806),(78,7010605022298843217960),(79,77380403125894093646209069),(80,351306061514465296),(82,1556633),(86,1117025214242603177),(91,886440030421528430956354789446),(99,945843343459516563),(101,316950432235930101265364885526),(105,118780098020886115820675078),(106,9224403485978308812934),(107,17114800369),(109,66498890031626627358892166),(115,66498779238544706290942085),(120,132506520928461),(121,218255071567890),(124,125906430623877),(130,14499483153443491807245),(132,959355791273533464),(140,55616823408919120069165201),(150,1116993873799061544),(153,17114611931),(160,887299847174111366),(165,1117021365549637845),(171,4237626191187328421031091554908645833555910684),(172,4649964019565795700142777335485105936013697044),(177,1116997173541937284),(179,74961960934116309865906216),(184,1071983720008499366),(185,8117540287063797284998),(186,12349391007),(190,703177749821822150881258446868),(196,619035913036677174703389114514),(197,1013405584475791494),(198,2596405951323175980146979886071816),(199,101166076862597),(200,8634067138275356352722),(206,1116995521924661276),(209,14462598659850205601798),(210,72844569817319787793203334),(224,107598235323386772274356229),(225,55616971036922052972101768),(227,8523427179288354660498),(229,102815948365981),(232,6789181034780523896965),(235,140200081875091),(251,123159597826197),(252,140754200297584),(254,84628054382817771708948502),(259,2335618995573978433653580048261663559955222230358682746905),(266,8560118009301034123409),(270,2040049),(272,122514613464146438346968994666926160584710),(273,65798611401359282513404559324264660998),(276,136350516002856),(305,108203214755541699262816303),(315,16711983288),(316,633901773896694388112871923930),(319,126455314186407),(320,117110539059357),(329,742796666782169733297973993489),(335,1067479570826682530),(336,11843386224801500274717),(338,1085464828586475654),(345,594281343343705720473332793508),(346,140754603065563),(362,7221379652282700511306904238661652),(365,316950433490434815010904711193),(369,136353737572521),(385,136351053029522),(406,1153060608666984621),(419,138555175706683),(427,41209800261077799398925799567938584601),(428,911225423405762961284088070160),(430,123315045777652445849600045),(446,136353737359509),(447,109412279795844),(448,950348591616016516),(449,1022406185653944452),(453,1459212463857246212),(456,136904701649080),(462,128657894621388),(463,1067478470241067140),(468,990909030104359060),(470,128108004524182),(484,1135036313546424476),(485,11678179472),(490,128657491853447),(493,156740737603354248414299183710452665414050221226517228568944254982),(499,9445818464106203160752),(503,136355147104460),(507,1139548161390157981),(508,96718788498665282201690137),(509,13503584176538450182190),(511,96718788444594050402025513),(512,14020102025499227365405),(514,9187523509729283571860),(516,184723389906960),(524,9224425999028039336070),(553,14899937427),(583,141303955308668),(587,124826092304153396034289690),(589,1153061707172241598),(592,107900466539568310081847304),(596,64079857580070582371893380),(604,77380587633873826204000444),(613,1139547060871864533),(621,192422991355934),(628,9445881521099397791878),(629,3006801),(652,1053968771944571042),(663,8671001163216125796516),(702,1144051210187161640),(710,633902377990552192322054242473),(718,13134563722822712401961),(736,16712081633),(738,1139547061341757658),(740,31571761305830683520184531125711044625),(742,1135043461647204461),(744,41875550224954581708901281488092561548),(756,1139532766214004890),(757,1085468676608802961),(762,846777896626495621),(765,1080995317913796782),(769,76171514163677233965932569),(773,140199075192976),(800,16711630906),(802,1148554810352271544),(829,14610172612439882014726),(832,139100904849436),(842,9445872500153832145069),(848,860289793879400594),(851,127005942374550),(854,1148555908185784470),(878,5192923331760871710534777691144220),(880,14647012050793696116740),(881,212522434562944746281378621978594027842483066687766532),(883,14610172612439882047494),(884,15089787958356128956422),(885,14351918195407746891782),(886,3514653),(887,3547417),(888,8412467489468834676836),(897,14462598659850004201478),(899,14794640053176776130566),(900,128452426897000134244384806),(904,3481969),(909,3449113),(911,114852675792889672457035836),(914,3416349),(917,3547421),(921,3252519),(925,3449129),(926,3547433),(933,3547437),(935,136354945835177),(936,1787975236655292420),(939,3383611),(952,3547457),(955,3252549),(960,1076457628526428294),(961,8302034753247350358161),(963,96718788214908819870162985),(964,1253439),(969,1144003375592931454),(972,309511609325692409054964686870),(973,3449173),(975,2596457946921479298736985873817625),(984,954852191243370580),(985,3416421),(986,3449189),(987,13171538285659498971196),(989,3383655),(992,136350314676356),(995,729666712316706840),(996,1117018605561937948),(997,123156175143044),(999,402911604041399708471387877294498717638662),(1003,8032775076166156777010240961347613),(1007,9335178538108174434461),(1009,140200283291802),(1010,137454725931218),(1013,3416445),(1020,77077913394053208400593041),(1022,111225898279995991730724909),(1026,517249969199395741771411336492162601959430),(1030,107598567378293647781240873),(1031,837765198806908986),(1032,911162558709718157057434427433),(1036,1324114368627269669),(1044,1153061707440677054),(1051,11806492700914516959249),(1065,2596457951153642117196160751337520),(1080,9445872512799558041644),(1091,69823915520289693616095378),(1101,633902076238838734267370274844),(1106,1523770),(1110,137453047685283),(1116,136350314700828),(1118,103366442459299),(1120,136350314766485),(1127,101165875511440),(1131,140200551514246),(1133,105015240040582),(1135,1085464828318040198),(1137,5172611207969905655086658834776198),(1166,1031445275444158674),(1169,14020102025498287636539),(1170,972878685320454280),(1171,9445872513899808170197),(1172,2150158270771006118228631549427716),(1174,3416405),(1175,11843224074871466770452),(1176,3481957),(1177,12544200349672429264915),(1178,136349642858537),(1179,1053968771944571045),(1180,1026915284316102803),(1183,77380144799411771899379857),(1184,3121473),(1187,584378427639960483573290868876),(1188,140204444623017),(1191,117110606168221),(1193,7708197100478522779962659396091940),(1195,3121467),(1196,96718788214908819870031897),(1197,122060287942854),(1199,137454121869525),(1201,122060287942806),(1202,96718788444592949615108121),(1204,1071983720276500646),(1207,77380144799411771899748512),(1208,3121521),(1209,1157562008733728868),(1210,9408924976504311513222),(1211,316950432973831391611973926944),(1215,140202900865211),(1216,2150158270771006118235229424582662),(1217,140754200207544),(1218,1044961020786016419),(1219,1139547060871897309),(1220,17181909208),(1221,141301472280660),(1222,2535558722512516134796365530431500),(1223,959351393092796563),(1224,954858789118541908),(1225,12617851028),(1226,1062975421309100196),(1227,136904567357624),(1228,103366442295443),(1229,117108324352147),(1232,5192893616968946801228202122682526),(1234,633898146455031147736273125552),(1235,101166412488854),(1237,2596457951153642108186760862728240),(1240,9445872508951536042110),(1241,1153061709319864540),(1243,140200081875097),(1247,139100570362019),(1248,103365704179860),(1250,8634058123378244501636),(1251,1153058409375269017),(1260,140200283259030),(1261,140200283406486),(1263,138001259675772),(1265,137454457495762),(1266,1153061707440439446),(1267,1153061709118447806),(1268,1148557009979449534),(1271,129757943210147),(1275,316950432235930115561029345305),(1277,14352044320389790793794),(1279,990910679573217485),(1280,1153061709118447803),(1281,123709756735686),(1287,7708197101385844351988185782779940),(1289,316950433490412284369659428912),(1290,1148557009174143198),(1292,12349391001),(1295,119859250946199),(1296,71334187369106840803901597),(1298,732891937394506636878170759173),(1299,104465954054307),(1300,9445818463005818880169),(1301,140754200305817),(1303,140754199969945),(1304,12752191641),(1306,16712007833),(1307,136901547073689),(1310,12349390995),(1313,125906699264148),(1316,16979959977),(1318,15503704233),(1319,9445872500152691040382),(1320,16711614633),(1321,2039977),(1322,17047036030),(1324,102816686645417),(1326,16980598910),(1328,140754200305848),(1329,1157564759191330942),(1330,17181909217),(1331,16711647396),(1333,117110606332057),(1335,2535603290470436162648534027829268),(1336,12544200349672429477908),(1341,139104932266008),(1342,14765695124),(1343,16711663766),(1345,102815948374164),(1347,995381289220677764),(1348,1121519465135415449),(1350,137454457340067),(1351,17181909176),(1358,1148519071727353990),(1359,2097401),(1365,124827900211156914381742130),(1372,1556615),(1373,12752191647),(1375,9224227824150619988131),(1376,1153045214564942032),(1377,1153054010859307228),(1378,1153061708514468060),(1381,9335119977568653639724),(1382,1148555360108077281),(1384,9445746397716004733009),(1388,16712007896),(1390,9187514477787997315222),(1391,123155771564057),(1392,1080995318115123374),(1397,141304358969456),(1400,1153060609606779037),(1402,141304359002360),(1404,732891939054749633958316810245),(1412,123157986246684),(1421,1153061708514549982),(1423,14020102025496744124445),(1428,316950432235930107864447950873),(1431,16711450772),(1435,1157556508693053598),(1436,16711983329),(1438,136904230404124),(1441,107599010100150317097525289),(1443,316950433490434824910536146980),(1446,1148541614534860998),(1447,11141324950),(1448,8892375602351109079176),(1449,212522434585259103273066868442397856799337966311882756),(1451,9224227824150619857043),(1452,9445872506202085826686),(1453,136901748433065),(1454,11843386224801500463164),(1455,4612235519708495192096),(1457,16711647380),(1458,1148557009912266936),(1460,1121513419298078868),(1462,136904768659640),(1463,17181909205),(1464,1153058408905744568),(1473,137454725947602),(1474,120960776315076),(1477,13134590746619634556964),(1480,38388006967746293205008420),(1481,9150625496539814051972),(1482,14020102025498623565884),(1483,136903493353641),(1484,140754200436949),(1485,17181909161),(1486,17181909145),(1488,1116996074030309522),(1492,1144042962843959422),(1495,140204578537635),(1496,140204444491945),(1498,1121517267790217364),(1501,1148555360108134625),(1502,14899912902),(1507,117109599535261),(1508,125906699354275),(1511,13134644792563942072356),(1513,9445872513900143796412),(1516,16711491641),(1521,324017471493959025096989576960657655802849748150435844),(1524,114857140193205128780554348),(1527,66497856833787026402918545),(1529,990909029164441747),(1530,8560118007651766509701),(1531,140200082006185),(1532,1507463),(1533,294039359974751091526189386406822727663676),(1535,7859263336088056529030),(1536,144296506903534699018170847171352025153540),(1539,14899789971),(1543,1126017015703838854),(1547,101166412365957),(1549,75566350083975525657149608),(1558,141304358961264),(1559,141303888199792),(1563,1153060609606656188),(1564,1148557009912176828),(1565,107599010140682712871411717),(1566,1080990369708310633),(1567,117109599527069),(1569,131956429094961),(1575,97018363203539180187713544),(1576,139654083911805),(1577,136355549028477),(1578,125906632155284),(1579,139100771778708),(1584,139103993389266),(1587,136350784594066),(1598,123156645060754),(1601,118759605084308),(1604,13134644787066249257001),(1612,9150292207075094143037),(1617,96718788498637245661945897),(1621,136354811125906),(1624,16711999641),(1625,136901815410841),(1626,140754200232089),(1632,101166076862611),(1633,1008892086827327573),(1634,1144003376062832766),(1635,8449581680389092704390),(1643,123157920161820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3144051c5c111f9 0xcfc01389190102 0xcec01588a5067a 0x13944ba40278002) (w 0x20636686b30d62 0x81c2ec88190f9d 0x1cf42cc88531356 0x1e405a40a98fea)) (q (w 0x218446f841b0326 0xf2c1f780611222 0x198c3328bb11576 0x96203cc2d917ee) (w 0x1d402883390c1e 0x237c1148ba1027e 0x3fc03c81630d6a 0x7ec2708abb0796))) (q (q (w 0x289c5fb823905b2 0x199433183ef05ca 0x2ec461780519222 0x2f8c3fa40759572) (w 0x60c58f84af0476 0x32407288b90672 0x2e8400c83d70592 0x20941f780990452)) (q (w 0x2ec41e580ff02c6 0xc5c33186650cde 0x7ec00088a5067a 0xb9416c8bf7144e) (w 0x240a03cc33b004e 0x2d60da81d5168e 0x1e65d888d900f1 0x1e41728a5111f1)))) (q (q (q (w 0x62c263893e80f3 0x27c02680708173 0xdcc086814507e2 0x1dc4377872b09ee) (w 0x12bc06587f508c6 0x21840c180d1163e 0x26437586f90172 0x17dc4f280ef0796)) (q (w 0xf5c20882e10d6a 0xfbc488887d185e 0x198c332882511b2 0x13840158ab9062e) (w 0xba43658a608177 0x306238845a817f 0x1ba065c4e10c6e 0x21842d488930662))) (q (q (w 0x34c029406f85b6 0x155410380a903c6 0x19ec39981a3067e 0x19cc3fa877106e6) (w 0xcf418b829d05c2 0x2a60b8890a80a7 0x175c3528ad10c11 0xdcc0bd80530152)) (q (w 0x1fd43f887710e22 0xb84270806f0ce6 0xb6c43084c7053a 0x198c1f783d70c9a) (w 0x21f419d80bb0cca 0x22ec41288d900f2 0xcf419f8027017e 0x2a600088a5062e))))) (q (q (q (q (w 0x2e5421985c91301 0x1da43f5805f0cea 0x242c0bd855506e6 0x116420583a509f2) (w 0x209445d863708c6 0xa7417083d711b2 0x193416d8861098e 0x240c45c80f8819b)) (q (w 0x242c1ed81f51726 0x19cc02981e105a2 0x3fc066806f0152 0xb8414e82db0196) (w 0xfbc43e80bb07ae 0x2fc45d882511b2 0x1994326833b09c2 0xcf418b80270cc6))) (q (q (w 0x1e400088a5067e 0x13f42fb818a80a7 0x14c47c406f8d6a 0x23dc2bb86448153) (w 0x2a602980a905d2 0xb6c42c80930105 0xba416b81e110ea 0x14c054860111f2)) (q (w 0x9c326833b00f2 0x4452833f067a 0x209c337805080a7 0x8c1ae8b5280a3) (w 0x1fac0a2843f0cee 0x1c6420f8725125a 0x12bc06881fd0f32 0x2be46448b528047)))) (q (q (q (w 0x1fbc395873d0f6a 0x1c8c0a140798fea 0x260420f8129092e 0x240c03c86770b36) (w 0x2bc4d280f10a9e 0x8c23184ff09ee 0x1eac06884af09b6 0x2e438386e910c2)) (q (w 0x279407783cb0132 0x1ad42fb85f31216 0x18d419d802b09c2 0xcfc19e83170c9a) (w 0x209c46c88251176 0x198c1f7841107ae 0x14443e88f90cca 0x9c19d88f91222))) (q (q (w 0x1b0435c8001114a 0x14c1b1836506be 0x1044263806e8047 0x8c05f81f880a3) (w 0x8e02986b90d82 0x1384028804513c9 0x314401f40518d9a 0xac45483170b82)) (q (w 0x23f417482d703c2 0xcf419f89190056 0x9c32680231152 0x619d802b0002) (w 0x23641f783d71301 0xfba011c8bb104a 0x1994488886100a2 0x1b0c47c40278cc6)))))) (q (q (q (q (q (w 0x405f88fa807f 0x102028c001122e 0x1064f488f90d86 0x1062029c02b14ba) (w 0xcec029406f8026 0x1b1c527405180a2 0x1e619a8a4e80a7 0xfba037c3d500dd)) (q (w 0x20e61b868f0b0a 0x30dc347858500dd 0x1ac4348849b0127 0x2ee0ed89948153) (w 0x21c2066c6c30151 0x218447c831d0d8e 0x2f6443f40cf8622 0x27a447c40d3922e))) (q (q (w 0x51404d80a081cb 0x1bbc39581fd0286 0x246204dc0d10306 0x286028802b14ca) (w 0x344377809b0225 0xc4c18a889a8137 0x28447e40f18622 0x50a050c0510056)) (q (w 0x246207cc18301a2 0x24ba028c0510056 0x123c02840fd883a 0x6050802b0002) (w 0x1c0a028c71b03f9 0xa6461740a1820a 0x17c40241059126 0x131c4b7410780ca)))) (q (q (q (w 0x42e35785ef00de 0x9a087c47109fd 0x199c35941118d82 0x16a43e485cc822f) (w 0xdac0c08106823b 0xd3c08b410786da 0x28843c08154822f 0x287c4498cab00fa)) (q (w 0x16a42e6810101fe 0x1fac33980cb0b2a 0xfbc1b584c70ed2 0xc43318601053a) (w 0x279c01386b51052 0x45c4528655104e 0x42a013c86109c2 0x2e425b83ef0cc6))) (q (q (w 0xc6413818b127e 0x1f643e82e50051 0x13f403b80b304bd 0x1734252889303b6) (w 0x19cc33a85950b52 0xa741b587690fd6 0x19540c580311222 0x9c452835111ae)) (q (w 0x218403e8827022e 0x47401e402789c2 0x218417c8667069e 0x175c5d786b6807b) (w 0x1c442e483590176 0x17c4fd878d0eda 0x2e5403288bb11b2 0x224c28889ef0a9e))))) (q (q (q (q (w 0x195433985950b52 0xa741b587690fd6 0x62c5f7405f8002 0xd4c1a888d7027a) (w 0x364288813300be 0x224c52180c91182 0x19d42d485cd094a 0xf445286550ce6)) (q (w 0x1da43b687eb0e22 0x30bc366829d06d6 0x401584e1004e 0x23e4430807d104e) (w 0x1ae408889e6804f 0xd4401888d6807b 0x218441384e1007a 0x1b0448888f90d72))) (q (q (w 0x21d2013c027007b 0x9c48b405f99ae 0xc63668030804f 0x244414c85a91425) (w 0xf42708a9d0062 0xb945fb8861104e 0x23e4198889310fa 0x218419388a50caa)) (q (w 0x30bc56140658002 0x19d42d484a51222 0x328c3b487eb0ce6 0x23e4015803d09c2) (w 0x224c03280010caa 0x218419388a50662 0x1de3668ac480cb 0x9e0138065122d)))) (q (q (q (w 0x2fa202fc0bf00bd 0xa642d4836b1282 0x21d44a488f70d82 0x402f80bf1612) (w 0xd3c16b405f804e 0x17c529884c80cb 0x1b041ff405f804e 0x2d8c0d5801e80fb)) (q (w 0xc9c1848b5714ce 0xba45fc8667069e 0x16a45ae8786803f 0x229432a8b3d11ee) (w 0x35c54f86b9003e 0x2162059c001017e 0x17c05980b9817e 0x2fc013405f804e))) (q (q (w 0x2032013c05f11f6 0x30e436e405f8aaa 0x2ce3638681109e 0x1b1c03c80bf10c1) (w 0x23e203cc02b004e 0x1abc31d844d1312 0x12f403780930b0e 0x2974578868f186e)) (q (w 0x1e401f83350056 0x9e03c8859004e 0xfe197834f0151 0x209c27080311539) (w 0x43a018c86117ee 0x1fc43888609080e 0x104c27e40798ce6 0x1abc33183ef098e))))))) (q (q (q (q (q (q (w 0x2a7403c85d7056a 0xa64413818b09c2 0xc462989110b52 0x2fdc45280950caa) (w 0x218401483270662 0x9c17082df10fa 0xc601382df14c2 0x2f6443a407991f2)) (q (w 0x9c170803100f2 0x21f401788608063 0x1abc226863a805f 0x1a3c03780930b0e) (w 0x2bc419a84d1097a 0xbc5ec8b65109a 0xac01880d314ba 0xbe01382e105be))) (q (q (w 0xb22018c4710f05 0xc422981510452 0xa42708a9d08e2 0x209c43e8bf70316) (w 0x9c17082df10c2 0x1b2c43a402991f2 0xb84017802917b2 0xa841b64027804e)) (q (w 0xe7c004829e8053 0x2aac12c402f8a4a 0x224a018c3030f2e 0x1be1448947013e) (w 0x24cc20f80f30445 0x5f40fe892d0872 0x1d5c392871b05f6 0x43b387690ed6)))) (q (q (q (w 0x1e632a84af01a2 0xc0c12c81b10471 0x24e31d83ad01fe 0x107421580310871) (w 0x187403783390126 0xfcc03c83690512 0x4fc000807707e2 0x236441280d10306)) (q (w 0x2c6c01384af1176 0x106c04c835109c2 0x229432a882709d2 0xf5c48b89e7069e) (w 0xa2c00d86e28063 0x26c1b48113028a 0x1e843b886ef0e56 0xc431882b70872))) (q (q (w 0x3440c1800107ae 0x12bc45d88d9104a 0x13a404c8027122e 0x279c1a788a5104e) (w 0x3bc02887268037 0x187403383ad028a 0x3440c1828900de 0xf9433b4031895e)) (q (w 0x1e439287eb028a 0x12bc06881830ed2 0x1cc25440518caa 0x24c16780ff04a6) (w 0xc430e8339075a 0x245c09f842d0206 0x98417d40318512 0x1fa43fa87570136))))) (q (q (q (q (w 0xda401885950cee 0x20940c1800100a2 0x26425788bb11b2 0xc648b88a50caa) (w 0x18c43cc80ef0181 0x6c1f784290062 0x138458d8917004e 0x106c4f3834f06a2)) (q (w 0x8a00dc82709d2 0x19dc14681290b36 0x1fac1b4817d01f2 0x1f0c3de87710e56) (w 0xe8443e8903016e 0x26941dc857b0ade 0x60c00083c707d6 0xc632a84af01a2))) (q (q (w 0x1ecc12c8b431125 0x146449b87bd0362 0x153c2b780b71206 0x19e281890b0c3a) (w 0xbe307802f16a1 0x4cc2f5887d00ce 0x116c1d082cf05a6 0xc41f784291406)) (q (w 0x13dc46d80ab014e 0x229400d846309fe 0x175c48580990836 0x2eec56684e9069e) (w 0x209c013842d13ce 0x19e2708b1b122e 0x19dc13085810045 0x1fac1b482fb02fa)))) (q (q (q (w 0x26402887570e4a 0x18c420f87170e32 0x17dc3cc81fd012e 0x279435a80ef0202) (w 0x209406881830002 0x12bc45d88d9104e 0x199432684e11636 0x1da039c667114a)) (q (w 0x19941f7828907ce 0x1cc35584e11636 0x24b45384079804e 0x1e41b4876900a2) (w 0x403988d70132 0x209c41280d10306 0x245c25788bb11b2 0x14633388a5004e))) (q (q (w 0x2bc1f385d70061 0x65c48583b10132 0xfac08083a51342 0x13dc22d845907e2) (w 0x1044028846309fe 0x199c33288a507de 0x4fc08180670c6e 0x138458d8917004e)) (q (w 0x1bb40e086e28063 0x6843ad875d0f6a 0x96410c823905f6 0x1bc04f83390606) (w 0x3440c1813f0002 0x245c25788bb104a 0x9a40114067914a 0x5f433b85810252)))))) (q (q (q (q (q (w 0x1fac17d82fd0a76 0x1da43ab87bb0e4a 0x240c03383690ece 0x15ec2b783a110fa) (w 0xfac4d283b90a9e 0x41e383d707e2 0x245c25780d10306 0x8e22988a51216)) (q (w 0x24c49b83390589 0xb3c017861d0ade 0xfbc214813308b6 0x236c05580a70046) (w 0x106c23184ff09ee 0xd441a785d70132 0x2eec56684e90036 0x9c09f842d13ce))) (q (q (w 0x18942708b1b104e 0x6e01886210c3e 0x2bc1f385d70045 0x65c1d880990116) (w 0xfac08083a51342 0x116c22c83f307e2 0x118c20884ff09ee 0x199c332805107de)) (q (w 0x187c310801b0c6e 0x138458d80310c4a 0x2444013813f0206 0x9e425a80768037) (w 0x8e52e84e11636 0x6e488801b0056 0x2b02017c8d70101 0x150c09940318826)))) (q (q (q (w 0x10a42518137180e 0x195450088a480a3 0x245c36080290c9a 0x18ea014c1830002) (w 0x224c14c836901fa 0x20c34684a50666 0x17ec1e985850b16 0x13844f486af06a2)) (q (w 0x180406881830002 0x9c00d802914ba 0x79c38440678056 0x2604494806f8436) (w 0xccc449806d00d6 0x3e40a281270252 0x1da43b6872502fa 0x15fc347807f06d2))) (q (q (w 0x175c2fd8585094a 0x229404c86af09ee 0xd3c46b841709c2 0x19c23180e506a2) (w 0x3440c180011216 0x6c0148a5d0c02 0x209c412802b004e 0xc2033c8bb11b2)) (q (w 0x1441f7403189c2 0x235c1a783530062 0x1abc2fc882713d2 0x1abc2fc898709c2) (w 0xa452e813f09c2 0x19c01580270036 0x4428c81328037 0x128c35983050d42))))) (q (q (q (q (w 0x16dc2e2842909ce 0x4634889b31362 0x1d200dc01b11f1 0x28a2012c0250cce) (w 0x238c2f783ef0822 0xb7c5fb88271052 0xc62bd87f88053 0xbc16286670671)) (q (w 0xa4157820b0556 0xa641382df05ae 0xd4c46b88df0061 0x209c43e813f0052) (w 0xa6013801b05c2 0x5140be8221087d 0x1d5c395879b05f6 0x1fbc318841f0842))) (q (q (w 0x19dc53787e90fea 0x235c45280990caa 0xa42ca8025069e 0x401580d3095e) (w 0x21f401380d10306 0x2364413882505c2 0x8c300801b1176 0x13842c640238056)) (q (w 0xf8c050402597ee 0xdbc0a2817d051e 0x2d7c3fa87710e56 0x26432a8b1f1652) (w 0x941a788d7114a 0x60c00084af18a6 0x2364413882501a2 0x162c50a40259222)))) (q (q (q (w 0x10e420e84e10c76 0x12d426283ef094a 0x24a42ef806e8053 0x4a4035806d1302) (w 0x3e40a2817d024e 0x43d0879d0e56 0x15fc01480d10306 0x129426284b507de)) (q (w 0x236441280d10d1a 0x244403f890b1176 0xd3c4528a49012a 0x297402088d70132) (w 0x8c01280d30056 0xb7c170887d004e 0x1aba014c01b104e 0x29740148ae109c2))) (q (q (w 0x9c015802501a6 0xb8443e82df17ee 0x12a2011c01b0046 0x2540e781d1147a) (w 0x10b4081865516be 0xb7c0c1813f0002 0x9648882e110fa 0x8c014c74f10f9)) (q (w 0x8e47c801b05c2 0x2e2c09381291801 0x1ecc2d280f905aa 0x1ef404a872b125a) (w 0x14ec2bf82590f86 0x175c2fd858f15c2 0x1ab428283a10d5e 0x153c45289030772)))))))) (q (q (q (q (q (q (q (w 0x16c01b81e105a6 0x83c10b834f0032 0x1294488858d01da 0x69416480af014e) (w 0x242c11484ff09ee 0x114c044841700c2 0x23e42708a9d0e9e 0x22ec5fb802308c6)) (q (w 0x21f4412882711b2 0x40c00d82df05c2 0x9c068813f085a 0x8e36688f88037) (w 0x22942d4834f02b1 0x245c2578b1f0cf2 0x24443f5802b0d8e 0x60c1b687690046))) (q (q (w 0x23e406880010d72 0x22942d4809c8047 0xb8416f89f70f3e 0x260411286e2805f) (w 0x98c09283e305f6 0x3e40a288a50a9e 0x2fd404c801906de 0x1dc43958a5906ae)) (q (w 0xf2c0b187570f76 0x2d7c3f487f5012a 0x18a4316841f0802 0xb6401786310c46) (w 0x209406881830002 0x21f416f88bb11b2 0x85a017c4af05c2 0x2541548061075a)))) (q (q (q (w 0xb4c05a8b5f083a 0x2294012865513ee 0xbc1a786a911ae 0x1ae40c180011216) (w 0x21f416f8bf7104e 0x34c0158c2f0d9a 0x6c01182e10d8e 0x94452402f804e)) (q (w 0x7c4526834f11ae 0x1b3443e8827005e 0x8c17086c701a6 0x1baa012c0270036) (w 0x296437c88a502fa 0x41414c828f00e2 0x1ed41b7814505aa 0x1fbc3b8872b0f36))) (q (q (w 0x240c2e686790fea 0xdc1df854f0aea 0x8a416480ed0032 0x114c04c8061082e) (w 0x9423184e1153a 0x1b3461780d3095e 0xac21681030d8e 0x3440c1813f0002)) (q (w 0x236441388250d72 0xb8443e82df17ee 0x23e4013801b0046 0x6200dc0bf0033) (w 0x294c00c402381ae 0x12bc2d08976804b 0x191c4b986030d72 0x11dc13b8ad916ca))))) (q (q (q (q (w 0x60c47b80251886 0x8c00d802b004e 0x21d200dc01905d2 0x6c5ec82e1017e) (w 0x1fbc08340198032 0x43dc87b50ee2 0xac05189188037 0x12d45d440238032)) (q (w 0x9634886950b7a 0x22a2013c1fb0af9 0x225c32a84af02ae 0x168402f871f0cf2) (w 0x2ce41c88907121e 0x220403e87690fd6 0x1ae4247801b004e 0x41748a6515b2))) (q (q (w 0x245446188e11056 0xac48c84730046 0x6401588fd0032 0x417080688003) (w 0x2d5a000c02b0032 0x21840ce8c99069e 0x199c18f83210622 0xc2a00cc317114a)) (q (w 0x7c1a7884f003a 0xc5c45286670032 0x10b40818321063e 0x3b200dc0010622) (w 0x276c01a80bd003e 0xba45338b63114a 0x40c00d8917068e 0x6e0008311085a)))) (q (q (q (w 0x4188805311f1 0x4067802b0036 0x1b0c01f401d8036 0x6c0158a5d003a) (w 0x22941898aca803f 0x1f7c3478c39003e 0xc443618691097a 0x740158a5d0002)) (q (w 0xd3c066401f8036 0x29740008311003a 0x2162011c02b0036 0x229418983150166) (w 0x6c52e8001003a 0x6e011801f0056 0x843c980d916c5 0x246c18f88970396))) (q (q (w 0xac48c80010622 0xfdc47e401d8036 0x6c48c801d14ba 0x94196401d8056) (w 0x225c4ef831114c6 0x2194190891b063a 0xac00d8001003a 0x7600d802b11fa)) (q (w 0x2974078848f1231 0x7445483171236 0x6015801b0002 0x2d3200dc6cb16e1) (w 0x11f447c401d88d2 0x130c47c401f888a 0x2ffc00088ed003e 0x23b441382e501d2)))))) (q (q (q (q (q (w 0x239200fc87d0002 0x2e5c00f80011762 0x21d2010c01f05da 0x21cc011c2e90036) (w 0x7e00f80210002 0x138403b8b1b0295 0x965e984b88043 0x8647c802111d9)) (q (w 0x65a013c0011222 0x116c27d81010162 0x23e423484e109ee 0x1da43f58679094a) (w 0xa6436085a906e6 0x224c18e8103004e 0x23b421188610306 0x30b4013c9170002))) (q (q (w 0xce41a78a26805f 0x209c17182e502e6 0x1da43f58679094a 0x16a436d837308d2) (w 0x1ae401786010532 0x224c18e8917004e 0x23b421188610306 0x83451e40278002)) (q (w 0x185460782c918ce 0x132c34585ef0a2e 0xb9431d80ad0022 0x22c01284230d2e) (w 0x196c41384e9055e 0xa45708a148023 0x2fdc32d84e1124e 0x4447c887d05ca)))) (q (q (q (w 0x21f400088ed004e 0x21f40138af5003e 0x2e6c4394011803e 0x1a5c4c580010022) (w 0x445b7801f8002 0x7c1768b96804b 0x9436588750022 0x8462940118022)) (q (w 0x43438d876b06da 0x3bc19d81c30096 0x7b44d38a2702ea 0x3ac06e81830f82) (w 0xcc416488610192 0xb8c17281cf0032 0x4448b800111da 0x21f40088a4910fa))) (q (q (w 0x25640258c4e803f 0x5d4077833b0386 0x1f040f689a7144e 0x32407580dd0306) (w 0xc941648861114a 0xb8c17281cf178e 0x21f4008800111da 0x17a2008c01f0d72)) (q (w 0x294c008401f89ce 0x9600088730043 0x3152013c1cf165d 0x257c0c4402981aa) (w 0xa414080dd181e 0xa619281db18aa 0x8400880230049 0x8607f898e8023))))) (q (q (q (q (w 0x111a011c6631705 0x3a4213802588d6 0xc65d788ac805f 0xe407484230049) (w 0xc426187cb129e 0x96266894f0846 0x173400c803d17f5 0xbc2208903122e)) (q (w 0x164412d82a5187a 0x77c0a685030b0e 0x8c3f2898f0c76 0x31c00980ff0cc6) (w 0xc40128007001a 0x2d8c4a789930846 0x12ec26780e9027e 0xb9460b4007899a))) (q (q (w 0xe0c1748bf88033 0xe45b440238f82 0x145c01188f9165e 0x841ce86630c76) (w 0x133425d84c301d2 0x1e2118007029e 0x1e00380e914f9 0x212a010c5af141d)) (q (w 0x8e01588f10002 0x199c1a782e91835 0xbe17489da804b 0x276a018c7770f21) (w 0x148a01ac2ef01f6 0xde2d8824707c6 0xe631c85170321 0xf61cb838f1389)))) (q (q (q (w 0x271a01fc5af0f6d 0xfc64440418aee 0x1ecc3f58952807f 0x1ecc0df802080a3) (w 0x9bc01d40538fd6 0xdac101820902ba 0x101201dc73d0ee2 0x2f64008405b8ae6)) (q (w 0x1a603d80e680cf 0x1ae17e89570ce5 0x182a036c0011085 0x1be17580f50232) (w 0x2422038c02b121d 0x1b2c36a890f0006 0xc515806c8007 0x6c038400391ea))) (q (q (w 0xba447a800311d2 0x16a440840039216 0x1c636289b280db 0x203c4ec802b1059) (w 0x2340438047008a 0x743e54073811e 0xb41aa80011322 0x1140068b4f05ba)) (q (w 0x124023800f000a 0xbe4047808d010e 0x143c297400580e6 0x14cc49b400d83b6) (w 0x762a58002801f 0xa016c5330bf5 0x15ac00140458ace 0x1262af8002808f))))))) (q (q (q (q (q (q (w 0xa039c5650005 0x2a34001407583e2 0x1e60e3800280ef 0x9fa03dc8870005) (w 0x278c001407f8a66 0x20e4b480028103 0xa043cc610005 0x2934001408b8d4e)) (q (w 0x2160428002811b 0xa012c5330049 0x14cc56e40039962 0x15e2998056811f) (w 0x1ec4174801b0f95 0xac3c987c10002 0x24e00280968037 0xe0204ac00511ad))) (q (q (w 0x1446f4097800a 0x26e0028c0e8133 0x5ca04ec005198d 0x1406d409f800a) (w 0xa600280288143 0xf2051c0050281 0x4448a4005800a 0xb7c17b88450056)) (q (w 0x2bac5cc403d83f6 0x1ea053c8fd11ee 0x1ee03a8081084e 0x320a054c00111c9) (w 0x63c3e540ab88f2 0x45ce883e815b 0x23e4015848f11ca 0x19e0fd8066815f)))) (q (q (q (w 0xac2478b6f015d 0x26140fb40af91f2 0x15cc1ca8447057e 0x23f2059c42304ee) (w 0x11b405940b58056 0x11b402286488167 0x1d4205bc2e9008b 0x1cec28d87d715f2)) (q (w 0x1dac25887b30fd6 0xb844b289770ed2 0x2ee190829d0b42 0x1b04003885915be) (w 0x10b405788af1196 0x19c43a85530a0a 0x29c05988f3016e 0x29e05480b50d2e))) (q (q (w 0x2a60538003107d 0x23e17a80f5011d 0x2a2059caeb0169 0x7540ee87cb011e) (w 0x102054c0a7107e 0x20fc17a88f70166 0xbc19c4041814e 0x73c63e80f500de)) (q (w 0x29c41f80af0cde 0xd419c402f8582 0x1ae43e58be903b2 0x1fbc0178b9d011e) (w 0x2e445e788fd0f6a 0xc44053883f0cde 0x2bc02085a1036a 0x330a017c0a911e6))))) (q (q (q (q (w 0xbc001406f97d2 0x2b2017c0a7107e 0x20fc17a802f1982 0x1bc33c402f814e) (w 0x50a037c0af0622 0x1b8449486e70252 0x49c3c4806a811f 0x190432a808f0572)) (q (w 0xb2419284af0192 0x222c58485d90bbe 0x322430381b5070e 0x1c4461d8bcf0a36) (w 0x1fbc3f8872b0f6a 0x1b04621806f0fea 0xbd440b88af1196 0x68418880a7107e))) (q (q (w 0x16842aa860103f6 0x14140178041015e 0x11ec4cb406b91e6 0x20fc17a806b00df) (w 0x1c19c406b814e 0x2e4416b88fd069e 0x7340e481a911e6 0x239407182c9036a)) (q (w 0x2bc337804100d6 0xc44053883f05ea 0x20fc0018055005e 0xbd4535402f814e) (w 0xbc0708b6280ab 0x2292035c0a7107e 0xfc47e8655004a 0xc8c00180411722)))) (q (q (q (w 0x2164479888b095e 0x1f2c6598bc9117a 0x266405781b500d6 0x2394544887505ea) (w 0x29c41f802f00aa 0x20fc17a802f058a 0xc42044025814e 0xb22017c3d90716)) (q (w 0x9447c403185ca 0xaa41518092804b 0xb9c06f80aa807f 0x20e400088c68083) (w 0x23e23e802480d7 0x92053c6cb0049 0x11fc01240a98da2 0x2b636380248157))) (q (q (w 0x92057c6d30049 0x130401240b38916 0x2de36a8024816b 0x9205ec4c90049) (w 0x1b3401240bf8986 0x31e26280248183 0x92064c4bf0049 0x138401240cb8822)) (q (w 0x33e26f8024819b 0x92068c4150049 0x12cc01240d38912 0x35e25a802481ab) (w 0x9206cc1950049 0x13ec01240db89ee 0x9627c802481cb 0x20e2073c0b50d21)))))) (q (q (q (q (q (w 0x23c03540ed8002 0x33458d406b81a6 0x3c6054898881df 0x2362035c06b11b2) (w 0x2c406d40f396de 0x32406d40b181ca 0xcc47040cb8196 0xce03588d9014e)) (q (w 0xbd4076406b81e6 0xcc547806b118e 0x4419403391b2 0x20e03a808280d7) (w 0x2ea01dc0330075 0x3545d440338066 0x35448e40bb8192 0x2a7c47640ed884a))) (q (q (w 0x148c017860c81e7 0x1a3207cc7111262 0x16bc33c40fd816a 0xfc03c82b28203) (w 0x5d4213827d0132 0x204041804900f6 0x109c3c9404980ea 0x2ac61f80690142)) (q (w 0x22f43c940698662 0x1e4a03cc9990bea 0x46c090805901ea 0x16617a80b3198a) (w 0x941e48a870ba1 0x5e4048806f076a 0xa1403f83550112 0x45453f808b169e)))) (q (q (q (w 0x26fc004864914aa 0x72416480e3016e 0x1e4192833100b2 0x2617a80b30c8e) (w 0x5ec17a80b3124a 0x219405f8068804b 0x9442580230306 0x109c04b402582f6)) (q (w 0x18c069811e80b3 0x1a606c811e80c7 0x233c031405d80ba 0x3ec17580d300ba) (w 0x18e173806e80bb 0x154c02f81bf0941 0x1bc004889680df 0x15dc0258915053a))) (q (q (w 0x12340018a35023e 0x233c001c1e11102 0x241c0ba808901ee 0x26dc015891900c6) (w 0x364049400985ce 0x29450c82850006 0x18c48382e701f6 0x10c03440038012)) (q (w 0x10e16982850126 0x59a025c05d10f9 0x1d417281750132 0x18e43e891100e6) (w 0xb9403a80470429 0xac48c808d012a 0x2cdc2e98b5880d3 0x2fcc00e838f000a))))) (q (q (q (q (w 0x31404384cb0752 0x11c15982290582 0x196c024802b10fa 0x194034803f0672) (w 0x234171817517ee 0x23b400382e5010a 0x180401580011232 0x211c43e807500c6)) (q (w 0xdf401840058096 0x128a00ec1ed0416 0x132c01c403182de 0x108c00f863b0a2e) (w 0x37404d813708d6 0x196c0328175000e 0x7c09682c8803f 0x5d4032803f0672))) (q (q (w 0xb9400e800705c6 0xac000891911da 0x76025884710fa 0x24c030812d041d) (w 0x24645fb801d02ea 0x7643e82e50056 0xf4c09d80ff1335 0x196c62b863b001e)) (q (w 0x1f8a007c427000e 0x276c4bf80c300ae 0xb04213800f0672 0xb9400281d50452) (w 0xb8c0158919000e 0x12c423800111da 0x6c0eb81cf10fa 0x7b41be80190592)))) (q (q (q (w 0x4476802b1232 0x21f4025884705ca 0xac44b4005803a 0x32d44494007814e) (w 0x20cc44980b31066 0x2dba003c893000e 0x1ac4448897014e 0x224c01580070206)) (q (w 0x27415d8b6c800f 0x3e2b9848300b6 0x6605a8077013d 0x28c450c80090085) (w 0x7606982e700ba 0x6200fc0d30085 0x3b200cc42308d6 0x3040774039811e))) (q (q (w 0x256c1d380da807f 0x2d45c280cd015a 0x34406080da8087 0x460088830808f) (w 0x16a403689710cf1 0x12e00088408093 0x54005801306fd 0x16e015890680af)) (q (w 0x1a030c02b1229 0x3400340638666 0x1960ed8006801b 0x11a034ca7b108d) (w 0x1a023c0d7019e 0xf451b406b96b6 0xf60308067108a 0xb2033c00111d5))))))))) (q (q (q (q (q (q (w 0xf4488402d850e 0x2864004801e807b 0x211401e82e7014a 0xcc4003400980ce) (w 0xf60ec8006803f 0xce2033c325000d 0x2a0c003406f8476 0x1d655f800680e7)) (q (w 0x1a03bcc3f000d 0x9c00340298052 0x1ee4e08006804f 0x1a03fc23b1271) (w 0x94003407980f2 0x9603f8cc0800f 0xe54221800d0175 0x1da43f5871f120e))) (q (q (w 0xc8444083f90156 0x219452a884b11e2 0x193431b86b9002e 0x2fc0748bb4801b) (w 0x112c05182ca80ff 0x2fc0748077084e 0x1de055801f00fe 0x8c32a8b470089)) (q (w 0x16c01580031236 0x2d8c0da80650622 0x1ae41748027165e 0x9e05b80610152) (w 0x295421680030045 0x1c7c02d40458056 0x1da431d87eb0a22 0x21943c983f90846)))) (q (q (q (w 0x374075884b001a 0x11447880e300ee 0x29544408655062e 0x1ae4013802b1236) (w 0x9e05b80610152 0x16c28185570065 0x3421180290c76 0x1dc02a88651096)) (q (w 0x1c03386b911e2 0x2204054891b1186 0x9c452806b0056 0x1e2003c0b700c2) (w 0x1c216802305ea 0x9c45280670056 0x191c0598022800f 0x1e00382e91306))) (q (q (w 0x1e00380a7151d 0x1a006c03d00b1 0x6c3e3400785d2 0xb2a013c0130016) (w 0x239a006c07b001a 0xac00140298096 0x9e00a80268007 0xce424800111dd)) (q (w 0x14201ec06301cd 0x1160df85af0646 0x14a025c02b10c9 0x29c5174051863e) (w 0x12e05c804a80a7 0x374075801b0211 0x12c430401b81c6 0x10e04780428097))))) (q (q (q (q (w 0x248a02ac31f0201 0x2ac07840598636 0xbc1ef898c80b7 0xdcc512806d0f9e) (w 0x1ce43e9883700fa 0x3144028831f0ed2 0x8c170805b1236 0x40c14a882b0002)) (q (w 0x22042ab8007037e 0x246410e891514aa 0x6c15f8984805f 0x15cc007839516da) (w 0x40c01789070046 0xc425400f9232 0xe52a8919001e 0xa007c0bf0095))) (q (q (w 0x29c5ce4017802e 0xac00080031062 0x104025402390fa 0x21cc0538982805f) (w 0xac001887d0046 0xb7c17a80108047 0x8c015800310fa 0x8e074804a8023)) (q (w 0x106057804301e5 0x10400080d300d1 0x87402385c48083 0x10402340438082) (w 0x25c0208458808f 0x2c00a801306fe 0x2e066803f008e 0x1c2009c00110e5)))) (q (q (q (w 0x2e021800b018e 0x2e005802b0005 0x5642085571089 0xa006c00d0889) (w 0xd3c001403f819a 0xac4c580f28083 0x11e05680028087 0x16e423821d1089)) (q (w 0x5a01ac035002d 0x1b041fc401780a6 0x186235896280a7 0xa031c6670005) (w 0x199400140658cc6 0x1b6361800280d7 0xa038c5ef0005 0x1ac40014077814e))) (q (q (w 0x1ee359800280f3 0x12a001c6af0005 0xcd4025407d81be 0x20605e804a80ff) (w 0x65a00fc01f0095 0x4fc037404b827e 0xc016807a80df 0x1e60208078805b)) (q (w 0xc2030c03f00c1 0xfc001403182ee 0x1804000805a8007 0x20e01f8bbc80f7) (w 0x29f2042c0010085 0x2260118087801e 0x27fa00dc0750035 0x3c00640758192)))))) (q (q (q (q (q (w 0xa2006c023003e 0x240a007c07d0046 0xbd400b401f800e 0x21c01440179206) (w 0x260a007c017001e 0xac014801780ee 0x1bc416240239206 0x320c036806f01c2)) (q (w 0x28bc01a8a19004a 0xba4011805d08f6 0x240c015800f003e 0x36047800c801f) (w 0xdca00fc0fb00c1 0x1e2011c7710076 0x1fd4010402580c6 0x6fc14880230f72))) (q (q (w 0x1fc3484021863e 0x8e52e80470102 0xa60008007108d 0x74014800d0085) (w 0x1940388002801b 0xee0348848806b 0x2400a86c10041 0x26007842d0002)) (q (w 0x2400ac0890085 0x52004c01d001a 0x2600e800900f6 0x245c006c07716dd) (w 0x7401180090066 0x20c404480128013 0x2a7a004c01d0012 0xbc49a801380ee)))) (q (q (q (w 0x12a004c0110012 0x35401880e50162 0x32c01a802700d6 0xfc0308423011e) (w 0x102427583fa802b 0xdc2ce805f04da 0x1d2c3da82930482 0x1ff402a87f50fde)) (q (w 0x11436080490fa6 0xc7414881bf095e 0xec01485a50aae 0x3c004805b0002) (w 0x860218001003a 0x2c488401f803e 0x22942eb80248017 0x1fac38880590c0e))) (q (q (w 0x211c02987690eda 0x155c5b786c1053a 0x19c00d40238b42 0x6d445280730082) (w 0x1c7c50780590c9a 0x1da43d987eb00a2 0x8c03b884700a6 0xc842ab85a10d82)) (q (w 0x8e03b8c2e8037 0x9a012cb6f1221 0x92013c06b00ca 0x7c00d8023002a) (w 0x560048021001e 0x5e16f80171269 0x13c02680f90ed9 0xa440df818d06e6))))) (q (q (q (w 0x1dc61785a50aae 0x11c01e401b8d72 0x1e003891714ba 0xb200cca5d0031) (w 0x640018585007e 0x2c52e80fd0c02 0xc7400d8b6f122e 0x5c007842d000e)) (q (w 0x5401d81830042 0xe0088009003e 0x1dc5cd400780ba 0xc0038001108e) (w 0x3400240018086 0xac000800303f6 0x2001c7e50003 0x9c00140018072))) (q (w 0x108c041807500ae 0x6000808f0056 0x40428013108d 0x1d0056) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h48 h58 h60 h90 h91 h100 h107 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u101 (R u71 Z1997 71) 101),Z2859⟩,⟨⟨(R u7 Z304 7),Z3998,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),Z2262,Z3193⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4154,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,Z1473,Z2487,Z3382⟩,⟨(R u32 Z764 32),(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1034,(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z339 7),Z4060,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1205,(R u101 Z2320 101),Z3236⟩,⟨Z598,(R u32 Z1516 32),(R Z2566 u58 58),Z3446⟩,⟨Z811,Z1765,Z2764,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1098,Z2154,Z3096⟩,⟨⟨(R u65 Z422 65),Z4100,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u90 Z1331 90),Z2367,(R u32 Z3279 32)⟩,⟨Z656,(R u32 Z1557 32),Z2630,Z3524⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),Z2791,Z3789⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3977 u60 60),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u7 Z1132 7),(R (R u107 Z2222 107) u123 123),(R u121 Z3138 121)⟩,⟨⟨(R u90 Z480 90),Z4130,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u32 Z1411 32),(R u107 Z2414 107),Z3321⟩,⟨(R u7 Z719 7),(R u32 Z1614 32),Z2678,Z3610⟩,⟨Z917,(R u37 Z1911 37),Z2815,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z996,(R (R Z2033 u36 36) u48 48),Z2883⟩,⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R u100 Z2267 100),Z3200⟩,⟨⟨Z564,Z4158,Z564,Z564⟩,(R Z1495 u89 89),(R u57 Z2497 57),Z3388⟩,⟨(R Z780 u48 48),Z1732,(R u101 Z2736 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1049 u5 5),(R u121 (R u107 Z2102 107) 121),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z363 71),Z4064,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1220,Z2336,Z3247⟩,⟨Z609,(R u90 Z1533 90),(R Z2588 u122 122),Z3456⟩,⟨(R u65 Z840 65),(R u100 Z1846 100),Z2768,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1104,(R Z2168 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2371,Z3295⟩,⟨Z683,(R Z1579 u27 27),(R Z2644 u123 123),Z3531⟩,⟨(R u90 Z895 90),(R u101 Z1892 101),Z2796,Z3806⟩⟩,⟨⟨⟨Z261,Z3983,Z261,Z261⟩,(R u7 Z1141 7),(R u107 Z2250 107),(R u121 Z3149 121)⟩,⟨⟨(R u90 Z485 90),Z4135,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u91 (R u90 Z1424 90) 91),(R u107 Z2427 107),Z3328⟩,⟨(R u71 Z733 71),(R u32 Z1627 32),Z2682,Z3615⟩,⟨(R Z938 u27 27),(R u101 Z1934 101),Z2830,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,Z2051,Z2903⟩,⟨⟨(R u71 Z330 71),Z4013,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 Z1193 32),(R u37 Z2278 37),(R Z3207 u122 122)⟩,⟨⟨Z569,(R Z4162 u60 60),Z569,Z569⟩,Z1500,(R u121 Z2523 121),Z3408⟩,⟨Z797,(R u100 Z1750 100),(R u101 Z2745 101),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1058,Z2128,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),(R Z4090 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1229 u96 96),Z2349,(R Z3259 u123 123)⟩,⟨Z631,(R u90 Z1543 90),(R Z2593 u122 122),Z3500⟩,⟨(R u65 Z856 65),(R u100 Z1854 100),Z2772,Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3964,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1116,(R u107 Z2203 107),(R u57 Z3110 57)⟩,⟨⟨Z453,Z4122,Z453,Z453⟩,(R u91 Z1375 91),Z2375,Z3302⟩,⟨Z697,(R u91 Z1597 91),Z2648,Z3545⟩,⟨Z902,(R u101 Z1899 101),Z2800,Z3826⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1148 7),(R u107 (R u100 Z2254 100) 107),(R Z3179 u58 58)⟩,⟨⟨Z494,Z4139,Z494,Z494⟩,(R u90 Z1434 90),Z2473,Z3351⟩,⟨(R u71 Z745 71),(R u32 Z1631 32),Z2686,Z3619⟩,⟨(R u91 Z952 91),(R u101 Z1939 101),Z2836,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3926 u48 48),Z35,Z35⟩,Z1023,(R u100 Z2056 100),Z2909⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,(R u32 Z1197 32),(R u101 Z2304 101),Z3232⟩,⟨⟨Z593,(R Z4166 u60 60),Z593,Z593⟩,Z1508,Z2537,Z3433⟩,⟨(R Z807 u96 96),(R u100 Z1754 100),Z2755,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R Z2140 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),Z4096,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1254 57),Z2361,Z3264⟩,⟨(R Z647 u69 69),(R Z1550 u96 96),Z2616,Z3509⟩,⟨Z868,(R u100 Z1866 100),Z2784,Z3783⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3973 u48 48),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1125,(R (R u107 Z2217 107) u123 123),(R u57 Z3118 57)⟩,⟨⟨(R u90 Z472 90),(R Z4126 u60 60),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2404 u43 43) u48 48),(R Z3315 u96 96)⟩,⟨Z704,(R u32 Z1609 32),(R (R Z2672 u36 36) u60 60),Z3591⟩,⟨(R u90 Z907 90),(R u37 Z1906 37),Z2807,Z3830⟩⟩,⟨⟨⟨Z288,Z3994,Z288,Z288⟩,(R u71 Z1161 71),(R u107 (R u100 Z2258 100) 107),(R Z3184 u58 58)⟩,⟨⟨(R u107 Z526 107),(R (R Z4150 u48 48) u60 60),(R u107 Z526 107),(R u107 Z526 107)⟩,Z1447,Z2483,Z3372⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2691,Z3642⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),Z2843,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u101 (R u71 Z1999 71) 101),Z2862⟩,⟨⟨(R u7 Z305 7),Z4001,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),(R u100 Z2263 100),Z3194⟩,⟨⟨Z546,(R Z4155 u60 60),Z546,Z546⟩,Z1475,Z2488,Z3384⟩,⟨(R u32 Z770 32),(R u101 (R u65 Z1704 65) 101),Z2722,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,(R u121 (R u107 Z2093 107) 121),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),Z4061,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,Z2325,Z3237⟩,⟨Z599,Z1520,(R Z2567 u58 58),Z3451⟩,⟨(R u1 Z814 1),(R (R Z1787 u36 36) u43 43),Z2765,Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1100,(R Z2164 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z424 65),Z4101,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 (R Z1335 u89 89) 90),Z2368,Z3291⟩,⟨Z675,(R u32 Z1562 32),Z2632,Z3525⟩,⟨Z891,(R u101 Z1889 101),Z2792,Z3792⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3978,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1135 7),Z2223,(R u121 Z3142 121)⟩,⟨⟨(R u90 Z482 90),Z4131,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),(R u107 Z2415 107),Z3322⟩,⟨(R u7 Z720 7),(R u32 Z1615 32),(R u100 Z2679 100),Z3612⟩,⟨Z921,(R u37 Z1912 37),Z2817,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z997,(R u100 Z2048 100),Z2884⟩,⟨⟨(R u71 Z321 71),(R Z4010 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1184 32),Z2268,Z3204⟩,⟨⟨Z565,(R Z4159 u60 60),Z565,Z565⟩,(R Z1496 u89 89),(R u57 Z2499 57),Z3390⟩,⟨Z788,(R Z1734 u36 36),(R u101 Z2738 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u121 (R u107 Z2106 107) 121),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),Z4084,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1221,Z2339,Z3252⟩,⟨(R Z625 u5 5),Z1534,(R Z2589 u122 122),Z3458⟩,⟨(R u65 Z843 65),(R u100 Z1847 100),Z2769,Z3754⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z1112,(R Z2169 u122 122),(R Z3103 u123 123)⟩,⟨⟨Z441,(R Z4118 u48 48),Z441,Z441⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2372,Z3296⟩,⟨Z685,(R u91 Z1590 91),(R Z2645 u123 123),Z3534⟩,⟨Z897,(R u101 Z1895 101),Z2797,Z3818⟩⟩,⟨⟨⟨Z264,Z3985,Z264,Z264⟩,(R u7 Z1143 7),(R u107 (R u100 Z2251 100) 107),(R u121 Z3150 121)⟩,⟨⟨(R u90 Z486 90),Z4136,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u91 Z1428 91),Z2432,Z3330⟩,⟨(R u71 Z739 71),(R u32 Z1628 32),(R u100 Z2683 100),Z3616⟩,⟨(R Z943 u27 27),(R u101 Z1936 101),Z2832,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,Z2052,Z2906⟩,⟨⟨(R u71 Z331 71),(R Z4014 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1194,(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨⟨Z572,Z4163,Z572,Z572⟩,(R u32 Z1502 32),(R u121 Z2525 121),Z3425⟩,⟨Z799,(R u100 Z1751 100),Z2748,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1060,Z2130,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4092,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1232 u96 96),Z2356,(R Z3260 u123 123)⟩,⟨Z632,(R u90 Z1544 90),Z2594,Z3501⟩,⟨(R Z859 u89 89),(R u100 Z1860 100),Z2773,Z3776⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3967,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1119,(R u107 Z2205 107),(R u57 Z3111 57)⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u91 Z1384 91),Z2377,Z3304⟩,⟨Z701,(R u91 Z1598 91),Z2651,Z3583⟩,⟨(R u90 Z904 90),(R u101 Z1901 101),Z2802,Z3827⟩⟩,⟨⟨⟨Z285,Z3990,Z285,Z285⟩,(R u7 Z1149 7),(R u107 Z2255 107),(R Z3180 u58 58)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4147 u48 48),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u90 Z1435 90),Z2480,Z3352⟩,⟨(R u71 Z746 71),(R u32 Z1632 32),(R u100 Z2687 100),Z3620⟩,⟨(R u91 Z954 91),(R u101 Z1940 101),Z2837,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3928,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,Z2057,Z2910⟩,⟨⟨(R u7 Z335 7),Z4055,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u32 Z1199 32),(R u101 Z2310 101),Z3233⟩,⟨⟨Z595,Z4167,Z595,Z595⟩,Z1510,(R Z2562 u58 58),Z3434⟩,⟨(R Z808 u96 96),Z1755,Z2758,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R Z2141 u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z410,(R Z4097 u60 60),Z410,Z410⟩,(R u90 Z1325 90),Z2362,Z3266⟩,⟨(R Z649 u69 69),Z1553,Z2617,Z3510⟩,⟨Z871,(R u100 Z1867 100),Z2786,Z3784⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3974,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1126,(R (R u107 Z2219 107) u123 123),(R u121 Z3132 121)⟩,⟨⟨Z473,(R Z4127 u60 60),Z473,Z473⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z2407 u43 43) u48 48),(R Z3316 u96 96)⟩,⟨Z705,(R u32 Z1611 32),Z2675,Z3593⟩,⟨(R u90 Z908 90),(R u37 Z1907 37),Z2808,Z3832⟩⟩,⟨⟨⟨Z290,Z3995,Z290,Z290⟩,(R u71 Z1163 71),(R u107 Z2259 107),Z3186⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4151 u48 48),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1469,Z2484,Z3373⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u100 Z2692 100),Z3644⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z2855,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z993,(R u101 (R u71 Z2000 71) 101),Z2880⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2265,Z3198⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1476,(R u57 Z2490 57),Z3385⟩,⟨(R u32 Z772 32),Z1712,(R u101 Z2729 101),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3933 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z343 7),(R Z4062 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,Z2329,Z3239⟩,⟨Z602,(R u90 Z1531 90),Z2573,Z3452⟩,⟨(R u1 Z823 1),(R u107 (R u100 Z1799 100) 107),Z2766,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1101,(R Z2166 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z428 65),Z4102,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2369,Z3292⟩,⟨Z678,(R u32 Z1563 32),(R Z2641 u123 123),Z3528⟩,⟨(R u90 Z892 90),(R u101 Z1890 101),Z2793,Z3794⟩⟩,⟨⟨⟨Z188,Z3979,Z188,Z188⟩,(R u7 Z1137 7),(R (R (R (R Z2244 u36 36) u43 43) u48 48) u60 60),(R u121 Z3143 121)⟩,⟨⟨(R u90 Z483 90),(R Z4133 u48 48),(R u90 Z483 90),(R u90 Z483 90)⟩,(R u91 (R u90 Z1422 90) 91),Z2418,Z3324⟩,⟨(R u7 Z722 7),(R u32 Z1616 32),Z2680,Z3613⟩,⟨Z924,(R u37 Z1915 37),Z2824,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u100 Z2049 100),Z2885⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 Z1187 32),(R u100 Z2269 100),(R Z3205 u122 122)⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,(R Z1498 u89 89),(R u121 Z2516 121),Z3401⟩,⟨Z791,(R Z1735 u36 36),(R u101 Z2740 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),Z4086,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1224,Z2346,Z3253⟩,⟨Z626,Z1535,(R Z2591 u122 122),Z3469⟩,⟨(R u65 Z847 65),(R u100 Z1852 100),Z2770,Z3756⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,Z1113,(R u107 Z2197 107),Z3105⟩,⟨⟨Z444,(R Z4119 u48 48),Z444,Z444⟩,(R u91 Z1372 91),Z2373,Z3298⟩,⟨Z687,(R u91 Z1591 91),(R Z2646 u123 123),Z3540⟩,⟨(R u90 Z899 90),(R u101 Z1896 101),Z2798,Z3820⟩⟩,⟨⟨⟨Z267,Z3986,Z267,Z267⟩,(R u7 Z1145 7),(R u107 Z2252 107),Z3155⟩,⟨⟨Z488,(R Z4137 u60 60),Z488,Z488⟩,(R u91 Z1429 91),Z2464,Z3337⟩,⟨(R u71 Z740 71),(R u32 Z1629 32),Z2684,Z3617⟩,⟨(R u91 Z945 91),(R u101 Z1937 101),Z2833,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1021,(R u100 Z2054 100),Z2907⟩,⟨⟨(R u71 Z332 71),Z4015,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1195,(R u37 Z2294 37),(R Z3210 u122 122)⟩,⟨⟨Z574,Z4164,Z574,Z574⟩,(R u32 Z1503 32),(R u121 Z2529 121),Z3427⟩,⟨Z802,(R u100 Z1752 100),Z2753,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1067,Z2135,(R u121 Z2939 121)⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,(R Z1233 u96 96),Z2358,(R Z3262 u123 123)⟩,⟨Z635,(R u90 Z1545 90),Z2600,Z3505⟩,⟨Z864,(R u100 Z1863 100),Z2780,Z3778⟩⟩,⟨⟨⟨Z179,Z3970,Z179,Z179⟩,Z1123,(R u107 Z2211 107),(R u57 Z3112 57)⟩,⟨⟨(R u90 Z469 90),Z4124,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u91 (R Z1388 u89 89) 91),Z2380,Z3307⟩,⟨Z702,(R Z1603 u96 96),Z2654,Z3587⟩,⟨(R u90 Z905 90),(R u101 (R Z1904 u69 69) 101),Z2803,Z3828⟩⟩,⟨⟨⟨Z286,(R Z3992 u48 48),Z286,Z286⟩,Z1151,(R u107 Z2256 107),(R Z3181 u58 58)⟩,⟨⟨(R u91 Z522 91),(R Z4148 u48 48),(R u91 Z522 91),(R u91 Z522 91)⟩,(R u90 Z1436 90),Z2481,Z3353⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u100 Z2689 100),Z3632⟩,⟨(R u91 Z958 91),Z1957,Z2839,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,Z2064,Z2911⟩,⟨⟨(R u7 Z337 7),(R Z4058 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u32 Z1200 32),(R u101 Z2311 101),Z3234⟩,⟨Z596,(R u32 Z1514 32),(R Z2563 u58 58),Z3437⟩,⟨(R Z809 u96 96),Z1758,Z2760,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1089,(R Z2142 u58 58),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z415 65),(R Z4098 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u90 Z1326 90),Z2365,(R u32 Z3268 32)⟩,⟨(R Z651 u69 69),(R u32 Z1555 32),Z2618,Z3515⟩,⟨Z876,(R u100 Z1869 100),Z2788,Z3786⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,Z1127,(R (R u107 Z2220 107) u123 123),(R u121 Z3136 121)⟩,⟨⟨(R u90 Z476 90),Z4128,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u107 Z2409 107),Z3318⟩,⟨(R u7 Z713 7),(R u32 Z1612 32),(R u100 Z2676 100),Z3595⟩,⟨(R u90 Z910 90),(R u37 Z1908 37),Z2811,Z3833⟩⟩,⟨⟨⟨Z293,(R Z3996 u60 60),Z293,Z293⟩,(R u71 Z1165 71),(R u100 Z2260 100),Z3187⟩,⟨⟨(R u91 Z531 91),(R Z4152 u48 48),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1470,Z2485,Z3375⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),(R u100 Z2693 100),Z3645⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),Z2856,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,Z2011,Z2881⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),(R u100 Z2266 100),Z3199⟩,⟨⟨Z559,Z4157,Z559,Z559⟩,(R Z1494 u89 89),(R u57 Z2493 57),Z3386⟩,⟨(R u32 Z775 32),Z1729,(R u101 Z2732 101),Z3666⟩⟩,⟨⟨⟨Z61,(R Z3934 u60 60),Z61,Z61⟩,(R Z1046 u5 5),(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),Z4063,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,Z2335,Z3246⟩,⟨Z605,(R u90 Z1532 90),Z2583,Z3454⟩,⟨Z833,(R u100 Z1845 100),Z2767,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1102,(R Z2167 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z436 u89 89),Z4114,(R Z436 u89 89),(R Z436 u89 89)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2370,Z3293⟩,⟨Z679,Z1569,(R Z2642 u123 123),Z3530⟩,⟨Z894,(R u101 Z1891 101),Z2795,Z3801⟩⟩,⟨⟨⟨Z247,Z3980,Z247,Z247⟩,(R u7 Z1139 7),(R (R (R (R Z2248 u36 36) u43 43) u48 48) u60 60),(R u121 Z3144 121)⟩,⟨⟨Z484,Z4134,Z484,Z484⟩,(R u91 (R u90 Z1423 90) 91),(R u107 Z2420 107),Z3327⟩,⟨(R u7 Z723 7),(R u32 Z1617 32),(R u100 Z2681 100),Z3614⟩,⟨Z930,(R u101 Z1933 101),Z2829,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R u100 Z2050 100),Z2886⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u32 Z1191 32),Z2276,(R Z3206 u122 122)⟩,⟨⟨Z568,Z4161,Z568,Z568⟩,(R Z1499 u89 89),(R u121 Z2519 121),Z3405⟩,⟨Z795,(R u100 Z1749 100),(R u101 Z2742 101),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,Z2118,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),(R Z4089 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1227,Z2348,(R Z3258 u123 123)⟩,⟨Z628,Z1536,(R Z2592 u122 122),Z3477⟩,⟨(R u65 Z849 65),(R u100 Z1853 100),Z2771,Z3757⟩⟩,⟨⟨⟨Z158,Z3961,Z158,Z158⟩,Z1115,(R u107 Z2200 107),(R u57 Z3106 57)⟩,⟨⟨Z451,Z4121,Z451,Z451⟩,(R u91 Z1373 91),Z2374,Z3301⟩,⟨Z688,(R u91 Z1592 91),Z2647,Z3543⟩,⟨(R u90 Z901 90),(R u101 Z1898 101),Z2799,Z3823⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3988,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),(R u107 Z2253 107),Z3158⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,(R u91 Z1430 91),Z2471,Z3339⟩,⟨(R u71 Z742 71),(R u32 Z1630 32),(R u100 Z2685 100),Z3618⟩,⟨(R u91 Z948 91),(R u101 Z1938 101),Z2834,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3925 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,(R u100 Z2055 100),Z2908⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4016,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 Z1196 32),Z2299,Z3211⟩,⟨⟨Z583,(R Z4165 u60 60),Z583,Z583⟩,(R u32 Z1504 32),(R u121 Z2532 121),Z3432⟩,⟨(R Z805 u96 96),(R u100 Z1753 100),Z2754,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1072 u69 69),(R Z2138 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z387,Z4095,Z387,Z387⟩,(R u57 Z1253 57),Z2359,(R Z3263 u123 123)⟩,⟨(R Z646 u69 69),Z1546,Z2615,Z3506⟩,⟨Z865,(R u100 Z1865 100),Z2781,Z3780⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3971,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1124,(R u107 Z2214 107),(R u57 Z3117 57)⟩,⟨⟨Z470,Z4125,Z470,Z470⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2382,(R Z3314 u96 96)⟩,⟨Z703,(R u32 Z1607 32),Z2660,Z3589⟩,⟨Z906,Z1905,Z2806,Z3829⟩⟩,⟨⟨⟨Z287,Z3993,Z287,Z287⟩,(R u71 Z1158 71),(R u107 (R u100 Z2257 100) 107),(R Z3183 u58 58)⟩,⟨⟨(R u91 Z525 91),(R Z4149 u48 48),(R u91 Z525 91),(R u91 Z525 91)⟩,Z1440,Z2482,Z3359⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R u100 Z2690 100),Z3635⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1962 7) 37),Z2841,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z338 7),Z4059,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u32 Z1202 32),(R u101 Z2317 101),Z3235⟩,⟨Z597,(R u32 Z1515 32),(R Z2565 u58 58),Z3439⟩,⟨(R Z810 u96 96),Z1763,Z2762,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3953 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1092,(R Z2143 u58 58),Z3095⟩,⟨⟨(R u65 Z418 65),Z4099,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1328 90),Z2366,(R u32 Z3273 32)⟩,⟨Z652,(R u32 Z1556 32),Z2620,Z3519⟩,⟨Z877,(R u100 Z1870 100),Z2790,Z3787⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3976,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1128,(R (R u107 Z2221 107) u123 123),(R u121 Z3137 121)⟩,⟨⟨(R u90 Z478 90),Z4129,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1394,Z2411,Z3319⟩,⟨(R u7 Z716 7),(R u32 Z1613 32),Z2677,Z3596⟩,⟨Z913,(R u37 Z1909 37),Z2813,Z3835⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3997,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),Z2261,Z3188⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4153,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,Z1471,Z2486,Z3380⟩,⟨(R u32 Z761 32),(R u101 (R u65 Z1698 65) 101),Z2700,Z3651⟩,⟨Z976,(R u101 (R u71 Z1988 71) 101),Z2858,Z3884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
