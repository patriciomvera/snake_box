import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 286739) (lf 12282388627) (lf 9076843046387410583718) (lf 13087752250)) (node (lf 14027202705) (lf 139101174472861) (lf 1859795) (lf 17047715966)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 3424553) (lf 8117414157133615939732)) (node (lf 127005338427555) (lf 999917328870719638) (lf 15436284006) (lf 127005338427555))) (node (node (lf 11074117765) (lf 1499191) (lf 15906726059) (lf 126456722931776)) (node (lf 99516071190661) (lf 106115691405487) (lf 17114816699) (lf 99516071190661)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 3195211) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 139103053766869) (lf 12080971816) (lf 8560118009301034123400))) (node (node (lf 110511187370117) (lf 106115288719529) (lf 130307497500845) (lf 1867976)) (node (lf 118209782161559) (lf 9371810785588751483038) (lf 1153060608667254972) (lf 118209782161559)) (node (lf 15235080355) (lf 8707854109071898083468) (lf 10470088732) (lf 15235080355)) (node (lf 11879702695) (lf 1144036915530023070) (lf 13423181868) (lf 11879702695))) (node (node (lf 1187975) (lf 9224218816401005428890) (lf 1657386792661942320) (lf 15436775526)) (node (lf 828750302635262088) (lf 9445602264933595545760) (lf 141304359002305) (lf 828750302635262088)) (node (lf 99517413499013) (lf 1080978823360118928) (lf 2064519) (lf 99517413499013)) (node (lf 106114751783081) (lf 1044961022799544484) (lf 1867956) (lf 106114751783081)))) (node (node (node (lf 1597573) (lf 103916265447603) (lf 128108608659657) (lf 14362820666)) (node (lf 12013707411) (lf 139100905906333) (lf 17114783975) (lf 12013707411)) (node (lf 10805829787) (lf 1630279) (lf 3473719) (lf 10805829787)) (node (lf 8486285992611741450374) (lf 9076798001593970114710) (lf 94568469331996) (lf 8486285992611741450374))) (node (node (lf 7231862348606289805445) (lf 105015642841255) (lf 1941613) (lf 1638595)) (node (lf 117108525670533) (lf 106115691372703) (lf 141304224768221) (lf 117108525670533)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 3539303) (lf 106113677910169)) (node (lf 102815948431523) (lf 121510330736797) (lf 13892911144) (lf 102815948431523))) (node (node (lf 110512261177481) (lf 106115288703129) (lf 69826572574823) (lf 17047289982)) (node (lf 7895918115861830975622) (lf 1441187619047702576) (lf 210015244501054) (lf 7895918115861830975622)) (node (lf 1315075282931302404) (lf 909391) (lf 12214255623) (lf 1315075282931302404)) (node (lf 12819226795) (lf 15504023779) (lf 15302230060) (lf 12819226795))) (node (node (lf 1433735) (lf 35738222026781) (lf 9445818464107210014928) (lf 1867990)) (node (lf 102814874558611) (lf 581699) (lf 3350935) (lf 102814874558611)) (node (lf 6641602578041397330052) (lf 14698602707) (lf 11543969836) (lf 6641602578041397330052)) (node (lf 132503030833321) (lf 196819964190790) (lf 17047126142) (lf 132503030833321)))) (node (node (node (lf 1597587) (lf 103916265447589) (lf 128108608430249) (lf 16912957498)) (node (lf 86321931657363) (lf 35738356244535) (lf 16577781943) (lf 86321931657363)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 3375425) (lf 10671579287)) (node (lf 1333091880732508168) (lf 16846135515) (lf 13423050780) (lf 1333091880732508168))) (node (node (lf 581639) (lf 9076653869361651925158) (lf 130307900350637) (lf 1867971)) (node (lf 7822230220957683957892) (lf 105015911309487) (lf 141304224653533) (lf 7822230220957683957892)) (node (lf 725166411895472272) (lf 1925339) (lf 3252619) (lf 725166411895472272)) (node (lf 1053937981860438178) (lf 1135028616763637916) (lf 131952670539816) (lf 1053937981860438178))) (node (node (lf 86321394720901) (lf 833265998702641304) (lf 132507192058031) (lf 1753295)) (node (lf 88520954929289) (lf 106115691421881) (lf 140203773386943) (lf 88520954929289)) (node (lf 99517413499043) (lf 1958095) (lf 1597575) (lf 99517413499043)) (node (lf 16040583343) (lf 15504007331) (lf 12483723322) (lf 16040583343))) (node (node (lf 5435957257) (lf 103916399665325) (lf 9445818463007429755056) (lf 17047404670)) (node (lf 837756402579759250) (lf 1859779) (lf 3227913) (lf 837756402579759250)) (node (lf 56628003282983) (lf 121510330671253) (lf 12886147136) (lf 56628003282983)) (node (lf 132504104607889) (lf 131407277777095) (lf 13893025846) (lf 132504104607889)))) (node (node (node (lf 9463472261) (lf 846777897163571348) (lf 132506789159081) (lf 13893107776)) (node (lf 117110136283283) (lf 69823350956087) (lf 16980599003) (lf 117110136283283)) (node (lf 14966579351) (lf 110514274869385) (lf 3547567) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 14967070875) (lf 131951865233436) (lf 6789194545579406164104))) (node (node (lf 1630343) (lf 9076653868811560468630) (lf 139104396091597) (lf 1638479)) (node (lf 100615582834835) (lf 140200551866527) (lf 1153060609606910172) (lf 100615582834835)) (node (lf 12013838499) (lf 15906513101) (lf 3383707) (lf 12013838499)) (node (lf 8707709976289488486564) (lf 122610245099679) (lf 100067101294636) (lf 8707709976289488486564))) (node (node (lf 918820095555379332) (lf 1414164371881811994) (lf 8855513644349823500462) (lf 2064591)) (node (lf 720660063086346376) (lf 141300197744817) (lf 9445881521099197104318) (lf 720660063086346376)) (node (lf 95119098552453) (lf 132505178579089) (lf 1736839) (lf 95119098552453)) (node (lf 62125695672361) (lf 130307766132901) (lf 1474639) (lf 62125695672361))) (node (node (lf 10805715081) (lf 139100906021037) (lf 2023603) (lf 17047519358)) (node (lf 1286173) (lf 125908377215173) (lf 3326223) (lf 1286173)) (node (lf 100617059377319) (lf 990909030104334484) (lf 1695896) (lf 100617059377319)) (node (lf 12148170915) (lf 131407143297191) (lf 131953610063926) (lf 12148170915))))) (node (node (node (node (lf 1106053) (lf 12550824099) (lf 9076870068535266164902) (lf 13423296570)) (node (lf 7674638256168252833928) (lf 103915996946589) (lf 1859763) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 3522857) (lf 8117414157133615939724)) (node (lf 127005875298467) (lf 1108007568553951382) (lf 16107372656) (lf 127005875298467))) (node (node (lf 11074183301) (lf 170428463505446) (lf 16040943843) (lf 131954281152576)) (node (lf 117108257235077) (lf 106115691405471) (lf 16846250171) (lf 117108257235077)) (node (lf 4362346525) (lf 1044945627757707400) (lf 3375457) (lf 4362346525)) (node (lf 8560118009301034107016) (lf 121510733455517) (lf 102265856147496) (lf 8560118009301034107016))) (node (node (lf 110512261111941) (lf 106115288719513) (lf 139104127393965) (lf 15436677222)) (node (lf 118209782145171) (lf 9371810785588483047582) (lf 2089087) (lf 118209782145171)) (node (lf 12013887651) (lf 663631) (lf 11275395112) (lf 12013887651)) (node (lf 12819243183) (lf 1144036915261587614) (lf 13892943916) (lf 12819243183))) (node (node (lf 1302673) (lf 9224227823600260169882) (lf 1657386792527724592) (lf 16107864176)) (node (lf 1269787) (lf 9445602264933595480224) (lf 141304224686273) (lf 1269787)) (node (lf 125906229502117) (lf 14430150867) (lf 17046757502) (lf 125906229502117)) (node (lf 132503030849705) (lf 1062975421309026468) (lf 15436513382) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 101716973740197) (lf 128108608659625) (lf 15302344762)) (node (lf 14161191059) (lf 7084401006900703232156) (lf 17114783959) (lf 14161191059)) (node (lf 10805829783) (lf 1468216364241534982) (lf 3522871) (lf 10805829783)) (node (lf 8486322024707295297670) (lf 1794139) (lf 12080873500) (lf 8486322024707295297670))) (node (node (lf 73735) (lf 100617327796375) (lf 132507057873125) (lf 1736771)) (node (lf 117110136348821) (lf 140200686117047) (lf 139105067180253) (lf 117110136348821)) (node (lf 88521223381137) (lf 1925325) (lf 3375473) (lf 88521223381137)) (node (lf 129205167038635) (lf 139103053717661) (lf 14228455464) (lf 129205167038635))) (node (node (lf 110512261243017) (lf 101716973658265) (lf 62129856897071) (lf 1736783)) (node (lf 88520954929301) (lf 1441187619047702560) (lf 141304358953151) (lf 88520954929301)) (node (lf 95119098552483) (lf 1712335) (lf 12214919222) (lf 95119098552483)) (node (lf 16040452267) (lf 15772459235) (lf 16912842796) (lf 16040452267))) (node (node (lf 1433759) (lf 35738221912093) (lf 9445818464107210014896) (lf 15436791910)) (node (lf 120409073885339) (lf 1614019) (lf 3449251) (lf 120409073885339)) (node (lf 8412490009117514285188) (lf 14430134419) (lf 1474712) (lf 8412490009117514285188)) (node (lf 106114751733905) (lf 196819964190758) (lf 102266795671606) (lf 106114751733905)))) (node (node (node (lf 1597603) (lf 103916265447573) (lf 132506789388489) (lf 139650460008506)) (node (lf 99516071190675) (lf 69823350956091) (lf 16577650871) (lf 99516071190675)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 3440961) (lf 12819095707)) (node (lf 92919941079177) (lf 14832853147) (lf 13892812828) (lf 92919941079177))) (node (node (lf 1122439) (lf 9076653869361651925142) (lf 139104127639725) (lf 16107724912)) (node (lf 1237015) (lf 105015911309471) (lf 141304224653501) (lf 1237015)) (node (lf 864779649745649808) (lf 1053962173398220994) (lf 3449251) (lf 864779649745649808)) (node (lf 1053944579064430763) (lf 1826911) (lf 16912810024) (lf 1053944579064430763))) (node (node (lf 95118293082253) (lf 864792845495894168) (lf 140203907735727) (lf 1867855)) (node (lf 101715631349911) (lf 106115691421873) (lf 9445881521099734106334) (lf 101715631349911)) (node (lf 125905692565667) (lf 7583965261) (lf 1638535) (lf 125905692565667)) (node (lf 1450033) (lf 15772442787) (lf 12886376512) (lf 1450033))) (node (node (lf 9731940489) (lf 103916399665309) (lf 2056439) (lf 15436906598)) (node (lf 981871590655615122) (lf 117111747322053) (lf 3326217) (lf 981871590655615122)) (node (lf 56628540153895) (lf 120960574963908) (lf 1597592) (lf 56628540153895)) (node (lf 8855234388183685070992) (lf 128108608413863) (lf 14228570166) (lf 8855234388183685070992)))) (node (node (node (lf 10000343173) (lf 828761849185206420) (lf 1080992019110232232) (lf 14228652096)) (node (lf 86321931657349) (lf 69823350956079) (lf 16980598971) (lf 86321931657349)) (node (lf 14966841503) (lf 128106595147913) (lf 3211591) (lf 14966841503)) (node (lf 8560118009301034123428) (lf 14698569883) (lf 16912711708) (lf 8560118009301034123428))) (node (node (lf 1188959098322862084) (lf 106115288719541) (lf 139104396091565) (lf 1695944)) (node (lf 118207768879251) (lf 140200551833775) (lf 1153060609606910140) (lf 118207768879251)) (node (lf 15235063971) (lf 14832738501) (lf 3441023) (lf 15235063971)) (node (lf 8707709976289488486540) (lf 140202699612319) (lf 102266124582956) (lf 8707709976289488486540))) (node (node (lf 918828891648401540) (lf 105016045559979) (lf 9372026984762365821102) (lf 17047347326)) (node (lf 828750302635278484) (lf 106115557171377) (lf 9445881518900173848766) (lf 828750302635278484)) (node (lf 99517145063557) (lf 132505178546321) (lf 1753223) (lf 99517145063557)) (node (lf 62126769446957) (lf 130307497435301) (lf 1695924) (lf 62126769446957))) (node (node (lf 14026940553) (lf 139100906021021) (lf 2056419) (lf 139653412798566)) (node (lf 121506572230805) (lf 117111478853765) (lf 3326231) (lf 121506572230805)) (node (lf 127005338443943) (lf 120960574849172) (lf 1736856) (lf 127005338443943)) (node (lf 12148170899) (lf 9076870068535266394310) (lf 16912924726) (lf 12148170899))))) (node (node (node (node (lf 1204357) (lf 12550824083) (lf 9076870067985174806694) (lf 13893058618)) (node (lf 10134659219) (lf 139100905971885) (lf 1728691) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 3359031) (lf 8117414155484147122316)) (node (lf 127005875364007) (lf 1108003719927611542) (lf 2064536) (lf 127005875364007))) (node (node (lf 13221666949) (lf 170428463505430) (lf 16040943787) (lf 16913006656)) (node (lf 117110136316053) (lf 140200686117051) (lf 16846119099) (lf 117110136316053)) (node (lf 4362346513) (lf 1044949476249747592) (lf 3359079) (lf 4362346513)) (node (lf 1400875) (lf 139103053766813) (lf 13087604776) (lf 1400875))) (node (node (lf 92919001391241) (lf 101717107875993) (lf 1957999) (lf 16107765872)) (node (lf 118209782210711) (lf 1581121) (lf 210015244632158) (lf 118209782210711)) (node (lf 8338730055520019054755) (lf 647239) (lf 11543830572) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 778273) (lf 14228488236) (lf 16040468655))) (node (node (lf 1433745) (lf 1548349) (lf 132507192107217) (lf 2064596)) (node (lf 32437673631771) (lf 9445602264933327044768) (lf 141304291786944) (lf 32437673631771)) (node (lf 125905692565637) (lf 14698586323) (lf 10470227996) (lf 125905692565637)) (node (lf 132504104607919) (lf 1062977070777794724) (lf 16107602032) (lf 132504104607919)))) (node (node (node (lf 1335431) (lf 101716973740181) (lf 132506789404873) (lf 126456320278586)) (node (lf 10403111059) (lf 9298023808194401632412) (lf 17114783927) (lf 10403111059)) (node (lf 12819112095) (lf 127008023060679) (lf 3359035) (lf 12819112095)) (node (lf 1384489) (lf 14967087323) (lf 102265050841116) (lf 1384489))) (node (node (lf 188423) (lf 105015642742935) (lf 139104396091627) (lf 1736899)) (node (lf 117110136283269) (lf 140200686117039) (lf 139105067180221) (lf 117110136283269)) (node (lf 106113677893785) (lf 1794243) (lf 3457393) (lf 106113677893785)) (node (lf 129205167022243) (lf 139103053652125) (lf 14362673192) (lf 129205167022243))) (node (node (lf 6198790635083801870468) (lf 106115288604825) (lf 132507192090855) (lf 1736911)) (node (lf 84122774184073) (lf 1441187619047604256) (lf 141304358756543) (lf 84122774184073)) (node (lf 99517145063587) (lf 1695943) (lf 12483354682) (lf 99517145063587)) (node (lf 12819226791) (lf 15369789603) (lf 139649520484396) (lf 12819226791))) (node (node (lf 927837191354318982) (lf 106115557187765) (lf 9445818464107209818288) (lf 16107880560)) (node (lf 102815008776339) (lf 1630403) (lf 3547567) (lf 102815008776339)) (node (lf 8412526040113556504708) (lf 14698569875) (lf 12215058486) (lf 8412526040113556504708)) (node (lf 132504104607913) (lf 196819494158374) (lf 13087719478) (lf 132504104607913)))) (node (node (node (lf 873787397950718084) (lf 101716973625493) (lf 132506789388457) (lf 13087801408)) (node (lf 117108257235091) (lf 35738356211759) (lf 17114833147) (lf 117108257235091)) (node (lf 14966579355) (lf 114912455614661) (lf 3473729) (lf 14966579355)) (node (lf 97318121824393) (lf 14967070931) (lf 14228357148) (lf 97318121824393))) (node (node (lf 1237127) (lf 9076626847213796245654) (lf 139104396091621) (lf 2064579)) (node (lf 1252017190627065862) (lf 140200551866551) (lf 141304224522429) (lf 1252017190627065862)) (node (lf 11208532131) (lf 14027432133) (lf 3219847) (lf 11208532131)) (node (lf 1417261) (lf 8523603999) (lf 139649252048936) (lf 1417261))) (node (node (lf 95118293049477) (lf 1531963) (lf 140203773485287) (lf 1867983)) (node (lf 88520954912905) (lf 106115691421857) (lf 9445881521099734106302) (lf 88520954912905)) (node (lf 125906229436579) (lf 7583965201) (lf 1695879) (lf 125906229436579)) (node (lf 35737416622121) (lf 125909316706469) (lf 1597620) (lf 35737416622121))) (node (node (lf 10805715085) (lf 139100906021045) (lf 2023651) (lf 16107995248)) (node (lf 981886983952629915) (lf 125907840344261) (lf 3211535) (lf 981886983952629915)) (node (lf 100616656707747) (lf 120960574963860) (lf 1638552) (lf 100616656707747)) (node (lf 12282405043) (lf 131407143526599) (lf 14362787894) (lf 12282405043)))) (node (node (node (lf 11074084997) (lf 846776247694688404) (lf 16040960235) (lf 14362869824)) (node (lf 99516339658901) (lf 69823350956063) (lf 17114816747) (lf 99516339658901)) (node (lf 1318945) (lf 1044949476249747652) (lf 3227975) (lf 1318945)) (node (lf 8560081976655523119240) (lf 9224371956933029675162) (lf 139648446742556) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 101717107974313) (lf 139104127590605) (lf 1736904)) (node (lf 100615985504407) (lf 140200551833759) (lf 1153060609606779068) (lf 100615985504407)) (node (lf 11476983971) (lf 15906480325) (lf 3539327) (lf 11476983971)) (node (lf 8707709974640019669132) (lf 140202699579551) (lf 105564659515436) (lf 8707709974640019669132))) (node (node (lf 918828892453707908) (lf 9224227824150620029098) (lf 1974385) (lf 1753300)) (node (lf 828746454143238280) (lf 106115557105825) (lf 9408965512754617893054) (lf 828746454143238280)) (node (lf 125906229469349) (lf 1080978823360118984) (lf 1867911) (lf 125906229469349)) (node (lf 35737416572945) (lf 1062977070778040516) (lf 1736884) (lf 35737416572945))) (node (node (lf 11879587985) (lf 139101174472885) (lf 2056403) (lf 16913399920)) (node (lf 121508719763613) (lf 125907571875973) (lf 3195173) (lf 121508719763613)) (node (lf 127005875314855) (lf 122609976533143) (lf 1753240) (lf 127005875314855)) (node (lf 12550856883) (lf 9076870068535266394278) (lf 139650191573046) (lf 12550856883))))) (node (node (node (node (lf 1335429) (lf 6863008549520194945170) (lf 132506789404901) (lf 14228602938)) (node (lf 10403094675) (lf 139100905971869) (lf 1126035161941164210) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 3424567) (lf 8117414157133615890572)) (node (lf 6715398561535624495238) (lf 1108007568553853078) (lf 17046896766) (lf 6715398561535624495238))) (node (node (lf 13221798021) (lf 170427993604118) (lf 9224444023324234498218) (lf 139650862661696)) (node (lf 99516339626117) (lf 106115691372719) (lf 141304224768237) (lf 99516339626117)) (node (lf 88521357631641) (lf 1044949476249731208) (lf 3457383) (lf 88521357631641)) (node (lf 102816082665643) (lf 139103053717709) (lf 13423149096) (lf 102816082665643))) (node (node (lf 110511187435657) (lf 106115288703145) (lf 62129856929895) (lf 2064584)) (node (lf 6715326495144419672198) (lf 11806208975238779502624) (lf 210015244632126) (lf 6715326495144419672198)) (node (lf 1351717) (lf 778319) (lf 1474695) (lf 1351717)) (node (lf 11745452199) (lf 1585318752055590944) (lf 14362705964) (lf 11745452199))) (node (node (lf 1302663) (lf 35738222026797) (lf 132507192107185) (lf 17047388286)) (node (lf 102815008792731) (lf 9445602263833815416992) (lf 141304157569216) (lf 102815008792731)) (node (lf 125906229436549) (lf 14295916691) (lf 11275534376) (lf 125906229436549)) (node (lf 97318390276241) (lf 1892455) (lf 2064564) (lf 97318390276241)))) (node (node (node (lf 1335443) (lf 103915996995749) (lf 132506789404841) (lf 131953878499386)) (node (lf 7748434236364146507923) (lf 1564735) (lf 16577781975) (lf 7748434236364146507923)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 3350935) (lf 14966595743)) (node (lf 1333091880732508196) (lf 14832853203) (lf 13087506460) (lf 1333091880732508196))) (node (node (lf 319495) (lf 7010591510958326464662) (lf 139104127639781) (lf 1753283)) (node (lf 6641530511650192507012) (lf 140200686117023) (lf 139105067049149) (lf 6641530511650192507012)) (node (lf 106113677861009) (lf 1925315) (lf 3482023) (lf 106113677861009)) (node (lf 837765199746654370) (lf 995415378645057692) (lf 15302197288) (lf 837765199746654370))) (node (node (lf 7379454313395251101828) (lf 864792845495992488) (lf 140203907735783) (lf 1753167)) (node (lf 101715094462613) (lf 1441187618913386528) (lf 140204578824415) (lf 101715094462613)) (node (lf 125905424130211) (lf 1827023) (lf 12886007872) (lf 125905424130211)) (node (lf 16040452263) (lf 15772475619) (lf 12215287862) (lf 16040452263))) (node (node (lf 1187857) (lf 139101174472891) (lf 9445818464106941382832) (lf 2064598)) (node (lf 120409073868947) (lf 1728707) (lf 3383707) (lf 120409073868947)) (node (lf 1368103) (lf 121510330785989) (lf 12483493946) (lf 1368103)) (node (lf 132503030800529) (lf 1612349146650951718) (lf 13423263798) (lf 132503030800529)))) (node (node (node (lf 2483101701) (lf 846777897163571364) (lf 128108474212521) (lf 13423345728)) (node (lf 99516339626131) (lf 35738356211743) (lf 16980599019) (lf 99516339626131)) (node (lf 12819095703) (lf 128106595147973) (lf 3522881) (lf 12819095703)) (node (lf 128104447385737) (lf 16846151899) (lf 15302098972) (lf 128104447385737))) (node (node (lf 1368199) (lf 9076653869361651826838) (lf 132507057823949) (lf 17047249022)) (node (lf 87421443301523) (lf 140200551866543) (lf 139104127525053) (lf 87421443301523)) (node (lf 11476967587) (lf 14832771277) (lf 3359103) (lf 11476967587)) (node (lf 130303739076749) (lf 140202699612375) (lf 12081004588) (lf 130303739076749))) (node (node (lf 112711552966797) (lf 1414164371881812010) (lf 140203773485231) (lf 16107823216)) (node (lf 6789122479188201341064) (lf 141300197744829) (lf 9445881521099733975230) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 132505178579145) (lf 1736711) (lf 99517413531813)) (node (lf 35737416605737) (lf 130307766132933) (lf 1638580) (lf 35737416605737))) (node (node (lf 11879456909) (lf 103916399599773) (lf 2023635) (lf 2064612)) (node (lf 981886983952621714) (lf 112713432342661) (lf 3244303) (lf 981886983952621714)) (node (lf 127004935774371) (lf 117112082825364) (lf 1245263) (lf 127004935774371)) (node (lf 12550840499) (lf 135805726941383) (lf 15302311990) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 846777897163456660) (lf 15906726115) (lf 15302393920)) (node (lf 117108525703317) (lf 69823216705591) (lf 17114816731) (lf 117108525703317)) (node (lf 4362346527) (lf 936859236700815496) (lf 3342663) (lf 4362346527)) (node (lf 8560118005452542083208) (lf 1810525) (lf 94569274638376) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 101717107974297) (lf 139104127590573) (lf 1753288)) (node (lf 118208171548823) (lf 7084410014100092207262) (lf 1139548160517701820) (lf 118208171548823)) (node (lf 12013854883) (lf 15906611405) (lf 1245319) (lf 12013854883)) (node (lf 11879702699) (lf 1004422578034032798) (lf 13087637548) (lf 11879702699))) (node (node (lf 9961593105864873607174) (lf 9224227824150620029082) (lf 1657386792662171696) (lf 1867988)) (node (lf 828750302635278472) (lf 9445602264933595545776) (lf 141304359002353) (lf 828750302635278472)) (node (lf 125905424130181) (lf 941365585509941392) (lf 16107233392) (lf 125905424130181)) (node (lf 62126769446953) (lf 1062977070778040484) (lf 1753268) (lf 62126769446953))) (node (node (lf 14027071633) (lf 139101174472877) (lf 2056371) (lf 139654083887216)) (node (lf 6936696433977169445004) (lf 125908377247941) (lf 3375401) (lf 6936696433977169445004)) (node (lf 100617059360931) (lf 1108007568553951430) (lf 1867928) (lf 100617059360931)) (node (lf 12282388643) (lf 8781695141208057757862) (lf 105565599039546) (lf 12282388643))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf02182c2eb0609116e1a8845a877f0d3c1df43c3869e0f0a189c2ed06250c3e176830e86230bb418841cb83961dca354c0fb0d511c561a787148f27123c18683fa8eb30c343ac4791891a128426e478f88ea0f8a29cc03d0331143629c850c8d9301f4364478d879a05123c5c0c3046513be1d984ee8f1306a412e478789460972062c493018a08ca3c2c391071a135a29ac0c107010e1e25181ab04b904fe09f848687030e0423b838689fb14d427e478387220e4c12f430785d60c1a3c0c0bb07051bc61198231017a1bc23bfc17904611df61c7838d06fd1dee19d833706391de615482a700d91b060f586c0857b0aec15e806c8eef030406f44db808a020a26cc4db08e613623bac41307b91dce21281b08ee307bc02481a08edf012c0d044f18a6213c23b6c4730ed710e425c46c584821b123b4c385070e0da41e04767848e087a3b2c1f704e208723b1c3ab06e91d861d0839c8d8f08d411981cd0d8d1d7e117819304351d761bb848504391d6e10d848506ed1d6602583228def125437b86488eaf09f43aac0a504311bde24a86f70ccd06fe0df81b28a6705f411845018a6614023a9c15d048e085a3a8c16304391d3e20383de8e9b030c11a474b81820e123a4c0c104651d1e060824504651d160f684708e3f03440cc46f7892a18dc32d86f7092e11f438f474382ea08c23a0c26705911c7623e871c8e7f0bf41f0473d84f206ac0de472b8792102c395473b818208d239cc3c9091e0c3420484008e6f05cc111402f805a00bc11346f58dea12ec19d86f68d570e8439b46a9810e0e4c079468d825e07ac12682e48b23043c03e806c8953163c2a0858b0b2e165425486ab06ce02642c88376895316542cb85910b2a165c2cd858b0b26163c2a0868d07c611d423d8481079a12a435483788d1b16542cb859b0b26163c217843d06661a34396473786ca0de239ac27d09791cce1e482f908120f822c8c2f90b211cc60af830107c11cbe05e806c8e5b0d941b9472b829e0f7a394c1e300d91c9e215872587960f72391c0a306ed1c8602082fb06451c7e346871d85e60dca38dc1f103ca01b20e2c07d038a01b238cc31308220c3a38bc11301e11bd626084bd085a10e437a4715822a0e641e04709853e0892073c70900da039c159825e8e13069c384471385f20f72388c47b097d1c3e249823289db13842764389861a0e22386c3cd07bd1c2e138825e8e130ac412e470782ba086a15cc2b7057201b2382c61f086a188a381c1a904c11c0614782990546097a37fc09f0dfb0eac37dc36306e90a8e24d84a10d010a8615082a28ddb097c130810d0dd914de15a823289df13bc29b84c88df312041ba46f7892e1bd624c83328de7068409a81a28de305e403646ef835206e2376c1c900d91bae0a7819e8dd30f241ee46e7850a1b960a8821c8dc7054436d46e1886a0f7a36fc33d067612e236ec17d033d1b6e14282168db3125425c42638942098a36bc30d091e0e1236ac0950da70d9c1bb46d185f20f82367c17503fe08d2366c01505d60bb419142a3854601b2362c1790d8a0a9c365c479046d1b260e186c7821a01b2362c2a7045d1b0e0f0817903411b060f0806c82db068c0d0813502d91afe0a682168d7b07e410b46bb887612ea351c481079a1a8c1bb46b98132180235bc1fb0d6b024c10c46b3887e12ea358c09501b91abe0ab85c88c5b18b400a46ad8ab2193403646a3812a0052300c367011d14f6300854d0029148620985e48a2f029406e44f5882e092c0ae819e88970a441634447822a03ca194c44b088e017c19484f50a6a1482285c697044914161d584bc89db125425d42098412191a275c3630709129e0fd8099043108261048574842b1a8c29b42118a2e14f426442098c8208242a986290c7e175c31e80a506c60842109c4ed0a1508461ba84b50432087c0fd86aa841b126c24342098c82175c104824b0ae9082610484770c5218ec2eb863d042a083410884bf04260dd2108c5a7041211e431e84a70bde175c25a83ab0b2213ac30b8253014a08740a3816304221702275c5d7049215d2108c12303ae09ac167851309d61404108864302e6063a108c48f0c7d0826314863b0bae18f410a820d094e17bc2a985750492092c30b85a7041212fc34684a90796082c3558367090d08262a9862904ca0a1413a82090422170430181d705220b2428884ef0a0a1434111825702de05cc0d2864307920f8c243814506020d9c00a44a98d1a0f2c1f1830106de12a4243420d8c7a18ec314843d085e0ccc25984b10bae154c1b2820d0d5a02641bc83db04391ab631485530bae12c431d843d085e0ccc1b2820d09661aac10e80a50ae9083610681fb03f20de41808014895307ec0fc8014894f175c11f8574842b11ec23e84970932129c254833305fe0f8c10a83788d5705540b380148d53026405680148a7b13b429e46a786c60e0a352c53b0a0f14cc28346a38a721442350c36306fd1a7e04a836706e91a760f6812905c91a6e055821c89f3147c274c05f09d213e2349c15d0d251a661b684868a4b14e429242c783ae05cc16382230d2f144434ac5390a091a4e20a81ef034601ec2384691800a003c0b5468f89da145a346c3a1074e0cca345c27d09751a26207817d03411a1e09b81b1065f0cbc00a468582e60faa341c2f906e5) (q (ReplayFast.packedGroup 6 0x1f9e20386e88fcb0eb421c84be8e730f2439c84630f251f8e18687be818f046406347e18d2a149411383ed01660c241c2453d83f207ec29e47df813e0dea3eec47706ed1f6e0ee8125059d1f6600d8023033d1f5e060874b0702121426682328fab0e0c11a81cd02360b023e9c1ff0922060c11c47d1870a0dfc08c8085018d1da61c083850ed2121408d80c48f9f055c36d47898f120f723e6c36306e51f2e04e82188f930f3c24347c781460ddc00f80dc8f8b0e841ba47c385f61c8a3c4c02706051d4e24c83a10979082e10586070ba202942b746f584fa1d4a105c20b0c0d184621a84bb0dea11ec1ee45ff86760f922f5c15302ca0cba2d1c605085e10f431944af84361d6c0fd81f90f11083e1e484008417168c2e8860b0c22181410585eb0d5617fc107816702aa14f41b38379095e0e9c2ea86328bff1aac1bd8605096e0e9c1f183cb0c6517ae17c86028a9b12141ba420b8c0a17ac2a6816702aa082c29e836706ee0dd417f83d5074218cc24b84868a9b18142a6821d0f8607ec0fc842f087a14f431983010d5517ae10c821f094e04e40b3853c8b47174423c87c70432168c2ff82490add168e3e384730c22182c23b85d108f208742f583ab02c616342d145eb86f20f6c25f45a38c16174423c87c7043a05742d181630b76075c10c84770ade08fc2f587cb0f891f1e23c85d10c2209f42ff87c904361f1c2d1824b0add1b8620a86e08f8f1744308827d0bfe11dc30587c70f97122c1bb82f90c7d1f262e8860b02ba168c3e3848b0c111f1e30885d1050a16ec0eb82650f8a17ac24986088f8b184c14c82c90a221a5439b860d091e18223e1c21d090607ec0fc83e30f130c041754729852e047c16544f981be037409580b087d3071c1f443eb84061e221f4c13d036107be0f7872882e30fac1f4817109f202d2397c025060906161218779046208cc0c2872e8f8307d411f82348f7f124c06084ea8f7b07fc10082ea8f770be42c783e08f7305cc0c84463839e061a1a9c1670a1d025e141809704390ca6231845f06aa0d4c19446a5853e131e39b86a5098d1ede1b681fb090d1ed6206849107a2060c1fe454983f6152a017c02f0a911ece1e4840907bd1ec61b484868713123c1c447af879a0f8a3d6c0550051196632c8013001200442a945598c9a156231ac499092e15e400486348f5710d425c47618ec21ea621a843d0caf195c0098009002200523b0c6750caa10e400980090ec11e9e2f284350bc11e9624b84990e791e8e0fa823b042d18d62bc8497093218d23d0c26902460b2a00bc18f002e06423cfc097014e15421a4c1f5047608621a1c343069211823cdc2ef05e2121a3c3c48f08121e1a33fc67f0c4e137c311467f89c2138c33f44c5887e12fa1a3c349068e1312388c71107c516a62d4879a8f3b058410f479b8012004c008851c8eeb0bd43ba479985ea10241ee4719892e10bc25f455980121562318c2870979186630c8718853b0024318429b85360a7402f4797887a10bc39ec5db0e79116620e84588be317c400980090022152a3cac1cd03111e461fd8401039e116a3c3c30d07921ce41fd81cf08b6061c20e813507bd085614982c9042a131e22484c68c67002431947738226046c1ce477188761302371c0090dc51d86008852e8e83176c26084bd085a10e424c873d8026004400485448e33004c00880090a9d1b8e00880130a1d18de0eb87408c6b004c00885508c67004c008853c8c63004c00885308ab3004c2ac458d8c621624133858c8c6309a413585ba83e7018c0f9462f891211541fd462d88fa0dd2314c1fd045e08cc239849104ba06a40c4461583521e1c0094387840a0e1c00845ed87020e0c24782e88bab0f2c243426383fa0ad413145bf840a080c1964083808e0d6c04145a5867e0cf41bc4591894a157412f458f89020dda05bc20506ce02dc076808e8ae7080c130455f88fa0dda201c48506f10ffe1ff847508051576077832c8ab300442a1455585d60de2073c27701cd00562af80148aa7158430a45518a7e15ca2a5c54b0bd9153e2a785d48a8b151c2df45438ab218b22a0c55b0b4914c62a0858e8a5f1574298452d8ac614ba28ec5430a59143e2a2851c869b154c287434589321b8a199c34d0b210c4e2aa833285db00e41764311869a0c4a187c34d061d0ba61a68310816b0d1417480b486671544199401380260cca004c009066500460088332802b18cc00a46158c6a00522b9c573002917b62f680148bab185400a45bf8baa00522d2c62f0029163e2c780148a6318c400a452f8c6e0052296c5a5002914762df80148a1f18a400a432d865a0052176c2ed00290bbe177801485d70bac00a42f185e2005227dc50f09f513ce28784f28a3314c428e45038a32140a293c52f0a5913de297852680bf13dc02f46f1848a1bc2073c1fd01cd1bd617586f48d470bc4351444b84ce112a34ec24d0d391b9e20c87708dc70d943b046c388661cf22c8c2ed0e3113d60fc86e686170904361403b809613d2015c02b007502d6018830a805b00b405a4351856a1e420e2c35103890d3e1a7859086bf07e4371430385d60c0a027c033009d0136019804c86970d2c1af436186960d821aec34b06b9032601a80c8818f00d40634189806e062222cc35108b1061e01b8186831700dc0c543c1869e) (ReplayFast.packedGroup 6 0x1e822bcc5790201023e100836b01861c540474145847a05f40fa83d1029a05123e4c4970f91221e05586fc910b0264056879a910703a404747c781821efc3e382ec90eb0e9c11a47d984fe1aca11ac009002621d2107c24502fa1f64107874d04692206122817d045d1c8e180872290ff05f411b487d83e211c20d0c17d046e068243dc30110f305941f1434b825e04a4036408181020d2a43bc0bb01b91eb604d87ac90eb00442a84873825601b2438c0090022004c297486f84f212ea3efc3ab0fbd1bae234808108d501460ba86ea8053057c028802890db01940994047808e01b23ecc03f048a05f4117823503361f6436480d690d700fc00d80dd0d92008c0cc4333880a0ccc1fe4869885e0f8a0cdc48302fa10040cd874c90cf12742ea43a388160f24398848702fa1d34107429d853a0e8a432c3c905f21c4c355842f087a217a431c17900d921861b584868e9b08043a6485f80120044009854090bb00240b442ff86020bfc42dc31310b3004400982ea8db30e9c21e86d890af0f34243453783fa14da42ac44f081a11a2429c2fb06f52146009834c909f137c3d5484d88720d5c234484b806a00e41c243bd857a135c26a83bd08a601b2424c035006e08ba423c6f70a090dbe240836f07c521161bd83d70971031e063837e8c2b0d8c34145798af218520dbc579036d1b062bc86c080af15e402b47118af21c4211bc579046d1fce2bc87f2818b15e406240a98af202a23b4c5790ed118462bc8610830b15e40c241ef8af207ba004c579001100462bc8010870f15e41c340138af2004a3bcc5790ef11b262bc86c8857b15e415e42b98af20ae2378c5790de11b1e2bc86c68e3715e438d46ed8af21bb2150c579054101b62bc806c872703fc083839301ed1c5638a83828ae709ec2b9402586e600941ba472f86e60dd436f872e8cb30e5c243459b80721b321d4c2f906f50e8e332859b07520e8c32c429d87560e841d3829c903307f411a475583b6099c3a345db850e176a3a3c2910591195624981fd0e8d19460ad883c820b029c02a81048c9b09243aa463b8462206411745db813a20da2bcc5db0c9a18ec32885790caa210e17c8363014a0dda420c15502ce20fe1b382ee907b028410f483b827a061a41cc1f5047e086a41bc1f5047e08623a4c4930e911fde14887a08fa709d410c476582c61d92381c28f0591049609284e88d37130c1614615875a0e9400942b1848e1afa0dbc80f056201b2073c49103061f4c067823080af1a6c13b800d000e1c0c0d48057036e197a02bc00d000e1c0c13b805701ce185234dc83904061a6c2f34573893614120dbc153037a10c441b40e783520034003870304ee080c02b805300260a8415c83d30ae6128c08980e705861fdc0e881b7084d20e600680070e0609dc24d83ab097e110c21980128d37054434d48378882004a41ac4bb067e12f2419c101020a01d402d4831853e088a2f8c3a1074e17c2417c289087e126425f470384ee03ac25285bf0e0520b61808402867311bc19c846a835b06b42b9482b813a15ea414c0eb0205209e0aa821c904b10b4260454983f21522411c02706ed15ce251857290431294075825e903f10b425d478186d61e020a2c80f046205140e482c0900b02744024813886e10ac32c458f8e260be42c748098dee1f9e1d084b88687093402280d681df002c077432986860ca2021c15f00851ce624088128c2b080c30a46c78e861b1a365c40b0d9514e6204873881df129407741e783ce14e23d4c41710111d2e249874a8e9f0f243a7409783f6025a3ccc3c90f311dd621b87748e17124c385479f886a1f9a371c09d0f3d18ce21787a88c5f0f3c31745c38b861b8a302c6050c6502de04a80b68a7b07dc29e433380720cca188c03906210ba601c82e88cb711cc23a81c903a2109a1b0c65b00120d8240ec13d03111ff60ef818e8c2702840ad821a809f01e402745cd835609822c8c2f906ed14b614282750b9a112c30943618cb6004c008852c81df03bc102800f000a0cc42c887fd04c1010e20b82fd00860d841f2481b82fa1244107453982b214e240cc4930119205e20b83dc8e4b0be420b87248e230c041f1871107960e841d38008841f102c1074815885e12ea187c039061d03163bc80c500d90ac60fe8179056208c2409c37306ea009404282f0902312141bf480f846a045c118480d86ce202c242821a901705340ad82ee81531cc418080a907960ea41d18008860b0ddc1ba833b06091d0e01a80370469066e0cd801d034100f60f3803d02b2068a064c1ff0e8502a639880a909020de2021c04305fa0c82046c08d01912026021880782be068a1b0c33906c11afe0fc86be900b09cc10c4803893607dc13a825e9003186c0ed85c48fff0dd41b9809905d51ff60e481b08193044406447fb879e113420247f983fe060c11a401b81b6006c06f401f803e0c1a3a6c1ff05d91c2e100874c8d970f240af814f05da10022c9c1f70e150a762c9829c845f1b2c11747f7839207340a247b1893e122c3d846bd82aa1af235ac1fb04921ad23f9c0130fe51fd61b6808707391fce00880090626081c3cd47f185f61d7234dc2830d351fbe23e8378846f09340f581e10ef201b405e8236830b12440c246dd848a1b723f6c245017a037a3f5c0e1021603723f4c04b0649))) (q (ReplayFast.packedGroup 6 0x5cc418415182a21bba1e2c3c50cb9016e031805a878b16ac1a7866500520f1427c865e878b192c2ab82990cc205cc11185090d2a141c27b85110a760fb426480b5076a0f1428c82cd03ba0a6a27cc1450c790f6600b802a87ab058410e407f808201fa1a7c0290be50516186848f08120f243c382c11131049623c8810812302440a2412183ba0484166411f823e0492191c89d0e3211f424c82ff06f105161028144863707dc3e9414581760512160c40107f604d423141d187b212ea0dbc16702aa14720bfc2850ea105161b5888281cf208c182402981ce00a40a2823f03ea029403c8670828b00a42f440e78052199a03fc2fd02ca1eb201cc1f5048a0acc1608210805300a40fa8039048a039c019803f008a0acc03f849102fe05f437887c1101e06dc05c806d028a0742159c04b007e00cc052821b029a057441f830480ff01fc01c824501ce012c18d40e7805207d401c824505820844073824503ea05fc160865d0423029406e821b0c2600d40a6880b05d60dda073c07f0072091401482c10cba091406082b304221b3c073431b85d2084432e42c1812602e406e40298052179a01bc6b101460bb2014c037005105060be849108161b2c36e40378072091424880370bbe05f424882450182084438588810d9e21ac17640a980960b02014c02909260c4401c80a90282012c33482c185f2105c1914141892618fa054c07f0051026e01980dc80ff124c32e4051813e1d8a021c419063500a601c8245006e00a404d8043062219a40258245082e0144192832305fa1b343de80b901be01fc36340438096091406082b30d9e010c32f80c106c61ac43e34043848a012c06080df006e0b0402186c901521ea435881408583091402580c101be08cc117848503de05e41c1834f0f5102a620b82450096030406f81fd0936195436386c900fe1ea40d1832701620f540458486813700e412282e9042218fa014c039048a00dc054804b0aa600a4334824501820acc10886cf01360bb2014c2450096154c20b80510d9a13e404d83110fd600a201bc035006e019c034884910320b022a9c0b90122037227cc2b30422026c048859a815300e412282e9042219a401c824505d2084427c80a909ca197404f83ab0fbe0dd43168365097210bc17f40a9848a0ba4108865d013e0eac05483750c5a1be424283670dc21d0c0a7879a89f300e412282e904221054272865d013e0eac316884484f309e42db431b86b60c92149c1df04290846060876882ff08fc0fa8491018201e43b487f90126039e05082ec8073039c01c862102fe18743f1861682ff186c073c17f0072039c11f809301420294330865d092203043b487f905d9039e2f385df02fe00e424980c10bba027c051809509d60d8c0f782ed07060ecc18d80e70952084444a40e7851e0a4c073860c863708341e885e282ff00e40bf81f5047e01e418d84f90cb90c6e32e866b0c7e19a418cc40910c905fe2ef8319007205fc2f380c10926177437e83630fc612a41c1860302460d7c1d9829304220b2a18cc1fd06360c6227cc5530cee191c1b38590863708fc03c87d30cdd0c6601c85e30bbe124406085dd09d60c342eb417f8cd621b43304039807205fc2e980a50c3500e60bf803907ce1874159c49301821da403c80dd11420ba20bfc2b302fe00e418c80a501460c6c2ef435f84d2174218dc49301820d8c0f787d504650c660bf83e7063221b43374319856605fc01c83e710da177c0fa85db04320d7c14285ad0c12171c0eb82150c7e19b4334843509dd0ace0bf82b3014a179c0bf82b3014a025405180390bbe050624d81fd092603041b188190e861e6c0a0820c856700e415981fd00f219ba159c03903fa1f4c03c85de82ff19940bf8893007219741f3849301821da417485dd03ea176c04980a10f8208cc2a18141026a010c06f831b06320f8432f417f8cca0f9c01c865d03fa124c06087690e86227c40c823305d2003c003817f026a0acc036804709f2228e13a8216912700e42ee81f511252286020874c9127197403cc4930182037406d80790d8d00e611f80390ba513be209858e807308fc01c8893019e17742e8809f0526162c2ef889509260d8c28884ef0705224e11f83e70bba177c436c0c1092613ac1b182e907060dd41bb838d06320f0408780d8807308fc2ee8039014602542a285e710da177a447c26504d612f425f888f0b6d21b624d81fd09260d8c24383cd0bc100e611f80390182177a01cc23f0bce08fc2ee81fd07ce126c01c85de811f09ac44940398926023c2758363090e00e4174838306ea0ddc1c683a705f60bac1e9873c83df12143a6874a8087043443682c080530bf4014804303de1ea2439c14d02b6150a2aac2ef0aa9049e093887290c72124431822e8f2b1e543e0435f84ca086404980a1014a150c2ca835f04d6171244fc1fd10321e54119486f893621ba40ec1c71039227625f84bd086a1392023c033008d226e21c873c913310d420983de912f10fc3d748958f4217421c9c393022603fa0e8c2f103a20cca449c1d7059d154e10d867702aa059c2a9489184f2131214dc05f05360754166488d86762232447c43b09c9222604f88888ff312443fc488d8f3e10d418180270e9d222e24d84ba8db71b6c0b08151106e024c2a148898122026c2a147158a22) (q (ReplayFast.packedGroup 6 0x1cda02dc1670211008608081070dde008402d410982aa0bba07bc10901ed1bbe1b3836501ed04e609a813904611b861a580288dbb07d411d82308d8708043c540c3882e120c368408d892a213a043c1fd04be030c04680868d77137c35d463386d20edc1c145db8c661d842168674888f1b7c21e86e887330c4c00885ec822b04541cc83be87ab0e6422340a7814e0f522aec0a702ce0872251c4350975108625184208a5b1e241ef400b8bc60c342ef40038016000c2a84283847e21242ed82750636200c29682830d7e02842ae8087017a03ca01ec4c3058a00f234cc1f5047e1d22343c49b04ea12fa33dc2f9082e05741f087bb08ea11ec1e68884804b00941b982f310b5195624083d10c59162e32a858b04ee16da32ac27304e21622210c42104c1182623e849709321822324c2850ee10c161b383048c5b00943ff4629815a026400a414b85f2105c368814b0f75189e24d88908c43028c4294613804e0baa304c2ff06e517f605180148beb012c01f8304843302ac1d5828706ea121410c420d815a02642a8413b841a126c09d888487d302840b3821a856708f40d640c3847a0fa4249821704321afc42480c300461e6a043c49b04ea07dc12e8803047a0acc10b82190d7e21240118087065d0fa611e870e85670acc11e83e9045d17b600480130f35068624881a0841f124410745b588221d621b0c1f706c116960a98896834309040d0459d800621aa1d1c491074515ce1b187c6877b12341de420f8816083a2b1c4930fad07a62b981e884f7124443f419b88f2066a0dcc27b03710a0e11f86b680870124021415184e20542074c27701d1041614181048aa70e944174343825e0d0a2a4c0350e710d7e249835e8a6f123429b42b184fa0ac229dc435102514ce0e3883a84f309d413c452d8bb607f424d8275100608fc41b825d0d6e21241da80a1026e0cb4079806b017a18a4343451d89261cea283c43b10dd1416008800910a103a607484a300210c1e36f83068993011407044c782aa059c00a41b782ba06da0d6c4910a6503ee07d81ac87e7055438643b583ee228a1b0c27102c6085a1afc36b01860e0a108c3ad04210d3e0ad814d00290d1e0fd850e858707d411e8218856707d411e87ce853705340ad8550842310f425f41e9893609ec2a941e78f5622343cf41b9874a20a20abc443097d00f62bd8029807a00a434041218ce20d8c2c8864881a302840b3821e805300f42f480290cce03443384029807a189c2f480290bfa158c2da8121014a055c2ce8123037214b433d86490cf2056617c81590e6506e605285630c9219e40d5c2f90eba0566420837682af0a1c05283ab108e139402c862d097e1f9421683608297028c351412582e61ff2090c03d0ccd04760fd8093043501461e58868807b04841a78051023a049401e861c824b04841a7811d00a2034430e411d80a2174a02cc3650f8901461a7812100a20164337803d849602941b1837706ea055c19d811d01fa0ec41c681ab037211e40fb81f9024a0e0c14682ed017e1f0c09982e903ce0fcc01e411d86c60ddc10f8219094e1afc0ad847910960baa02cc5e700a301641a780a50242092c18d80d1005201440a5829902b2012c28b80e10166047416585110d2a1c24304415980b20d3c090863f01a3092c05283630dfe0ddc1ba83a102ae05640d581b908f207e4092838310960bac068815b0f86131c0cc82e907e6068a0dcc24b056608420d5c00b068d056608783c082af092c05280e101b600cc01f82b301760a6a0a5c5f504960d8c2f7804b0a2e1f0c05d854904210166090834f0a8e177c1b185d70f86178417c86830d46205c1d0879680a3099402c80a50496087c10c8157090a07dc028858c80b309942a383b50b160d7c135849b0b6e223c1d083a70e7a10cc0d5886f09ca07a40dd81b9029605641978059016e0b0c1c343b580a20eac1da847d06ca139425f87e50a390ed61d5809f0a0a130423f847d0932125c2d283b50e790d3e1a78664898f03843f5807d02650d3e1a781210c360a6431e85dd07da0a1c13a85950c0e1e842888695106205bc01d865e87db092c35f86b70a8621cc41e43c582b6087a1dac24b0f950d1e125809306d602ec06e804b0bd90c8e14c84c68243048430e83c50242174c1b180a506ee187c17c8616863309743098260853707e4175414584060832090c1450cde05142d6829b028a0f1433485df014a0c8c090866b063218fa191c28707560c8a14dc699028b05141e283630bce19dc052837705f2191a040c469010211aa0a2c3c5028a16842d78363014a19520a2c3c50dfe0d8c0148621024205142f08673014a123c1ba837707420e9c43887c903f607e429782fb0c8105161b18723028a02941ba837707420bfc17c84970c86123c42585d503f607e41974121853205cc39b84a90a121a54283812309ee144429d83ed02420d1c2648031016a0ed428c829a8c430d8c2e786210bed0b0e03282c2828b178c0a285d68d630e8417f4621814a188234cc0290be919561bb82f90b4d18861bb82f90bdd0f9617e83e48c27044c079460d81421e722e6c2050d31166e0fb88048aa712f441a84bb074a10b42ac4289850e0a242db451d885a1cf2074c20501d217340084165893609ec26283a5075a01540b286c300110f161e2861a89f3) (ReplayFast.packedGroup 6 0x1ad42bd46ef88fe126424b843d0ab118d613e87a283e701ac0f944ab88fe186a17ac4ab08f610f41f1847f05ea18f2304c47f0c7912ae23f8499092e156223fc4ab092e126417f847b07c618d4304847e8c6b126424b847d004600242a7c3a706f111fe37786f70932125c23f80110052153c39e87570c69186630c80110026002401440af81f202ba304c6ef002512ae25586088e2718d437c871c8bc7004c42e41f18bc607c232cc3950cb11abe0ae86ae8ca7057408e464f871a0e541b9464b87fe026c3894639861a0dfa2ecc15b01421d9a2bbc64f0bb218e4325857706c602941bb82f90ca51c7e126871e80c3093403045e384861e22262c3ab0989106620c876e89930934264412f825e1d8a120c2430bc5000e12080028dc3019437045ff867e17fa3d8c42f0e251eb621e84908f53102c18683c88edf07b43b7479f882614c438947879002198a36bc3570dad14c617c85308e3f0d2c0bc871f0d8901863c380608f3b102c18687d08a6f02e429b479b83ea08f410d4799893e121a3afc1f9029a091c10d4717882e1cfa264c12f09911b9e245849f076e0da43d884d70f020e740fb8716868707d411f86c506860d2c376875f01ad0686202804b034106b60be824103da1b9c37681ac864f0cec19b832682970be4025814b0152053c0af80690d9a0d8c3cac09506ed1e4e1e682f08edf09343b747918136121a3c5c61306ed1e263c481290d4519860b086608b030c34386455b84d21d1a26dc48d0b010fa621a855a854f08fc0fa83e8846f125c06c840f084d0326217872480e709340ba80c9046e0a9c37686f3069601cc03d84da8ed7138c3b546eb87a210040ff8486857b00dc03387be83871354269846b0dd6046c15c81c3057a0afa3c4c1f105be0a9c1a5467384de19ca3c3c1ad008a1bb23bcc6ed05c907c612182e105ce07c437642d9849a0b643608771817a08ba0e0c0bd00d9042e05286fa80fb0b840e0810b00fa01b23b4c0a10d6a00523b1c1eb09b51d8623e83728eaf09243ab475986c6102c243474f874e0e8432b400380061d62150c0030541178e00185e28ce7000c33946e180061b8202dc00300b50bce00182f2824f000c09346138006184a372c0030dc919ee001867a8bdb000c2f6413b800604ea0a5c0030295056600181588357000c0d547438006203213dc00304f50d2e001834a877b000c1de41a180060682107c003041d1cce00188848d83000c3604237800608da38dc0031015031600180c48bd7000c2f5418580060612257c003095d16fe00185be85d7000c17542f180060bc2196c00306591b3600186cc865f000c19742ef80060bba376c0030ef11b2600186c8857b000c15e42b980060ae20e2c00303891a8e001871a8aab000c376453180061a8a036c00300d90f9e0e08186853b000c1978531053a22242aa40298aa20b142618028818f031c1c2408787ce021a2c0c3e70e8506b60d6858088b30f9c22c4447888e1602159c2b30b011cae40d858082b305642c041e783ce16020a0c1410b010b0616085808e171f242c0427b84f616020cdc19b0b011ba644085808daf21542c043a3874616022dac5b50b0106860d08580841f083c2c0433386661602365c3e710390e261c485808d731fec2c046ad8d961602344c7930b0118be3c885808ac31ba42c045398a7216022adc74f0b01151e3cf8580830b06142c044918f321602247c7b30b0112263da858088ab18bc2c044518e561602227c7330b01113636b8580830306042c0417b82f616021fcc3f90b0105de0bb85808307060c2c0430d861a160220dc4510b01104622a8580881f11342c043f587ea16021e8c3d10b0105f60be858087e30fc42c0440d89121602205c48f0b0110262078580880f102c2c0440588221602200c4910b010ffe204858087fb10342c0418987ce06220c5c3e703150fee202858087ef0ffc2c043cf87fa16021e4c4010b010c461fd858085d3113c2c0413387ee160206cc3cf0b01026e1e4858080d30f9c188406787ce0ba2030c6890b0100d6203858080670f9c20d400d89c21cd2001c06900ce018401980350a8e15843568003014a156c04d80d9075609240994003801a000a2adc06100d2019c3568547014a1bec2ad42a1849a09bc38582e103d60a822f1c04b01821ddc362834a898b1c642a984c505fe1fba2c0c5810bc519ce126870a8cd700fc403466181420872321c4130e25163e052858e8b03160433586430cc202941b1837705f219ca31dc1fb0d710a0e24584d481cb039412c408783ea0a0c24d880304ba021c40e863a8eb30b9c17082a90d811d0e11f81f5001e02e43ca82328e770be43ef473989c612ea387c3630b2100de0258245092603043df86cf006e03721f2c41707c906b6207819b03591c361b580bb07091c2e17382df025e0a821cbc3970b010bce17d82f310b11b960a5841701521cc40a782ec86270c4c009800900220bac17783728d4311dc1cc465588261842316c1f90dc90e4e08683928a7f0d6c23743978ad615d42bd84c30a7e15f42478363061a1b5c350811907820e5c1c6862d0caa07e424347098d7a0832383c26f11151be61d08874859f048c13582ce8de307d411e870684b7096c0e481ae821304242e946ef874e1822084c0a50ae1041e24d84bc813700d404d41018522)))) (q (q (ReplayFast.packedGroup 6 0x1fb436686c10de5032e0658241082e19a2065c0cb0c79031605c80950189032e03080670f7e18fa062c2450d8a0d2c06b40a9800609140c980450dda08ba001c245019602a406f8003019603141228045032a1de2054c00302f2031408b4003818a032c001824501521b041698770822f02f4116868d00d9032e0dd871e818b045c0bc8185069605d40658245018a037c05c80c10a82028c32e40c5848a012c02280c50c7d06161a582450992070406d41178196091416c851d0332012c31f40d1871a0efa065c245019603440cc871f0456037a068c0cb0d8204a43f640cb840207fc01f804b0699018612281a102fa09ec0308199007e01140c2820103fe0d32030c27b048a0184022819703360612030c27b00c205f420082450196019406881f50566045c0a6815b0a3a0aac10740d181a21782107c32f05e2116c19940cb834209140c286ed090a08040ff86e90c26032c07080230699032e06080cb06ee1972054c24503321c7c0228778806f012c01b80a900d203420f1c36705dd07860da828a82ef0f440bb87a883ab0ddc0e4c0950bf9070e33281f704da19320ddc1e1069506e62f287a70e71057e0af8716820f041c0df81b9037614842eb41bf8bc2197c0fb8756837709bc0dc85e509c618420dcc26f03ee1d5c082410784de15ec2c184e30e0e041c21686f88367138c21541b1886a12fa0cfc1dd0f7105fe0fd886082e30d2c07040c7890a07ec0634141882e1b42062c4930dda1dfc062412b8eee030437086c6824f05741258007007e19ac153819f03c6062a08bc09301720d0a081c24b0ca5039639487db00be075414a82c881a3083c05c814080eb1774037c6650af601d403781170c36040c3c3865f011a0a1c13a85950c0e034407285f30ab60a44288811d8d2a088c0b7803b0c7903960ae811d011a09d40fa86f1054e150c0ba803b0f1a0394195830300a103960df81b30332019403581c9019a218a068c65f00ea023413a8607050e09940b4806f0cc6045c30d80e5020617142d58091052617cc33381f5091a136c1538543079a0344217843d0ab2196426b84d305761162068c16903ea12341e6848702aa12e43d7838f0dbe0eba03ac1170c36039432f81030b8a01d4214866502d2034425d40758cca01d408b861b01ca040c2e280d184ea181c2bd824b047e16ac04885f280eb01d4332806f0cc6045c30d81030f0e039432f85c50aae18ac0b48835097610bc2ac838b01a2165413582cf024614542bd852707da0ca42d58297058d045e32f866504fa15ec082c2490119039633280e50cbe05a408284bd106a156432e80eb0c790416072806f0cbe026c143857b0cba18f4205830d07fe1eb431785590efa1b9a072c65f06560cc43328169085e12e425d8287075d03461d28630811b1af404640918522040434b8636811b1adc068854280df19740488667011a17cc24681f50cbe06c408b886700de0edc138855901ca11ec26783dd066a11a2072c17f0cbe02342f981b10122199c03783b704e212340e184d1020901be093808d0be6197c0488667091a05fc30d81030b8a155c332843502d204ac0ce81b9077a134c26b86070b2a01bc222828f0f4214442868525037616ac0728170837708f434941b18362197a0dcc43502d20a1c25d411789020da41b5827100b60f7a046c6650122199c32e848b044205fc30d81270cbe040c2e2843502d2023425d8287033a16543038123089616ac0ae84150bfe070c1d784530f0a0afc08b8632833b10d40ce41b1882618f20cec16904ea12ea093c19d0cbe06c40b381550a8607ec0bf809b081a049c138836d0f3106c632f83e90cc906763338091812205fe32f842b0cc9049e174865f013600d4093856108d20cd4296412b84ce09ac0ce8606824f0ba41fe86d70386127c24e85588207040c33241058d3215ea081c103050a12ec0b4865e8207199421f865e81ff07d43328285047e1b6a075c40b061a1df2053c3ed0af5024601e861a80eb12442f9405582d21eaa029c0eb1042129402980550aaa06e202ac05304ca19942ee807501fe015407d810280eb0194093857a80a7014c2e282670c0e17740fb86650936099404880750aa9024613280530b8a099c3038665093617740fb80a706560cc421084bf0122197a053c26500a6171413386070cca126c2ee81f704c207240d8882b0af1014e02985dc80ab06e408183ad0ab1014e02a805704ca1b8c2bd803d0cce0ae4029812b01fd015613285dd0cca20ac162862d02fe150c0828055014e0e941d6839301fe07d42ac82bf0d9210cc0e481ba82ff07ec0bf865e892308fc2bd443789be07a2215c27d02d2128a0cec1e90b290126024819c84e310ac21b855881db09c40fb859307d61984076854281df177413a868701de02441d7447f83ea100424342f58af606ac2ba427388160d8c31c421584fa1d9a006c495001902462ee855904e607dc07d855d043a05542a1857b0122197207dc27301f61b8a0b4c4910956125c24c86f70922186417a847f093611ec30481690aee058c30385c503ae099c10a86630ddf1dd431e46098bba05742d5457788fe177208fc577023d05c62bb817089d315dc274405f8aee017a248c47f0e3a17720b4c47f0932125c2ac86ef09221822007c005001e05a238ec27d05ea05540b3847f0a86) (q (ReplayFast.packedGroup 6 0x63403085dd0bca175c1b18723038a185417c85910a620e841d383e3012a1cf40a385eb0456063a030c0610c3609f4082406186c61c8c05285910c2e0924027402f8cee179c337864710861992015c173044e02cc22e802f041613e4015867f038e178433c800d0c3d00be22e802f020e187c30d86170c3a1c14030402f8bce070c312401780be1cda000c05f0e6e017c109817304420a641488297052a00041f785290a4a1a3c281852b041600bc11382a30166005c03880b50057047c337401783be118400b819106aa00aa05ac0e503ae008413c86bb016a141a08fc6770bce1a0433280a504c1039607284df016b02d433c40e58a0e07a401082cf095102d621a820909be104c2f4858f0ccd01c633a85e50c8a19f43318275006302940d5400180be00c40b98685044e14a4281800080bf142427b86848063148c016c5250d09000605a851f09f60a5c109802d000202cc018829509d2067c038817303ba005c0c7811f0a3613f428c830905220a6434285290a4a1a3c29580e500be0994105814905460b3c25481ef04e20e041d983c7073e099c0d886ff0cc509c63368671086e19ba133c66f0c8e185433241ef8cbe19a433b86ff0b2d017e23080b506aa147c279805e838b10a421f822b08bd01a617b8306801b1254270827d001a092417082df069604a40e28068838f099c0e385dd0bd217940f787a7046b0f2c32185d6838f01bc11a81c70c45099e33285e70d020294337826186c6122c275859100cd08d621580dc842715ac11a857103fe161c2c284950aea15fc342857b0afa14a424583630c2a084c06186f9020214f42ea425983f2209a11ac58504fa08a42bd857f022f15d423b82f50d06045c17c820d096205543c7422b83b20082114c22904560e9c2bd422b84b215fc13e822b046a10bc1e5857d02fe15ec1b1848703f215440b3871084b308a41d0857a84af159c13e82470562129c106829b042908ae2ba822b0af509560ff8570810f0ad40434245850a0082095c57b0afe09142b882550ad608ec095425584fa15aa095c70901ad03262bf857501921be409542458ad607fc2c384950aea15ec2be83630afe0334106859084830ff4344423d82c60082116c16707fe1cfa115c4970e2508a6115857a83ff16140ff85830af615ac114822b8afa1f342ba82f90afd08a637c857d06c615d4114820d0b2215fa114c42d07a6190c2bf420f8c9200820ffc57f08ba07fa039c36306ce078c18786ad00e507fe0ff84c3058a13942c1857b0ace16140b4811704ca0e5c2be832305260d8c2ba856d0ade1a0c0fe84930baa1be20ffc58509860b14272857b022e15f41b185750d061be425b8724822f045c07186f883df130c2f085e70bba1e9c36c88090e79079e24b841d0975071e13e82490d6a1af42638769043d064e2a380550d62064a0e0c553004106ee2c883a9090a0d9c1b2833f0bd90686009800900220bb20cdc3d105e106660b486b2832f0cec19383f1063d065614f8256832705a40f3418590f200820c1c42d113505e61d3876a82ef0adc12e415f839606bc0e383ce821309fc010408784ea021a06ec61702ee0be40848376809f036c02780dc806707d4240847706c60d9c1b2805b07be0f8c17f82f906020cbc18780330306057c3c6417786c618720bac4990625053e0a78072825718542be40f7849a15ea071c4971029034624980cc8197126c0b4860a818b06ec15040218b8a17042b480210b7a16dc06287570b950316242812b01870bec056837680d301ac156828301a21362010c0210b9501861b187c30f3d017e1ec8190804317142e48569004216ec2db8279014a06ac2e0402184aa017c2c680210b95017e03485b900c2172406182910a221a5411280b30a1a09642db85c501c618ec062805e818701a42dc829100c2144434a87370b3e17242db85c50d5e1704061867a80c3172c03485b90fee1624010c5c50b6e02ac14485c1004205d410e40218b8a01842db80ab0b960eac02c80cb097e0dec1ba833d05f60d9c41980f70041018603085b682eb1d740fc81fb05f6143a0afc42507f504d61e68203090d04ae0fc83468237016c10e411782d212f206bc27d069103560b48790808f0d2c023877680fb01f416f40cd83fe215a02fc44f0b8100ae02f84f10055032e23e849709320bcc2a785c2818b05541a940a9880a05da039c3cd028101a62e285690b6e07d411f80a500f2171a030c5c101f2162c05581ab0b9101161d0872c806f04441ce401d814a18fc0ac86688037091401b849301821b3c034801b0e961c34177401b80d200dc12280450a3a05f415e801b0926030403c80d5003a1b3c17680610f0101a601b8245008a14740be82bd00f202842ee4061892604ac2668074808b007401b80c1048a08a42ce81ee8037007401b80c1048a037c00d804b008a07bc28e817902fa01b408d80670a69007601b80c10dd2007401b80c10dd20af41228749090607bc0af865e806f19a432e80370c7d007631e82bd0c7d000e030804b01520334001801d029e065c039847701ce18f200ec00300c202a406080b9003a1502030c24501960c2c1a580c500c201a42a180b901bd01a6065830b0006008c0c2406180c20af4034863e818b000c12281350de61b04154877080d3018415e8069018a0c2c1a582450e42) (ReplayFast.packedGroup 6 0x49e1748120823b137c090411b89c20482083c40d0241041624f812081ff127409040fb89160482077c48d024103b625d84c10722125c19d80110012004c17540e983ee04ea045c27d0115031e19b8196808f090c02340c5890a046a05ec415024d029e23c80c6813b12942e6403f849600fa046c10500e9021e1e587b080fb10b411b407789261b0a03ac01b0c35015e016817c80a7078c3ca4049874e055a01ec23b03ea1b7403e82328037177400d85f3026e012430380310b56029c00d85f3026e012430380310b560a4403a865f007a048433284df048a198c3aa8511023a15ea024c6650bba07dc32f806f007a0484250801b0be604dc13a84df0cc6012428885130d2a14042bd808d049619742d5848b000205cc39b8125088a1f841478701028e0dac26e821d013a0f52024c2c5007a04842ee806f09be198c13a81f70cbe128400d813700a6015c11e81b1037a03140a481bf00ee12a40c581230c7a01240d3814b0d5203b412940498cbe00f4090828f05720b340e981df0b56105c0244053807a04842ee806f09be198c13a81f70942197c0ed82cf0952084404385591042014c381408783ee09d42ae842f0e3203ec07782590a85015e02b810702ca070410880e90a85006e00d857b01fe177200dc1370036197c01e8121058a15ec2ee806f047e0a9c26d808d0a86021c0aa8839013a0544259865d0c7a0fcc3d783170ac5021e11f80870b3602f427341378bba18f409b865f007a048433287ad0cba026c11683ff081a0c340bf84550a8615641b48214826f197c04d803d02420b140b4849d093e01d42ac86ef09cd006e00d857a818b03140bb40938096056c297809310ed032e13e821e8157032c33b826b015612a2065c1d701e6178430581f70cee09d4065818d0c82197c334857f06c6221c08580a50f860e8410e816b038a04dc18c40f380621d1c14885110d2a089405986410cbe084c33440ab81561782066c2490afd02ae32f80ab0dfa19a205ec48d056a12840fe8537046608c405e86cb04c60f5407983510736114c066818881bb121406e410186ea153406e4077894205bc0d4810102c201dc15c427783ca0b7c0e6c41b039a0fda138c35b10f9099e299842684c3176c29d867c809f02ec027425b874a12a2115c0f90761061617e81848453106c2354227885a08dc29986b8844717ec00085b2844302ac25441d182d2074210cc5ab0ace169c2d680a506c616442d74069863a0c94034801e836f06dc10d409f813e12a20d2c2fd0b6905f617c86d50dc902a620580a880e71cac203817d013610041d1873100e504862f486790b0e199c0528120832b06940ca41c78286071a10ac1f910ad003617c80a50da60032109c363089902a6202804b01521604366403f814200fc070420f83360c42045c09b02d218d41a4847f0116016a0a5c4b1082e17fc1f283af0b7e1e0a072c24501ca197c0a582450976125c24c80e5041e0e9c43841af815a07a424181ae841b07ec04c81ae83e70bac1f041ef807616c20eac23d02920f8a0e1c1c30d6e0754297411f815a047c3f840dd8386037410e41b5814a083206ec11f03c5008606e8020802f005c010415f836a057a077c1b501dd055e0ab802081db03b401040ff81fe00820f4c87b004107760da81f283ab183401041cb836a178a007c1b5001d071e0da825a838b06d434841c38c5a00820dfc627004106f61b0802082cb059401040e981d200820dcc5a50041015e02b802083631d9401041af8ea200820d4c3eb0041069e2c98020833f0e1c0104199836a072a0c8c4f5004105b60da816c80bb06d402e418f886600820b7c1a9004105ae0da816a82c706d40d74161837a00820a9c443004105460da828c829710ec0104149887e008208fc1610041041e13b80208077160c01d867d0bca09d4083410182a2008201dc5e50cc600ec12381010cf9045e0ae84ae807719d433186230bca183c08b8599023e17e414887f70a221a54111816f0b0600ec322411f8bca05743cd80a50b05041e1258651020d045e2c181170496179208bc117013e198a08bc6750bca05742578662820f1afc35b801482030ac413e84a70c520d3c10a40e58332008206ec1690fb103160d38020812f0314339407f882e052a038c2eb06ed01862248000806301840178061006201c430d85dd0cbe04040488695004214440b187f70c7a12a403f809d012e13d42a1407180c200c403885d30bc2175c08082910e761a5438a84a880e300c403880b581ba187a038c061014a040404886950042144414287f7095213140f7406180620634110856b04a615c42bd85850202086434a85650a221fda018c03100bf15fc2b5857b0b0a09f408b822880630004222802f006209f42ee85e10bae177c0b4861505f200b41b183a7074212dc2c887230e7a0f8c04a8427026e0cba018c02f0062178432f86690c821ad4326836303f2030c297403182d200ac2ee85d70bbe06e430a8449074217a43cb84ec8057092404686b50d7a003418082ea802f005c015402d89021f0c298402b87c621ec0a981e303a9005e21884410cad00060168000801b0924052875b00b60dda000c017051e017c000821302e613fc2958227016600ac017800d00c2187432e863f0bbe09f4018400d8bc219d430f81bf001a082c352867880c3))) (q (q (ReplayFast.packedGroup 6 0x20dc0e185f7049616bc0ef801b01ba01240348871031e12ec32087c30a5e01e4305819f026e052c3c0866880f309a407940698cee016400d40658cee004412286f700d601a403284be80d7088432f40698cee054c0c788710cee016432f4065838a006a031c11d01c9014e029854480ab04ec077818a809b0cc4195822b085a074c11a85e08097041c0be80ff04ce0fea01cc1a50151004600885e080530d8c0e2809f06e9001600280e706c61c6c2d640118c82006c00880390cee004400d85f7053219a402681ff0246092c02580290a2e0994059850b059501360e282210df500a635f84a7036a0f140144039807207fa008c0110ced010e07581d6802307fc00d82c5014a004410c802703ea00de11f803580f219a2008c01b014a01641628245032220dc08f810100520e9c0e28011092e063c25d81bd0b5e00440c785f7053200d43d082690062144403e850d032900d6008801b058a19a430580bb016e067c34d81b10cb61a9a002c0050609009e2fb80ab0c3d009607781610315007e00085a8803305ac0b2806c8017026c23f400981de04ec0cb400789c6001c08386f7024e062c090816b02ca04ec351806d003e002c39a868b071a10b400481a10022004c0cd831107f610240c3400b800e041c27186f7024e062c0b5815102761a8c0b2806d003e002c00c82110c7900663a984bb085a1fca005c4e3000e049c08386f7031605ac351816500da007c09d81510242042413e82d105aa002c2048019077e00941b187f300fa08b43854025803e1564216822708da0df403d80df0af5007e21c835908d90066003810709c61bdc093818b02d61a8c0b2806d042200d4090838d072a055c37b84e30e5e1972005c007020e138c37b812703160b54168827d021205ac351816500da084401a813b02a20484235833908de10b403d87f3072a055c18783f701da061c0b681a3004e008c07086ab0af5001e271808107fa010c137810904fa002c003884d003e00641fe84010912009400481a10022083a012c0d902be01f200cc0250032125c25c401980321562012c4ad085a1fcc00480110026102c2a0401f800e002c02a804304fa02041fe84e3003e1a8c108846f00da197c01b83f70302177c10985490481007e24c800b004a0464088801f068a0132012c02506ca01361b4865c806f0c54022402581020094021827d0bbd00961dc8388803f046401b400789c60204005840f000e0d5c23280190ab2126425c401982ea12e2003c40f0016010c13e81bf01020ff42718019087212b4233801f000e00941898059008a0d9417d80af0fea021404482130352018c3b9810f009a0b94192825102660fe411c4025803e00642338043095a10e420d840f001609f40df81090102138c310834b00ba0c4c02c808306ca01b43b982e5019e084c2ef4007803e010c00c84ad0872002c13e81bf04de02041fe80070fd202040d681e10af9001e0d6840f034204cc1fc83f506ca10641ba8487011202bc0038206803f02041fe800b00aa006421c801e8033103c005805501020ff427180250032007e11b801e8033138c04083fd008606fc005840f04e208c4012847105ba0b6c20d806d04fa1db411b865d00320c94026870d017e02c406d401985ee0d0400c8320804b12e423e84990049002e021808107fa138c25b800b03ca08a2005c08100ca0e840eb83a700860424137800b02c601f442f400b810201941d083a707fa004c207807d027a0fdc040804304fa002a032c043037e02041fe865d08160c343be877b03a5010e0408043061a0192021c043081601960c1865c803f0c7400f83248087031c24c84e3097a096c1c78069008603b412c808109c6060c1fe818707ce01940358277039a0b8c09880d3089a1972076c3d1027d010e0348183010205ec076804300d903b60f684e301da043407b82e681db138c34e857a80d3031c27184990976060c040865507fa0fdc2328068818f02041fe84e301da031c0028263047a00441ab8439109a09c4260823108360cec190804d03e2061c25d847b08e60f22076c4e301da08f441a801281db020427183fd092e004c1ab843901da0c74131c183010208de186865c818f138c11b823d001202041ab83fd09c610e42608469030615ec02080c684b3138c0f8812a847b125c40f42378a86060e04084e30ea6060c1d38237097610b442f81d78426075c139423789c602040c183a70ea6195424b887083071d4c41284bd05e61d82040c4e30c7a02043a98183087210b4282418389c618f404081830d16130424b8193874e14120c1c741074e0e843d281830975020613e85d6806b05a40c98435006a111c20780808467093409682e6846310243a2422d8286058a108c3fd0a7d0156271805483fb027c37d41e186c6084c139879d023201640d841db870a075e08c81b081f303e40f0413181f204c20e9c0f9075d02c607c80b080bb03e402e40f581f203d2078c0f901e103f607e84a8825b04b425441c5875612a20e0c287095106fe14084a8837b130c27241b189860f020d4c4c30785069e261845a8243134c090419789ae04820c5c4d50241062626c812082fb10440904177877604820b7c457024105ae157812082cb0ab40904161857604820abc3b70241054615281208297132c090413b8556048209bc4cd0241) (ReplayFast.packedGroup 6 0x1e01b80070016197400880190c790046005865d003a004431e403780161992008c039002100ce00585dc803b002c2bd40198136044c01e40118816026c089830d05820452005c011003a02a400c840103ea00cc005401d803a175a019c13d00650066200813d00e60d941d086eb01aa080401b832c8023006408380a900e6004401f8089010a0c3c021804b032601cc0428043020e012c07b80a5027a0de4031836700b6031c049404b80e6029409e809b06ca0e843db80d502aa0594196404381360374025403f803a004431f40378146059200ec07300ae00da008c019020e02a409e807301360d8c07f8011014a05fc0aa8070802301cc054802901360064083801d007e0d8c07f813d0eb2004409a804301f201741d387f301ba05f4213806b0096050c12782ed012a013a035c09b024204740af405d8f9a039407b4043840608141a6401d86c60e840ab809d03fa1a7c00e8344807f01cc02b8078803b0e0c05f80f0803301cc00c801d0bbe0066054813d00e6026c20583630eb203fc00c80a502fe07e403840198086175a008c0a9029e046c083807300d6004400c8089014a09f43ab824903f20c3c10f815b024d0066054814f020e01ac0088019023604f404d8037061e00fc06380dd0fe60d941d0837301b20f240768126807f041c054813d013612e4404803f00960e9c1cc4037826a02a40558113022204ac04380450395006608d813d04de00dc0f38753106a217a008c0a90236041c0038135027a01cc04d808300ae048406f809700220c3c08c83c900ba0c441ae81cf025e05f400c806d0fe605dc0cb406b8152053c08d8107027a01cc04d8759027e043c01f80c701ba1fcc1d0815700d61a7c0fe834502d603c201fc107026a02a409e809b0972202425d83a70fe605f401f81c7084d01e604d811300f20442087c14f02a602a404d813d06c601cc08d810704de02740a2803703ce20d4087850482a701cc1b180ff015204fc08d8107000e04d409e80570242025c008811906ba0174097801900d600fc3f9414f815201cc0a7813f0bbd053e02180a900e6175c09fc27d005504d6054809b0162052409f85d6813b0d9404e813501fe0cb2093c09b0792118c188407382da053c02680a88067031c06e8398801704f4039800b06ce00cc02d8126829f15d4021857c8043046c01040b18292053c0a98149027a09140b084bf05d60dc40c8403b816200ea0b6c57d0aea0d8c3ce81588087010c07a4135894a04d2002c793000900e601c80048017002c00240d181a200120b4c1850009059e130800482cb20b40024163835e00120b0c20d000905760db800480e701cc002405780ae0012045c08b0009056e0e8800482b31c3c002400d801a00120aac2150009054e0ea8004822f045c002402d805a00120a4c149000900860108004829f07a40024017802e00120a6c1bb0009052e2c88004826b04d400240c5818a00120a0c14f0009035606a8004827f192c00240e381c60012019c033000904f60b48004826f067400241338366001205ec0bd00090236046800482630504002410382060012043c087000901fe03f8004825b1c9c002412b8f5a0012093c3e90009048620380048137026c002411f898e001208ec451000904662238004822b123c002411387fe0012088c44f0009043e29c8004821b0ea4002405b80b60012085c7af000904260d58004820b13bc002405180a20012080c1b9000903fe391800481fb0dbc00240f785fe001207ac615000903ce35e800481d7168c00240e78dea0012072c719000903863cb800481bf1cc400240dd885e001206dc3e1000903661eb800481a7059c00240cf82aa0012066c4130009031e21e800481770f6c00240b987ba001205bc3e3000902ce1e580048163105400240af886a0012056c15d000902ae17c80048153179c2c280890c8d024e002809b07c6012c17f4089800a02940ac4085800a029404d84070e62092c0ae810307c2019410d402b80560012041c005014a026c203873102ba040c3af81f281031df40ed837e80f709f4124807b07d901f60ee82e4807b1a2401e87a9039e069a03dc18d04fa0ac412b85d9094e06d40f1807080f30c34160406b81f604140ab819680d302540518544806f0a8c01b4011825a093408d81bf05c20044119406583f20baa031c6ab08061a841bc404d81de04aa024c04d0e7900fe08380ff02fa062a012c16f0049001600285e0807b107c20e8688806f05440c5401b89321f9a002c65f000a187c33b827d006e129c00d857f0eae029424281f90f1500de00280cd0c3d00d61518189031603ec08a4027827603bc01e401b894e087c10b80ad03f214ba008c1eb0031001600d857f000a042c33440058afe009c2d780a504961d0c002867700220c6c30580350bee0a443fb85110d2a17d411280b30a2d00d61d083a710e2092c052831b0dee1d0c0fa879b058603bc2438063096a108c05c86010316044c07a402780920b1401381f5006e15fa002c57f007e01ac01a818d0496006c10d814d0cd2024c002406382b605342974035858a01ac2d78049004e08fc01a803f80920b140fa803f004e16ba01fc01b00d615fc0fc81fb0a5e092c0ad821f007e03f42a64037814a00da024c65f009202942bf40498afe19dc0c880650022018c33a82450dee)) (q (ReplayFast.packedGroup 5 0x564022806901c2042c0688147024a173a00bc5e70bae002c0a480ab005a05a40808052802b002c2f380290bbd004e2f280150bbe175c00980f4802b002c2f280370bad004e2f383a707420122008c00b000e168403f85d6800b001c00581ef020602f4056803b049600140ae806501b5003e00085d28017000403a8001000e15ac007800b00221614026856d0026159c1298091041615f41da831b01f60d8c074401381921612008c56b00061612007c0010ae1003600080b48017000412a4009838204f411081c5043a12fc01980bb06f1000e12280228003001c00580090002017c00180670c7e1efc037400b8012000402f8003005618fc16b86988003002402f82490002005c2fd4001800e002c004805f04920004007813d0236008413e80110d161ad4079832d006a00c4075400b8026017a000c00700120034124800b089200540c680010446005e13e80110d6a03cc2a54015801a004e004821900f6003e0018646801b000c2f780070016018400380090006019c32385a70c7e029c073400b8012000c32381330c8900262eb8003802600fc001800d04fa0232001c013007e04f400c80030486003c22e800b0236008409d80550012005c00a865d0486030402381cf045d005601f80ab0c9e00541df4017825201f200ac243027a0d8c01c80d10ae5002e00c85dd007e002c2ef400f802600642ee8243000600fc09e80ab005a006c02280170bb602dc007801d023604ec07784b902721d3c0e48015004a01040b8401d803600fc005866c803317740038013007e02ac03f8045003a046c0708707003100760038013003601fc00e40138ad6007c2bd8007007e09f408d80e3027a20d40138735004200f43a985f10b52004c01880350c09007e2bd856b007e04cc13e803d003e08ec06b80f30369007e0038043089215f4055836301ea0564061801f01320144067832e808702ac33680f502b21d3c04c811f00a1008e0a480b102c2058c002400b815604f41b180f502b2124c1d083a70102002c0d0848700a2008c3a6401d803a179200fc007074e0e8400f85f0803b010c003401b815600fc066813d09c602bc0bc80b900360072021c5a100c2173a01ec247007900fe2c285e7001a199201ac1f704da0a8c0a8825d04be066401a403d815a050401e847508f6120c399821a807b02b4098403980ee0d7c154813b0c9e06c201bc0cd0156027c082812d0abe1f740a6403386ce031200ec4750015006600385cf0b4200c42e8400b88f6120c0598398800f001c01980370016022c03a4007801601d4003800b006600dc08d806e800f002c00380748023092406980a10195) (ReplayFast.packedGroup 3 0xc00080748007002c003800f0022000c0048005001a048c009808f0a220054033863f06c61efc2f7806102e603ec3f040158016004400780a5021a052c08484b706ce016c07e40138016003c00980a50b4e092c08b40138016015c10c40058016001c0078011014a001402c81670026019c32282090c7e04dc3df8603006217ba009c10502b219b2002c00b001e004405281ef000a02bc08285a6802300bc0054009801600bc005800f014a00240e281f903f6059414e400f8016001c0088013002a005c0ec800f0bce0b3c09e85130a02175c2ef80ab06c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h48 h58 h60 h64 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u58 (R u44 Z3066 44) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1277 121),Z2644,Z4052⟩,⟨(R u71 Z370 71),Z1542,(R u121 Z2942 121),(R Z4167 u62 62)⟩,⟨Z701,Z1758,Z3510,Z701⟩,⟨Z956,(R Z2218 u108 108),(R Z3955 u12 12),Z956⟩⟩,⟨⟨(R u65 Z67 65),Z1341,(R u101 Z2736 101),Z4074⟩,⟨Z480,Z1581,(R u121 Z3144 121),Z480⟩,⟨Z772,Z1867,Z3663,Z772⟩,⟨Z1021,Z2361,(R Z3981 u26 26),Z1021⟩⟩,⟨⟨Z182,Z1425,Z2798,(R (R Z4108 u36 36) u50 50)⟩,⟨Z529,Z1603,(R Z3210 u122 122),Z529⟩,⟨(R u65 Z853 65),Z1957,Z3898,(R u65 Z853 65)⟩,⟨(R u71 Z1161 71),(R Z2432 u112 112),(R Z4005 u36 36),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1498,(R (R Z2884 u52 52) u64 64),(R Z4135 u42 42)⟩,⟨(R Z598 u108 108),Z1655,Z3294,(R Z598 u108 108)⟩,⟨Z907,(R Z2061 u112 112),(R Z3936 u62 62),Z907⟩,⟨Z1213,(R Z2591 u122 122),(R (R Z4028 u26 26) u50 50),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1315,Z2676,(R Z4057 u43 43)⟩,⟨(R u65 Z421 65),Z1546,(R u121 Z3036 121),(R u65 Z421 65)⟩,⟨(R u71 Z733 71),Z1765,Z3577,(R u71 Z733 71)⟩,⟨Z966,Z2222,Z3961,Z966⟩⟩,⟨⟨Z87,Z1378,Z2753,(R Z4080 u36 36)⟩,⟨Z484,Z1585,Z3187,Z484⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z3792,Z790⟩,⟨Z1054,Z2373,Z3989,Z1054⟩⟩,⟨⟨Z186,Z1432,Z2811,(R Z4113 u36 36)⟩,⟨Z541,(R (R Z1628 u28 28) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64),Z541⟩,⟨(R (R Z889 u26 26) u50 50),(R u37 (R u7 Z1974 7) 37),Z3905,(R (R Z889 u26 26) u50 50)⟩,⟨(R u71 Z1169 71),(R u121 Z2516 121),(R Z4011 u50 50),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1503,Z2906,(R (R Z4141 u43 43) u50 50)⟩,⟨Z631,(R u37 (R u1 Z1672 1) 37),Z3328,Z631⟩,⟨Z911,(R u121 Z2102 121),(R Z3941 u12 12),Z911⟩,⟨Z1221,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z4033 u26 26),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1325,Z2683,(R Z4063 u62 62)⟩,⟨Z467,Z1554,(R u121 Z3040 121),Z467⟩,⟨(R u71 Z742 71),Z1814,Z3614,(R u71 Z742 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z2310 101),(R Z3968 u36 36),(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1389,Z2786,(R Z4092 u50 50)⟩,⟨Z491,Z1590,Z3198,Z491⟩,⟨(R Z806 u112 112),(R u101 Z1901 101),Z3854,(R Z806 u112 112)⟩,⟨(R Z1072 u69 69),(R Z2379 u112 112),Z3995,(R Z1072 u69 69)⟩⟩,⟨⟨Z284,(R Z1444 u124 124),Z2839,(R Z4117 u43 43)⟩,⟨Z577,Z1633,Z3257,Z577⟩,⟨Z895,(R u101 (R u71 Z2000 71) 101),Z3914,Z895⟩,⟨(R u71 Z1175 71),(R u121 Z2529 121),(R Z4018 u26 26),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1531,Z2911,(R Z4146 u43 43)⟩,⟨(R Z646 u69 69),(R u101 (R u65 Z1704 65) 101),Z3353,(R Z646 u69 69)⟩,⟨Z924,Z2161,(R Z3945 u12 12),Z924⟩,⟨Z1228,Z2626,Z4040,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1337 u122 122),Z2692,Z4069⟩,⟨Z476,Z1560,(R u121 Z3137 121),Z476⟩,⟨(R u71 Z749 71),Z1848,Z3620,(R u71 Z749 71)⟩,⟨Z1017,(R u101 Z2317 101),Z3976,Z1017⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1393,Z2793,(R Z4103 u36 36)⟩,⟨Z522,Z1595,(R Z3205 u122 122),Z522⟩,⟨(R u65 Z845 65),(R u101 Z1934 101),Z3881,(R u65 Z845 65)⟩,⟨Z1124,Z2421,Z4000,Z1124⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1470 u25 25) u61 61),Z2855,(R Z4129 u62 62)⟩,⟨(R Z594 u108 108),Z1641,Z3261,(R Z594 u108 108)⟩,⟨Z902,Z2053,(R Z3922 u42 42),Z902⟩,⟨Z1195,Z2580,(R Z4023 u26 26),Z1195⟩⟩,⟨⟨(R u71 Z365 71),Z1535,(R u121 Z2938 121),(R Z4157 u50 50)⟩,⟨Z652,Z1752,Z3390,Z652⟩,⟨Z948,(R Z2168 u122 122),(R Z3950 u12 12),Z948⟩,⟨(R u121 Z1270 121),Z2639,Z4046,(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1279 121),Z2645,(R Z4053 u36 36)⟩,⟨Z386,Z1543,(R u121 Z2943 121),Z386⟩,⟨Z702,Z1760,Z3515,Z702⟩,⟨Z958,(R Z2219 u108 108),(R Z3956 u12 12),Z958⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2738 101),Z4075⟩,⟨Z481,Z1582,(R u121 Z3149 121),Z481⟩,⟨(R u48 Z774 48),(R Z1868 u108 108),Z3758,(R u48 Z774 48)⟩,⟨Z1022,Z2362,Z3983,Z1022⟩⟩,⟨⟨Z183,Z1426,Z2799,(R Z4109 u36 36)⟩,⟨Z535,Z1604,Z3211,Z535⟩,⟨(R u65 Z854 65),(R u37 (R u7 Z1962 7) 37),Z3900,(R u65 Z854 65)⟩,⟨(R u71 Z1163 71),(R Z2433 u112 112),Z4007,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1499,(R (R Z2885 u52 52) u64 64),(R Z4136 u42 42)⟩,⟨Z599,Z1656,Z3305,Z599⟩,⟨Z908,(R u121 Z2093 121),Z3938,Z908⟩,⟨Z1215,(R Z2592 u122 122),(R Z4029 u26 26),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1316,Z2677,(R Z4059 u50 50)⟩,⟨(R u65 Z422 65),Z1547,(R u121 Z3037 121),(R u65 Z422 65)⟩,⟨(R u71 Z736 71),(R (R Z1787 u36 36) u43 43),Z3579,(R u71 Z736 71)⟩,⟨Z969,Z2276,(R Z3962 u26 26),Z969⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1381,Z2780,(R Z4085 u42 42)⟩,⟨Z485,Z1586,Z3192,Z485⟩,⟨Z795,(R u101 Z1892 101),Z3826,Z795⟩,⟨Z1058,Z2374,(R Z3990 u42 42),Z1058⟩⟩,⟨⟨Z187,Z1434,Z2813,(R Z4114 u42 42)⟩,⟨Z573,(R (R Z1629 u28 28) u64 64),Z3244,Z573⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),Z3906,Z891⟩,⟨(R u71 Z1171 71),(R u121 Z2519 121),(R Z4015 u62 62),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1514,Z2907,(R Z4142 u43 43)⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),Z3333,Z635⟩,⟨Z913,(R u121 Z2106 121),(R (R Z3942 u12 12) u26 26),Z913⟩,⟨Z1225,(R (R (R Z2616 u49 49) u52 52) u59 59),Z4034,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1326,Z2685,Z4064⟩,⟨Z469,Z1557,(R u121 Z3041 121),Z469⟩,⟨(R u71 Z745 71),Z1817,Z3616,(R u71 Z745 71)⟩,⟨Z999,(R u101 Z2311 101),Z3970,Z999⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1390,Z2788,Z4096⟩,⟨Z493,Z1591,Z3199,Z493⟩,⟨(R Z808 u112 112),(R u101 (R Z1904 u69 69) 101),Z3861,(R Z808 u112 112)⟩,⟨(R Z1073 u69 69),Z2382,(R Z3997 u62 62),(R Z1073 u69 69)⟩⟩,⟨⟨Z287,(R Z1445 u124 124),Z2841,(R Z4120 u50 50)⟩,⟨Z578,Z1634,Z3258,Z578⟩,⟨Z897,(R u48 Z2025 48),(R Z3916 u36 36),Z897⟩,⟨Z1182,(R u121 Z2532 121),(R Z4019 u26 26),Z1182⟩⟩,⟨⟨(R u71 Z361 71),Z1532,(R u121 Z2935 121),(R Z4153 u50 50)⟩,⟨(R Z647 u69 69),Z1749,Z3359,(R Z647 u69 69)⟩,⟨Z926,(R (R Z2164 u108 108) u122 122),(R Z3947 u12 12),Z926⟩,⟨Z1231,Z2630,(R Z4041 u42 42),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1338 u122 122),(R Z2698 u124 124),(R Z4070 u42 42)⟩,⟨Z477,Z1562,(R u121 Z3138 121),Z477⟩,⟨(R u71 Z751 71),Z1854,Z3644,(R u71 Z751 71)⟩,⟨Z1018,(R u101 Z2320 101),(R Z3978 u62 62),Z1018⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1421,Z2794,(R Z4104 u36 36)⟩,⟨Z523,Z1597,(R Z3206 u122 122),Z523⟩,⟨(R u65 Z847 65),(R u101 Z1936 101),Z3883,(R u65 Z847 65)⟩,⟨Z1126,Z2424,Z4001,Z1126⟩⟩,⟨⟨(R Z296 u69 69),Z1475,Z2856,Z4131⟩,⟨(R Z595 u108 108),Z1643,Z3262,(R Z595 u108 108)⟩,⟨Z904,Z2056,(R Z3924 u43 43),Z904⟩,⟨Z1197,Z2586,(R Z4024 u26 26),Z1197⟩⟩,⟨⟨(R u71 Z367 71),Z1536,(R u121 Z2939 121),Z4161⟩,⟨Z685,Z1753,Z3430,Z685⟩,⟨Z950,(R (R Z2169 u108 108) u122 122),(R (R Z3951 u12 12) u42 42),Z950⟩,⟨(R u121 Z1271 121),Z2641,(R Z4048 u62 62),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),Z2646,Z4055⟩,⟨(R u65 Z415 65),Z1544,(R u121 Z2944 121),(R u65 Z415 65)⟩,⟨Z703,Z1761,Z3572,Z703⟩,⟨Z961,(R Z2220 u108 108),(R (R Z3958 u12 12) u62 62),Z961⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2742 101),(R Z4077 u62 62)⟩,⟨Z482,Z1583,(R u121 Z3150 121),Z482⟩,⟨(R u48 Z778 48),(R Z1869 u108 108),Z3784,(R u48 Z778 48)⟩,⟨Z1023,Z2365,Z3986,Z1023⟩⟩,⟨⟨Z184,Z1428,Z2806,(R Z4110 u36 36)⟩,⟨Z538,Z1606,(R (R (R Z3232 u59 59) u61 61) u64 64),Z538⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),Z3902,Z859⟩,⟨(R u71 Z1165 71),(R u48 (R u44 Z2442 44) 48),(R Z4008 u42 42),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1500,Z2888,(R (R Z4138 u42 42) u62 62)⟩,⟨Z602,Z1657,(R (R Z3315 u112 112) u124 124),Z602⟩,⟨Z909,(R u121 Z2096 121),(R Z3939 u12 12),Z909⟩,⟨Z1217,(R Z2593 u122 122),(R Z4030 u26 26),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1317,Z2679,Z4060⟩,⟨(R u65 Z424 65),Z1550,(R u121 Z3038 121),(R u65 Z424 65)⟩,⟨(R u71 Z739 71),Z1799,Z3589,(R u71 Z739 71)⟩,⟨Z970,(R u101 Z2304 101),Z3964,Z970⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1384,Z2781,(R Z4086 u42 42)⟩,⟨Z486,Z1588,Z3193,Z486⟩,⟨Z796,(R u101 Z1898 101),Z3829,Z796⟩,⟨Z1067,Z2375,(R Z3991 u43 43),Z1067⟩⟩,⟨⟨Z188,Z1437,Z2833,(R Z4115 u42 42)⟩,⟨Z574,(R (R Z1631 u28 28) u64 64),Z3247,Z574⟩,⟨Z892,(R u101 (R u71 Z1997 71) 101),Z3908,Z892⟩,⟨(R u71 Z1172 71),(R u121 Z2523 121),Z4016,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1527,Z2909,(R Z4143 u43 43)⟩,⟨Z637,(R u101 (R u65 Z1698 65) 101),Z3339,Z637⟩,⟨Z915,(R u121 Z2109 121),(R Z3943 u12 12),Z915⟩,⟨Z1226,(R (R (R Z2618 u49 49) u52 52) u59 59),Z4037,Z1226⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1328,Z2686,Z4066⟩,⟨Z470,Z1558,(R u121 Z3132 121),Z470⟩,⟨(R u71 Z746 71),Z1845,Z3617,(R u71 Z746 71)⟩,⟨Z1002,(R u101 Z2313 101),(R Z3971 u42 42),Z1002⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1391,Z2790,(R Z4100 u62 62)⟩,⟨(R (R Z515 u12 12) u43 43),Z1592,Z3200,(R (R Z515 u12 12) u43 43)⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),Z3868,(R u65 Z840 65)⟩,⟨Z1076,(R u48 Z2392 48),Z3998,Z1076⟩⟩,⟨⟨Z290,Z1447,Z2843,(R Z4121 u50 50)⟩,⟨Z583,Z1635,Z3259,Z583⟩,⟨Z899,(R u48 Z2031 48),Z3920,Z899⟩,⟨Z1187,Z2577,(R Z4021 u26 26),Z1187⟩⟩,⟨⟨(R u71 Z362 71),Z1533,(R u121 Z2936 121),(R Z4154 u50 50)⟩,⟨(R Z649 u69 69),Z1750,Z3384,(R Z649 u69 69)⟩,⟨Z945,(R (R Z2166 u108 108) u122 122),(R (R Z3948 u12 12) u36 36),Z945⟩,⟨(R u121 Z1265 121),Z2632,(R Z4042 u43 43),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1339 u122 122),(R u101 Z2729 101),(R Z4071 u43 43)⟩,⟨Z478,Z1563,(R u121 Z3142 121),Z478⟩,⟨Z758,(R Z1865 u108 108),Z3645,Z758⟩,⟨Z1019,Z2325,Z3979,Z1019⟩⟩,⟨⟨Z179,Z1422,Z2796,(R (R Z4105 u36 36) u42 42)⟩,⟨Z525,Z1598,(R Z3207 u122 122),Z525⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z3886,(R u65 Z849 65)⟩,⟨Z1127,Z2427,Z4002,Z1127⟩⟩,⟨⟨(R Z298 u69 69),Z1495,Z2859,(R (R Z4132 u42 42) u43 43)⟩,⟨(R Z596 u108 108),Z1646,Z3263,(R Z596 u108 108)⟩,⟨Z905,(R Z2058 u112 112),(R Z3928 u50 50),Z905⟩,⟨Z1199,(R Z2588 u122 122),(R (R Z4025 u26 26) u42 42),Z1199⟩⟩,⟨⟨(R u71 Z368 71),Z1539,(R u121 Z2940 121),(R Z4163 u62 62)⟩,⟨Z694,Z1754,Z3489,Z694⟩,⟨Z952,Z2214,(R (R Z3952 u12 12) u43 43),Z952⟩,⟨(R u121 Z1274 121),Z2642,Z4049,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1282,Z2674,(R Z4056 u42 42)⟩,⟨(R u65 Z418 65),Z1545,(R (R u121 Z2945 121) u122 122),(R u65 Z418 65)⟩,⟨Z704,Z1763,Z3575,Z704⟩,⟨Z964,(R Z2221 u108 108),(R Z3959 u12 12),Z964⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2748,Z4078⟩,⟨Z483,Z1584,Z3186,Z483⟩,⟨Z785,(R Z1870 u108 108),Z3789,Z785⟩,⟨Z1051,Z2372,(R Z3987 u36 36),Z1051⟩⟩,⟨⟨Z185,Z1431,Z2807,(R (R Z4112 u36 36) u62 62)⟩,⟨Z540,(R Z1627 u28 28),(R (R (R Z3233 u59 59) u61 61) u64 64),Z540⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R Z3904 u26 26),Z864⟩,⟨(R u71 Z1167 71),(R (R u48 Z2459 48) u64 64),(R Z4009 u43 43),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1502,Z2889,(R Z4139 u42 42)⟩,⟨Z628,Z1658,(R (R Z3316 u112 112) u124 124),Z628⟩,⟨Z910,(R u121 Z2100 121),(R Z3940 u12 12),Z910⟩,⟨Z1220,Z2594,(R (R Z4032 u26 26) u62 62),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1319,Z2680,Z4061⟩,⟨Z436,Z1553,(R u121 Z3039 121),Z436⟩,⟨(R u71 Z740 71),Z1813,Z3613,(R u71 Z740 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z2307 101),Z3967,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1388,Z2784,(R Z4088 u43 43)⟩,⟨Z487,Z1589,Z3194,Z487⟩,⟨Z801,(R u101 Z1899 101),Z3830,Z801⟩,⟨(R Z1070 u69 69),(R Z2377 u112 112),(R Z3993 u50 50),(R Z1070 u69 69)⟩⟩,⟨⟨Z190,(R Z1442 u124 124),Z2837,(R Z4116 u43 43)⟩,⟨Z575,(R (R Z1632 u28 28) u64 64),Z3251,Z575⟩,⟨Z894,(R u101 (R u71 Z1999 71) 101),Z3910,Z894⟩,⟨(R u71 Z1174 71),(R u121 Z2525 121),(R Z4017 u26 26),(R u71 Z1174 71)⟩⟩,⟨⟨Z334,Z1530,Z2910,(R (R Z4145 u43 43) u62 62)⟩,⟨Z644,(R u101 (R u65 Z1703 65) 101),Z3341,Z644⟩,⟨Z917,Z2148,(R Z3944 u12 12),Z917⟩,⟨Z1227,(R (R Z2619 u52 52) u59 59),(R Z4038 u36 36),Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1336 u122 122),Z2689,(R Z4067 u36 36)⟩,⟨Z472,Z1559,(R u121 Z3136 121),Z472⟩,⟨(R u71 Z748 71),Z1847,Z3619,(R u71 Z748 71)⟩,⟨Z1012,(R u101 Z2316 101),(R Z3974 u50 50),Z1012⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1392,Z2791,Z4102⟩,⟨Z520,Z1594,Z3204,Z520⟩,⟨(R u65 Z843 65),(R u101 Z1933 101),Z3880,(R u65 Z843 65)⟩,⟨Z1121,Z2420,(R Z3999 u26 26),Z1121⟩⟩,⟨⟨Z293,(R (R Z1469 u25 25) u61 61),Z2847,Z4125⟩,⟨Z593,Z1636,Z3260,Z593⟩,⟨Z901,Z2049,(R Z3921 u42 42),Z901⟩,⟨Z1193,Z2579,(R (R Z4022 u26 26) u36 36),Z1193⟩⟩,⟨⟨(R u71 Z363 71),Z1534,(R u121 Z2937 121),(R (R Z4156 u50 50) u62 62)⟩,⟨(R Z651 u69 69),Z1751,Z3385,(R Z651 u69 69)⟩,⟨Z947,(R (R Z2167 u108 108) u122 122),(R Z3949 u12 12),Z947⟩,⟨(R u121 Z1268 121),Z2637,(R Z4044 u50 50),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1340 u122 122),(R u101 Z2732 101),(R Z4073 u50 50)⟩,⟨Z479,Z1566,(R u121 Z3143 121),Z479⟩,⟨(R u48 Z768 48),(R Z1866 u108 108),Z3651,(R u48 Z768 48)⟩,⟨Z1020,Z2329,Z3980,Z1020⟩⟩,⟨⟨Z181,Z1423,Z2797,(R (R Z4106 u36 36) u43 43)⟩,⟨Z526,Z1600,(R Z3209 u122 122),Z526⟩,⟨(R u65 Z851 65),(R u101 Z1939 101),(R Z3896 u12 12),(R u65 Z851 65)⟩,⟨(R u71 Z1158 71),(R Z2430 u112 112),Z4004,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1496,(R (R Z2881 u52 52) u64 64),(R (R Z4134 u42 42) u50 50)⟩,⟨(R Z597 u108 108),Z1654,Z3292,(R Z597 u108 108)⟩,⟨Z906,(R Z2059 u112 112),Z3932,Z906⟩,⟨Z1200,(R Z2589 u122 122),(R (R Z4026 u26 26) u43 43),Z1200⟩⟩,⟨⟨(R u71 Z369 71),Z1541,(R u121 Z2941 121),Z4164⟩,⟨Z699,Z1755,Z3508,Z699⟩,⟨Z954,(R Z2217 u108 108),(R (R Z3954 u12 12) u50 50),Z954⟩,⟨(R u121 Z1276 121),Z2643,Z4050,(R u121 Z1276 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
