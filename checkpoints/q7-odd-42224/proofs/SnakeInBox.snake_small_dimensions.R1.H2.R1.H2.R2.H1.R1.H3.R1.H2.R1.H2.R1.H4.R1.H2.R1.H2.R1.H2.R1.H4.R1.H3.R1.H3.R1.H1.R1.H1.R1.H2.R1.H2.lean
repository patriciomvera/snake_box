import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2197786 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 106115557073053) (lf 141304358887615) (lf 139653412798566)) (node (lf 963870386419859607) (lf 8560262142083443753096) (lf 3195211) (lf 963870386419859607)) (node (lf 8264866511433774596240) (lf 68725987057749) (lf 117657945423896) (lf 8264866511433774596240)) (node (lf 12953460911) (lf 68726792478821) (lf 126456722931776) (lf 12953460911))) (node (node (lf 9887797112474236461060) (lf 140200686117039) (lf 3227907) (lf 9887797112474236461060)) (node (lf 10671595675) (lf 14027432077) (lf 3391845) (lf 10671595675)) (node (lf 15637733541) (lf 140202833862815) (lf 123155772080156) (lf 15637733541)) (node (lf 1499191) (lf 131957301805228) (lf 13422592072) (lf 1499191))) (node (node (lf 9731940489) (lf 11806208974138999439392) (lf 3244303) (lf 9731940489)) (node (lf 8117414157133615890572) (lf 132506252353741) (lf 3449251) (lf 8117414157133615890572)) (node (lf 26941055131661) (lf 1603340847951945796) (lf 11543707692) (lf 26941055131661)) (node (lf 12953526455) (lf 13577312605488510795824) (lf 1015887) (lf 12953526455))) (node (node (lf 10537345173) (lf 55530236715013) (lf 3408183) (lf 10537345173)) (node (lf 53330676293657) (lf 118761685827734) (lf 12214255623) (lf 53330676293657)) (node (lf 11745452199) (lf 66528037642341) (lf 139650191573046) (lf 11745452199)) (node (lf 35738222026781) (lf 991287) (lf 14362312790) (lf 35738222026781)))) (node (node (node (lf 4630814725) (lf 35738356244535) (lf 140754603065534) (lf 1015928)) (node (lf 10330428896601853558792) (lf 12175328519692063703106) (lf 3178833) (lf 10330428896601853558792)) (node (lf 1351717) (lf 68725718556749) (lf 131951596797976) (lf 1351717)) (node (lf 11879686289) (lf 62129722662957) (lf 14362001475) (lf 11879686289))) (node (node (lf 647185) (lf 140200551866527) (lf 3350935) (lf 647185)) (node (lf 120409073885339) (lf 647239) (lf 3228009) (lf 120409073885339)) (node (lf 1044931881714614408) (lf 9371954918371161129118) (lf 10469965852) (lf 1044931881714614408)) (node (lf 104465954168998) (lf 140203907735787) (lf 13422788680) (lf 104465954168998))) (node (node (lf 14026940553) (lf 141300197744801) (lf 3424537) (lf 14026940553)) (node (lf 10805829783) (lf 8265082710607389065360) (lf 3187075) (lf 10805829783)) (node (lf 90673421238059478307651596) (lf 130857454854342) (lf 105565330604086) (lf 90673421238059478307651596)) (node (lf 12953526425) (lf 132507192107217) (lf 15033172052) (lf 12953526425))) (node (node (lf 1237015) (lf 127008023060679) (lf 3277119) (lf 1237015)) (node (lf 106113677910169) (lf 119311441666201) (lf 15435874311) (lf 106113677910169)) (node (lf 16040452263) (lf 13282160193960349040712) (lf 123157785346106) (lf 16040452263)) (node (lf 68723570860061) (lf 843863) (lf 131956428636256) (lf 68723570860061)))) (node (node (node (lf 581639) (lf 96114251522628260181950494) (lf 141304358904033) (lf 581639)) (node (lf 6789122479188201341064) (lf 128657491869900) (lf 3473749) (lf 6789122479188201341064)) (node (lf 1368103) (lf 123160135155916) (lf 100066027552796) (lf 1368103)) (node (lf 132503030833297) (lf 68726792429613) (lf 16107044931) (lf 132503030833297))) (node (node (lf 1302673) (lf 9371806279240076607646) (lf 3178761) (lf 1302673)) (node (lf 85837127663781805736280084) (lf 1695943) (lf 3285391) (lf 85837127663781805736280084)) (node (lf 32438747504683) (lf 1585320401457250336) (lf 102266124582956) (lf 32438747504683)) (node (lf 1515577) (lf 140203773485287) (lf 14362001487) (lf 1515577))) (node (node (lf 1237141) (lf 9445602264933595480224) (lf 3490077) (lf 1237141)) (node (lf 14966841503) (lf 186922681532436) (lf 3416479) (lf 14966841503)) (node (lf 6936768500368374268044) (lf 1071984270166769830) (lf 12214501430) (lf 6936768500368374268044)) (node (lf 1414163272302936090) (lf 9445818464107210014896) (lf 983124) (lf 1414163272302936090))) (node (node (lf 14429659287) (lf 1646665) (lf 3440961) (lf 14429659287)) (node (lf 123705863938201) (lf 6376087579) (lf 85772107743256) (lf 123705863938201)) (node (lf 62126769446959) (lf 16175145161) (lf 139650460008506) (lf 62126769446959)) (node (lf 68723570745373) (lf 206716307046456) (lf 15435874404) (lf 68723570745373)))) (node (node (node (lf 13490069641) (lf 140200686117051) (lf 141304291786976) (lf 13490069641)) (node (lf 7969822190145161560200) (lf 5167947789) (lf 3318163) (lf 7969822190145161560200)) (node (lf 15503646887) (lf 53332690001951) (lf 109961632350236) (lf 15503646887)) (node (lf 132504104607889) (lf 132507057627309) (lf 13422420040) (lf 132504104607889))) (node (node (lf 1187857) (lf 11806208975238779568176) (lf 3195149) (lf 1187857)) (node (lf 6936696433977169445004) (lf 53331750395977) (lf 3506545) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 9445746397716005191840) (lf 11543412780) (lf 129205167038635)) (node (lf 66524816023577) (lf 62129722695729) (lf 15436734566) (lf 66524816023577))) (node (node (lf 1220629) (lf 581699) (lf 3309861) (lf 1220629)) (node (lf 35736342732825) (lf 119311441649815) (lf 3539325) (lf 35736342732825)) (node (lf 4228259887) (lf 66527500755045) (lf 126456051843126) (lf 4228259887)) (node (lf 103366643761306) (lf 9445818463007429755056) (lf 14362116182) (lf 103366643761306))) (node (node (lf 12282224791) (lf 12101532530700077023300) (lf 3342663) (lf 12282224791)) (node (lf 106113677861009) (lf 122060556427418) (lf 105563317338136) (lf 106113677861009)) (node (lf 11216124826914795126800) (lf 16040943787) (lf 12885590080) (lf 11216124826914795126800)) (node (lf 12685107357) (lf 1711436585126035516) (lf 17046683748) (lf 12685107357))))) (node (node (node (node (lf 1409359877) (lf 12684992669) (lf 141304358756543) (lf 16107110512)) (node (lf 1253401) (lf 647245) (lf 3244363) (lf 1253401)) (node (lf 8265006124671624773776) (lf 53332555767837) (lf 123155503644696) (lf 8265006124671624773776)) (node (lf 16174686383) (lf 59930565189677) (lf 131954281152576) (lf 16174686383))) (node (node (lf 95118293082253) (lf 140200686117023) (lf 3252619) (lf 95118293082253)) (node (lf 102815008792731) (lf 15906611405) (lf 3424613) (lf 102815008792731)) (node (lf 12416508041) (lf 140202699612375) (lf 10469802012) (lf 12416508041)) (node (lf 11437260579666835849238) (lf 1957999) (lf 126457259802696) (lf 11437260579666835849238))) (node (node (lf 10805715085) (lf 106115691389105) (lf 3260687) (lf 10805715085)) (node (lf 4228112411) (lf 132506252353737) (lf 3473785) (lf 4228112411)) (node (lf 59926672416805) (lf 1603340847951945764) (lf 11543740460) (lf 59926672416805)) (node (lf 12416639129) (lf 13577312604388730732592) (lf 1695868) (lf 12416639129))) (node (node (lf 1253525) (lf 55531042086981) (lf 3359035) (lf 1253525)) (node (lf 53330676293649) (lf 122060220711062) (lf 14362001415) (lf 53330676293649)) (node (lf 12819226795) (lf 62129454227529) (lf 105565599039546) (lf 12819226795)) (node (lf 68723839311931) (lf 1040487) (lf 139652339056726) (lf 68723839311931)))) (node (node (node (lf 73735) (lf 35738356244511) (lf 140754602934462) (lf 17046683768)) (node (lf 10330428900450345598984) (lf 1794253) (lf 3342673) (lf 10330428900450345598984)) (node (lf 55528357404707) (lf 68725718556701) (lf 10201530392) (lf 55528357404707)) (node (lf 16174686381) (lf 68727060930637) (lf 15033172035) (lf 16174686381))) (node (node (lf 647199) (lf 140200551833775) (lf 3416479) (lf 647199)) (node (lf 14698373275) (lf 778319) (lf 3359083) (lf 14698373275)) (node (lf 1044936280432230536) (lf 1843297) (lf 10469998620) (lf 1044936280432230536)) (node (lf 104465954168982) (lf 140203907735783) (lf 139651399532616) (lf 104465954168982))) (node (node (lf 11879587985) (lf 7121298999747529801888) (lf 3490073) (lf 11879587985)) (node (lf 12819112095) (lf 51132995510293) (lf 3219847) (lf 12819112095)) (node (lf 90673421238057828838834188) (lf 130857454854310) (lf 109963377180726) (lf 90673421238057828838834188)) (node (lf 1531963) (lf 132507192107185) (lf 819284) (lf 1531963))) (node (node (lf 30238650343447) (lf 117661570236615) (lf 3326271) (lf 30238650343447)) (node (lf 123705863954585) (lf 123709622395033) (lf 983047) (lf 123705863954585)) (node (lf 16040583343) (lf 132506789404873) (lf 126456320278586) (lf 16040583343)) (node (lf 35738221912093) (lf 843831) (lf 15033368672) (lf 35738221912093)))) (node (node (node (lf 40133852274697) (lf 106115691405495) (lf 141304358904001) (lf 40133852274697)) (node (lf 7969822190145161576596) (lf 5436448837) (lf 3539285) (lf 7969822190145161576596)) (node (lf 10847144912193109417990) (lf 121510666272924) (lf 102265050841116) (lf 10847144912193109417990)) (node (lf 12953460881) (lf 59930162339885) (lf 983107) (lf 12953460881))) (node (node (lf 1433745) (lf 1581121) (lf 3211529) (lf 1433745)) (node (lf 85837127663781805736280076) (lf 1827023) (lf 3408241) (lf 85837127663781805736280076)) (node (lf 32438613270563) (lf 1585320401323032608) (lf 105564659515436) (lf 32438613270563)) (node (lf 35737953558553) (lf 140203773452463) (lf 15033172047) (lf 35737953558553))) (node (node (lf 1269909) (lf 9445602264933327044768) (lf 3522845) (lf 1269909)) (node (lf 1318945) (lf 1531274456545656852) (lf 3441021) (lf 1318945)) (node (lf 8707709976289488486564) (lf 130857387475110) (lf 117659958689846) (lf 8707709976289488486564)) (node (lf 105015911211163) (lf 8892402629997261095088) (lf 1015892) (lf 105015911211163))) (node (node (lf 100615985504407) (lf 44535120437257) (lf 3522881) (lf 100615985504407)) (node (lf 106113677893777) (lf 1558297154291458074) (lf 94568200896536) (lf 106113677893777)) (node (lf 35737416605713) (lf 1630363545496281130) (lf 109964048269376) (lf 35737416605713)) (node (lf 12953559227) (lf 208915598770268) (lf 16107044964) (lf 12953559227)))) (node (node (node (lf 13490135177) (lf 106115691372719) (lf 141303352131776) (lf 13490135177)) (node (lf 1269787) (lf 100344827939109294114897932) (lf 3408225) (lf 1269787)) (node (lf 127005875364007) (lf 105785658223678075989245982) (lf 10469629980) (lf 127005875364007)) (node (lf 12684927125) (lf 131957302051020) (lf 13422461000) (lf 12684927125))) (node (node (lf 3288473609) (lf 11806208975238779568160) (lf 3326221) (lf 3288473609)) (node (lf 8117414157133615939732) (lf 62128917192777) (lf 3252619) (lf 8117414157133615939732)) (node (lf 128654538801323) (lf 9445746397716005126304) (lf 117659287601196) (lf 128654538801323)) (node (lf 12953526455) (lf 62129454063665) (lf 16107044943) (lf 12953526455))) (node (node (lf 46731190542357) (lf 1613893) (lf 3326247) (lf 46731190542357)) (node (lf 53328528777241) (lf 122060287959238) (lf 3383707) (lf 53328528777241)) (node (lf 4228243499) (lf 57731273498697) (lf 131953610063926) (lf 4228243499)) (node (lf 104466155389082) (lf 1040505) (lf 126458199326806) (lf 104466155389082))) (node (node (lf 14429708439) (lf 12101532526851584983048) (lf 3408201) (lf 14429708439)) (node (lf 123705863905425) (lf 1810525) (lf 109961363914776) (lf 123705863905425)) (node (lf 11879702701) (lf 130857723322538) (lf 117660629778496) (lf 11879702701)) (node (lf 103916399599773) (lf 1711436585126035516) (lf 131956831289446) (lf 103916399599773))))) (node (node (node (node (lf 4630585349) (lf 864795044787617948) (lf 140203773386943) (lf 16107143280)) (node (lf 18143619751945) (lf 745551) (lf 3342667) (lf 18143619751945)) (node (lf 2885984291) (lf 53332555702301) (lf 10201366552) (lf 2885984291)) (node (lf 132504104607919) (lf 68726792478765) (lf 12885884992) (lf 132504104607919))) (node (node (lf 112711552966797) (lf 140200551866551) (lf 3293443) (lf 112711552966797)) (node (lf 12550643867) (lf 15906480269) (lf 3457381) (lf 12550643867)) (node (lf 828759099600830600) (lf 140202699579551) (lf 126454307012636) (lf 828759099600830600)) (node (lf 105015777091735) (lf 69826572574823) (lf 131954818023496) (lf 105015777091735))) (node (node (lf 14026940557) (lf 106115691389089) (lf 3326223) (lf 14026940557)) (node (lf 4228112407) (lf 132505178546321) (lf 3506553) (lf 4228112407)) (node (lf 59926672416781) (lf 13134568226422339960868) (lf 139649520484396) (lf 59926672416781)) (node (lf 1581241) (lf 132507192107241) (lf 17046683727) (lf 1581241))) (node (node (lf 1286293) (lf 55531042021381) (lf 3440955) (lf 1286293)) (node (lf 106113677910173) (lf 123709622509769) (lf 15033171975) (lf 106113677910173)) (node (lf 16040452267) (lf 66527500738633) (lf 12482936890) (lf 16040452267)) (node (lf 33539064438813) (lf 1040471) (lf 15033204832) (lf 33539064438813)))) (node (node (node (lf 188423) (lf 35738356211759) (lf 1153061708313116862) (lf 17046683772)) (node (lf 10330428900450345582600) (lf 1925325) (lf 3391829) (lf 10330428900450345582600)) (node (lf 1315075282931302404) (lf 123709890977949) (lf 10201563160) (lf 1315075282931302404)) (node (lf 106114751766673) (lf 68727060930605) (lf 819267) (lf 106114751766673))) (node (node (lf 647215) (lf 140200551833759) (lf 3514795) (lf 647215)) (node (lf 981886983952629915) (lf 909391) (lf 3211631) (lf 981886983952629915)) (node (lf 1044936280432214152) (lf 1585320401457348688) (lf 139648446742556) (lf 1044936280432214152)) (node (lf 101167352037526) (lf 132507192058031) (lf 688207) (lf 101167352037526))) (node (node (lf 14027071633) (lf 9445602264933595545776) (lf 3522841) (lf 14027071633)) (node (lf 12819095707) (lf 186923151433796) (lf 3375485) (lf 12819095707)) (node (lf 95119232770189) (lf 1071984270166769830) (lf 12214460470) (lf 95119232770189)) (node (lf 1414164371881812010) (lf 141303419117745) (lf 15435874388) (lf 1414164371881812010))) (node (node (lf 10671562903) (lf 126457663258823) (lf 3350935) (lf 10671562903)) (node (lf 123708011454623) (lf 123159866572952) (lf 1015815) (lf 123708011454623)) (node (lf 1450033) (lf 16175145191) (lf 12483231802) (lf 1450033)) (node (lf 68723839311917) (lf 712759) (lf 15033401440) (lf 68723839311917)))) (node (node (node (lf 9740205138888510980100) (lf 106115691405487) (lf 141304358772929) (lf 9740205138888510980100)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 3490139) (lf 7969822186296669536392)) (node (lf 12282355879) (lf 1826911) (lf 105563585773596) (lf 12282355879)) (node (lf 16174817457) (lf 68726792233005) (lf 1015875) (lf 16174817457))) (node (node (lf 1433759) (lf 35738356228129) (lf 3326217) (lf 1433759)) (node (lf 85837127663781805736230924) (lf 1958095) (lf 3457393) (lf 85837127663781805736230924)) (node (lf 58827831877675) (lf 123710025212113) (lf 11543273516) (lf 58827831877675)) (node (lf 66524816023607) (lf 8855513644349823500462) (lf 819279) (lf 66524816023607))) (node (node (lf 1269911) (lf 9445602263833815416992) (lf 3359011) (lf 1269911)) (node (lf 35736342749209) (lf 1761367) (lf 3473789) (lf 35736342749209)) (node (lf 8707709976289488486540) (lf 1908841) (lf 123157516910646) (lf 8707709976289488486540)) (node (lf 104466222637226) (lf 9445818464107209818288) (lf 17046683732) (lf 104466222637226))) (node (node (lf 118208171548823) (lf 57729259970569) (lf 3547567) (lf 118208171548823)) (node (lf 123705863938193) (lf 14967087323) (lf 100065759117336) (lf 123705863938193)) (node (lf 62126769446957) (lf 16040960235) (lf 12885549120) (lf 62126769446957)) (node (lf 106115557187741) (lf 208915598770236) (lf 983140) (lf 106115557187741)))) (node (node (node (lf 24740957888517) (lf 106115691372703) (lf 3187075) (lf 24740957888517)) (node (lf 32437673631771) (lf 14832771277) (lf 3490145) (lf 32437673631771)) (node (lf 126456052433063) (lf 140202833862875) (lf 10469670940) (lf 126456052433063)) (node (lf 1548453) (lf 131957302050988) (lf 117661166649416) (lf 1548453))) (node (node (lf 5435957257) (lf 11806208975238779502624) (lf 3162383) (lf 5435957257)) (node (lf 8117414157133615939724) (lf 101553901283135817486237712) (lf 3408249) (lf 8117414157133615939724)) (node (lf 128655344124075) (lf 9445746397715736690848) (lf 123156845821996) (lf 128655344124075)) (node (lf 1515703) (lf 13577312605488510992464) (lf 983119) (lf 1515703))) (node (node (lf 46730922074117) (lf 55530505183301) (lf 3522861) (lf 46730922074117)) (node (lf 53330676293661) (lf 999917878962077846) (lf 10469212167) (lf 53330676293661)) (node (lf 12819243183) (lf 66528037642343) (lf 12214796342) (lf 12819243183)) (node (lf 1548349) (lf 991335) (lf 131955757547606) (lf 1548349))) (node (node (lf 14429905047) (lf 8560226109437932765320) (lf 3490121) (lf 14429905047)) (node (lf 123708011454617) (lf 53332555816989) (lf 10201194520) (lf 123708011454617)) (node (lf 106114751783085) (lf 1941613) (lf 123158187999296) (lf 106114751783085)) (node (lf 12953559213) (lf 2089087) (lf 15436021862) (lf 12953559213))))) (node (node (node (node (lf 2483134469) (lf 1564735) (lf 140754603065566) (lf 139654083887216)) (node (lf 10330428900450345598996) (lf 876623) (lf 3457357) (lf 10330428900450345598996)) (node (lf 1306066984232058915) (lf 68725987057693) (lf 126454038577176) (lf 1306066984232058915)) (node (lf 12953460909) (lf 68727060930661) (lf 12885917760) (lf 12953460909))) (node (node (lf 112161729937549) (lf 140200551866543) (lf 3326211) (lf 112161729937549)) (node (lf 14698127515) (lf 663631) (lf 3539301) (lf 14698127515)) (node (lf 1044936280432230564) (lf 8265145767599913156766) (lf 131951865233436) (lf 1044936280432230564)) (node (lf 105015642742935) (lf 110621361578709332299202606) (lf 13422755912) (lf 105015642742935))) (node (node (lf 10805715081) (lf 141300197744825) (lf 3408153) (lf 10805715081)) (node (lf 6375858207) (lf 132506252353681) (lf 3539321) (lf 6375858207)) (node (lf 90673421238059478307651620) (lf 1892455) (lf 102266795671606) (lf 90673421238059478307651620)) (node (lf 1515673) (lf 141303419363565) (lf 14362001492) (lf 1515673))) (node (node (lf 10537345173) (lf 98531217821735768159698950) (lf 3244351) (lf 10537345173)) (node (lf 123705863954589) (lf 123709622509721) (lf 819207) (lf 123705863954589)) (node (lf 12819226791) (lf 66528037642313) (lf 117660227125306) (lf 12819226791)) (node (lf 68723570860077) (lf 1040439) (lf 126458870415456) (lf 68723570860077)))) (node (node (node (lf 319495) (lf 35738356211743) (lf 140203706269886) (lf 319495)) (node (lf 119307280490633) (lf 1925339) (lf 3424597) (lf 119307280490633)) (node (lf 1417381) (lf 123709890863261) (lf 94568469331996) (lf 1417381)) (node (lf 132504104607917) (lf 68726792429645) (lf 15435874371) (lf 132504104607917))) (node (node (lf 9961593105864873607174) (lf 7084410014100092207262) (lf 3547567) (lf 9961593105864873607174)) (node (lf 1286173) (lf 1712335) (lf 3244399) (lf 1286173)) (node (lf 1400875) (lf 1585320401457348640) (lf 100067101294636) (lf 1400875)) (node (lf 104465886920854) (lf 140203907735727) (lf 1695828) (lf 104465886920854))) (node (node (lf 14027202705) (lf 9445602264933595545760) (lf 3391773) (lf 14027202705)) (node (lf 12819095703) (lf 186923151433748) (lf 3391869) (lf 12819095703)) (node (lf 130303739076749) (lf 127558852591782) (lf 13893025846) (lf 130303739076749)) (node (lf 1414164371881811994) (lf 9445818464107210014928) (lf 16107044948) (lf 1414164371881811994))) (node (node (lf 12282175639) (lf 126458200178887) (lf 3408193) (lf 12282175639)) (node (lf 88521223381137) (lf 6376104027) (lf 17046683655) (lf 88521223381137)) (node (lf 35737416622125) (lf 15638257865) (lf 12483264570) (lf 35737416622125)) (node (lf 68723839311901) (lf 8121032761) (lf 139653010145376) (lf 68723839311901)))) (node (node (node (lf 10268844169) (lf 106115691405471) (lf 141303419248833) (lf 10268844169)) (node (lf 7969822190145161576584) (lf 6241755205) (lf 3277151) (lf 7969822190145161576584)) (node (lf 15503581351) (lf 53332690034775) (lf 10469531676) (lf 15503581351)) (node (lf 16174686353) (lf 132507057873069) (lf 17046683715) (lf 16174686353))) (node (node (lf 113261375897744) (lf 35738356162593) (lf 3178765) (lf 113261375897744)) (node (lf 88521223348365) (lf 1712209) (lf 3482023) (lf 88521223348365)) (node (lf 102816082665643) (lf 9445746397716005191888) (lf 11543371820) (lf 102816082665643)) (node (lf 66524279136281) (lf 1974385) (lf 15435874383) (lf 66524279136281))) (node (node (lf 10335994004) (lf 565315) (lf 3424547) (lf 10335994004)) (node (lf 53330676293663) (lf 122610110881943) (lf 3506557) (lf 53330676293663)) (node (lf 8707709976289488437388) (lf 62129454243941) (lf 12214632502) (lf 8707709976289488437388)) (node (lf 104466222637210) (lf 9445818464106941382832) (lf 123159664394326) (lf 104466222637210))) (node (node (lf 118209782161559) (lf 57729796874249) (lf 3227975) (lf 118209782161559)) (node (lf 123708011454621) (lf 14967070875) (lf 102264782405656) (lf 123708011454621)) (node (lf 62126769446929) (lf 15906726059) (lf 13893107776) (lf 62126769446929)) (node (lf 12685107373) (lf 208915598639164) (lf 1015908) (lf 12685107373)))) (node (node (node (lf 42334217805837) (lf 140200686117047) (lf 3195139) (lf 42334217805837)) (node (lf 50031738724379) (lf 15906513101) (lf 3514795) (lf 50031738724379)) (node (lf 11879637157) (lf 140202833862871) (lf 117658213859356) (lf 11879637157)) (node (lf 103366442385556) (lf 130307833036972) (lf 123158724870216) (lf 103366442385556))) (node (node (lf 5436219409) (lf 11806208975238511067168) (lf 3211535) (lf 5436219409)) (node (lf 8117414155484147122316) (lf 101553901350691461298487312) (lf 3424633) (lf 8117414155484147122316)) (node (lf 1417261) (lf 59930430971973) (lf 126455380754476) (lf 1417261)) (node (lf 12416639129) (lf 13577312605488510992432) (lf 1695864) (lf 12416639129))) (node (node (lf 46731190509573) (lf 55531042054213) (lf 3178801) (lf 46731190509573)) (node (lf 35736342700049) (lf 122060287959190) (lf 11543085063) (lf 35736342700049)) (node (lf 16040468655) (lf 66527500755017) (lf 12214829110) (lf 16040468655)) (node (lf 35738222026797) (lf 991319) (lf 14362280022) (lf 35738222026797))) (node (node (lf 118209782210711) (lf 8560262138234951729288) (lf 3162443) (lf 118209782210711)) (node (lf 123708011454609) (lf 68725718605909) (lf 10201235480) (lf 123708011454609)) (node (lf 132503030849709) (lf 68727060930667) (lf 12885721152) (lf 132503030849709)) (node (lf 12953559197) (lf 141304358887647) (lf 15436054630) (lf 12953559197))))))
set_option maxRecDepth 524288 in
private def p2197786 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeac1a946e382fa0932370c1190359193632682cc8cbb19741a046df81e61b760c9825489230d0424882cc893f0364167848d010d0f0e18182bb01ba0ccc24f83c281af083c06b823a8d37016c185869b0d911b6e0ba838d047a18bc1fa46d9814a075a0c1c19703051b5e0df81ac8c9707fc28943bf87ea192c1df461f8c3e13541fa46d5831e07f412a46d385fe1b441fb418d83fa063231ac3010c691b4626986cf891e0b32366c59f04d2175a365c2690cc106361278255031a19ca364c1e90c711b1e1d484068d4f17cc2f284110bf114de03285208a6b0a9c155832c89bf14dc26f85350ca11a062da858d09ce194233fc21f0376093a2e1c1bb043e06a22d7c5c3052115de070823a89b716bc148429585820cea006c0e10c41002e006800b01150a4e14a829305a5132e15382ab06610a5e167829705a1130606a820b047512ee032852a87cb0f942ef44b7840e0e8c2044427884e122a25ac4a108f512ae07080d90a4112a62a78290893f127425c449980b60c0c16741078266041a24ac57705211116154844504b1121e0fd802302a112060b8837f0ca111e60fd847888fb08940ed446d8156075a137c2b10d0109b6158826e84d70ac41354267856209b212cc2a904b2099a235c46d08d5116e236845a887711b421d443588da10d2000c499000111de25d84a888eb12ec23b445d8996120220fc4cb083d10e6265843888af11d422e442589821092179c49f05e5115624f847c853712dc14d4441896e12d21b9c4db06e5041e26d810686e712ac1b942f3892a0bca14dc4870535041e22a8106884b115c083402f888200ba000c425000100760f2801c8ce3070c338406b801a01aa264c1e30cfd10c60f584c8876b002c21843ad86e21a9a1d3c3590685044e15683a6801f003c08942bd854e0af218dc2ab06350056005801484cf004413342bf854e0afa164c36d0759057e15a815e855f0abc164416182c20472194c2b507690ace1598328864f0acc19346a982ca1aa21a4c269069109fe134827e8887110c017441f883e0002231c4db08c50576025815c832301f40d5417f832205fc01b46c580fe06aa361c69b07ed0b7603b82dc8d83006c04c46178c2e0fca14ec29d05460f52258c41307560f42118c033006208c2221c4b108851afe1ed86908d7b0a8c18846bb87be0f842a946b986d60eac1eb4313815e0c4a35bc1c904a91ad613482da8ce306ac0d480730ce11ace03780908d6304540d4468f87b61a3a10dc21d043600da357c3210819197e0c9865e8d5b08ac116803687df0fbc1a144bf897e130426983f68d570e441c685f28d530de409d43ad822e0eb41a546a7832e1a9600c812a8cc30eac1a44485860e0fda144c1c5033d06be2428288824706ac09181ae82cf06b40d581670cc118ee1b083870c760fc2351c4230cfa0fda350c1ff033d09fe00d827e88470c04167406b80d6108a34fc25f06811a761fc869b8cfa0b3a0bec18d02fa00da333c341094b199c252444d870e0fd2224c4c1089110be217844c8d3305d40dc8620887f10fc01744c9837205d434a443d857a00bc24484c908791a5e08c81a88d2b0374310c62107e11a4e03e81ac8d230f842b0448389060a2231ec0d90475123631e848c8d1f0f74300468d80ee070c0d5468b82c204f2344c3f1010e1314225c49f089518de07586368d0f01dc0d64685805e084422184b108d118ee30b83f48a3318ec2314183830600da1a8c51906a2149a28cc3f106c2148a1a8c3f10d0a14641aa83db07ba0f7c1f0852d0a4a147c28883ab04d204641a8468587e20d9429141858332061401b4683858a00da23fc07105bd057e025815f006d107620e847f05111a06137836f04d519fe10483f70c5e08f233ec4d3091f1304247467b82ce04aa240c481051111460fb81d6885b10b4228467983be15ba215c24108de10ac24682d08cef089c1148036842f0c7c2054215842a085a268c1d703b2032c2684675844a06aa339c221044600da338c115006d19be0c1812a89a3058c01b444f89a2113a336c10f031604b2335c22d0355188631082408cd30e441fa4667896e1352332c1c9021e07f432c4663843e102210bc217006d124625284b7092105760ae8661819600da229c42f08a5197e0c080368cbb12cc250c4d10941196e10c81d68cb3018c0cf465784d20d3a326c64d091904960c3810f038a0492251c4c10945195617485de8ca706541eb4651805e0a2421f84cb0901127624f849c8c9f0cbc267c4cf0c9b134424d464b8c5a12ca324c05303ad191e03781aa8c8b0c0c06e832e8c87026c0e74641898212fa31fc119069d18f626884468c77136c266463986160fda31bc0fb006d10c60178015087a132421844798046055a222c479085300bc21484448c6b0384319c23b0c630fdc317c46f0c5b1344267462b858e0cea314c1c50499189e02881ac8c4b01bc0d646238476188625f84c108e1007605a80b1003a0274211c001005e107c265843e8843000421184208c3f12dc2524473885e11ca30ec4d10919186e163819707ad18661448485084f000421484268c2f133c26884bc88bf062c1e84179805e05e421e84c908bd18560fd81d302a903d607a80e7006d184e1b681190255184612f82cc86bb18442f8835d0be518461b083590bf5183e2ab83610ab5) (ReplayFast.packedGroup 6 0xd242d442a584ae0d020fdc065014a11b40fd80bb00460a92236c30d061e11b2397c62f0c7102861b881830e0e0454093407980f2028402b470786e2060c38380368e5b14a4393c1f90db102de1b180b68e33123c16847178a9606d42d3470b89ea06d4285461f802e026205bc25f070e187c05b414f821e053a37fc1ed0e3518e60f786388df70bfc1fb43a5874a1c62371c717033d1b7e06f843e8d7302bc29b46b5837a157a357c50d03721822245c0650a5110d603e82de886706f40c842938dfa14aa01ec25f048500561698333011a00f41498273057a005421a848a83031bcc0c0441f84c60b4a071c41f0866005206bc0d701c5053e033870a81c7053c07146238a5206d431183508d5b043c0cf463381ba07ac11d421581ba0c1c10a45318a86078c298446d814a11b4148421583de18ca04ac1c300c60852049c077012a024c02381668b430d7c2d183650be10d7e1af83590b411a6600b80ef0121193606e81ef0c991a0e30e82cc87cb0f94305466b814600da039c0730cd5117e1b6845e8cfb0c8c203467780e2025203ac093013201d400b80368ce708340b882388ce313d41f685008c27060c309426f876609ba2e1c037068a1b1215ac34505690d4e08c85c284df0d4c137834a8cd31a3c30546638d7e182a32fc65f07ba0f7c2ed465f8bbe18de1f485fc8c2f18542f983650b4918561b383610b41183e172833c87630ec4331408980b202222dfc3ab0df116e617286b48a9f0eac1b583ce89a30dac33044a986d61b2a150c301054111661a2840b08120c94222c3af006d108e13382da82bf057c33143d5840e102a086c55b07d617ea060c10d01810e9e086865e84030434100438b821a1a0a1bdc10d0dfd0636086818c830704340c14291821a0a420bec10d02f9086e086821a82bb04340ae4345821a1ab217cc10d0ced0b260868672856b0434338417f821a05fa0b3c10d02cd061608681848563043431b42a5821a134201bc10d006d03d608680f4854308c4211404f8092013c095429f861a0be214ec0e10d31063e02a81d6829b07040d4410d829a16fa000c00108b204320a6c14d0b7e063c15882b502320d4a128c38b07f5091612f838704870b34118c67d07e507d617d81f4842b01bc04a41f581a60cea0ccc10f0511063e1ee85b8823b0d1c08e418182e619420a7c45d02de05cc21f414d87c2153a060c1f50dbe08540c040bd8bea180c1c38608816f0e1c1a240a98c1617ac2088602814f185c1f840258aa2157435f855d0abe155c012860f0ab60e1c053855501ee153c20a824f088a19ca053c30107e6134c24784a308460d0c02c81090d4100962a780250dfe03cc0548245042a058c2af80a70ab902a60e286d90a8e157c2ae86fd0152043c29740a9821200942a786ff03ce155c39880a8814f00942a786ff01ca06142a380a70a5e079c03286a10212155c1c880a9859219a2053c10f033e02dc0a8402787ae0a7c1e84025804e063c35c8025004e063c121854f042a008c05e861501520e641cb84a8804b009c0c782430a9e07141d3824b046201942a780c101761a8401280cd029a053c01b816b014e0dec25440278a9e009c2b081c5074d009e013824300ca02ec0cc81c507fa092c0528230848f0c04169402780ca153c01383a70e65009e12180c1004e0a8415280bb0142153c0c28037048e09442098732848f091c0b583d4804f090c01380c08487153c0328243082e0c3c07b86e3053a06140c781990e5a157437d83a90d5d1bee1ed8560853b090c07b84170df5090e2a787350ac2104c1d3855d04860a741d583dd0ab10a7614e831105ea101a121c4130a9e061412183dd0d76156419283ab08190e9e20987270e5e03940c242c98592134c2ac84a3074d1cd61fe87338d7e1572398c10f0aae0e44297472f84aa093c0cc86728e5b033401380b88e4b0e4412f87228dd718b41f946e3861a0c3c25442f981520be236dc1c9002e024224fc05b093d0e860f686da873b0e7414683a0890305dc240420184021b8a18bc2ab062d133e0f784ce8d3f08b4375435b86b61a7a222c1c50e49004600884448e2316fc148449f8616127a236c13903b102ae055828f08da1c440ec472b842606a232bc11906de195a0c0c24d049e060437f41fb83f6029405f41ad835a033c0d44729844a1022393c255049a088437f472583fe1b7a391c66707f11c8618682f8899f0c1c06e84ce8e3f18b41fb44cf8666133c1fd447d80aa11f238ec115045606a238dc38d07e91c661ab8387077d1c5e02881aa8d3b016c185869c8e2b019429147138af205d429c470f870e187c387471182c604ea387c3870e1b0d5c1a1470b8406067a384c07903551c1e00c812c8e0b0c041fb470386160b3a326c3070c9d0cb6326832c8e0307940e7438187020fd209ec15702a20e5c09e46ff81e6039401b46fd80ca067a35cc1c504951a0e35c86f70d051bee0e2825482bf087c127824d0dd6057a37cc31f0822101a37bc3ab080e034420446f586e20f5a379c38507e91bc607082408ddf187421146ed81c20c04197405d80ba107a25ac341096a09e2071c2390482035c10680e30ca10c5e18c83170ca11bae06481aa8dc703cc072821b0dc50dfe1bf83f4890312041fa46a386021a8a327c64f07ed1ba603e82e28dcf0fcc267832c8dcb)) (q (ReplayFast.packedGroup 6 0x182211bc3fd05bd08d61f585fc845f1cbc11d42118d8e0a420e5c0030395083620882c3063e183a0e5c4c7097a11cc316818081870c7c14f80c30df1017600184cd09b2134c2318473091e08ec11c84c102de1b7c02e81cc835f03d4315830d035d060611d823901aa056a0b5c217063e101c0b583a9045e03d406681810e4216ba0d9c0030c6906be20383a905220606187829482cb03d4315830d010e030a0adc2510df612020a5c6090dde17aa0a4c35506b20d9423685fe82870de40b283288007000c10381430c120f743a841478c1205161f0855e8287000c2af800307c21822061c3a9052102d62d880c2810f03d4187862a8007000c10383e7010e02d42b882090286158205ac207004202d2089c411081610241908444816b021c1038233022602d40f182090aaa038418083dd0c9e156418a840b081e0eac20d40b5816a021a089c0870d76021c0dc8207042e104405a81e30412156c31d8556816b000c058c3e10a8d021e001856d0412081c2ae802188661d0c32f400783c60fd4269848f09b2115c06f86df087201740a48021000d017609a813300ba095a001c0030b7a000c10380870b660384265849b0c5a1c1424281dd0db2146a043c3e70b8a0f7c2d88287050a0a0c016802b00520ab41538217082216ec04384df0e4e114428d809b01b207bc02d830b016210b426b8638810f07b40ba838d078212cc31683f48007000c0f781dd040e0f9c0438207000607740eb81ef016a004c28880e380aa038a05ac00303de02d4062c3e10a5102d610380030027077436c4003840e0f9c00180d900261d34043820700060364009874d03ae031402a80b501c6144205ac74d0db1004e00983df0169038e0de8674816b004c0018235046e038406f80d501b2072c10383e7018a038c0fc820d0a2e13741a8838d0d0a131c25e815b08ae18b437d86f3016a044a071c00301b2081c1f380e3010d050e3a1868e81c7081c0ea812f0026000c11a823701be036407184ab0a2e147c1a88217098e12f420884570c5a149c37d86f3016a0e34089c1af0876001a071c2070db103161f08012818716242718650816b0c2406140878db214b2010c30905320b32003c149028e001c0104013840e000c06c872c8007081c00181b90e5a004c01dc05b0d45004e1f382070026000c0dc872d0616016c09f8207059e1a74249838d08a602c404d808703b5003e0dc81b30ab9000e00182110006072c1f38159001e0f8424f80c50075003e0098003061602d400780c5093d02d6185805b09b2114c05a81450d39000e00182070e59003e37d800f01870e541fd40878d52182c0548408801f164c27581808007004c10383e700060564120846f07be18b41fa83f7071a10aa001c01307ce000c120846f07be18b41fa83f7071a081c21540038026072c10383e702ea05cc1f08437099a136426984d7085e115c2478641093a002c1a883f10d0a07e41ee83df0186031406382970116021c376800300b20e3c0078309072a0b3414c82750296038a007c1d5025e044c1c281430e961864212845b001d044e0ea812f06d20dcc08984af095a108421c82fe886f0fdc10383df08570c0409f820d03aa1aa41fa83910bf20e4435585e507731044204438f8b16165c2c4866b0b210da6241841d084210dc17fc021029508360e581f90e9e14b4293866b0a41052e0ea812f02960424085819f037a155a009c1cb040e004c02d830b041a150417f8638867f0c2c227873b01610bfe26c84530162026c228420d837208340ac82118e5e0902106c1b9093e031418583e707c200ec318824080770c2c02d821108d21c7c223800b011a00ec2214013840e004c0dc87588027081c0098159041a1d64120846f0c5a18841fa873d00b210ac19f87148027081c009875885e71bec1c0865106120e3c1fd429785fe0bca12bc749052e1942009c4e1040e0f9c00980c5010e1a2422384490c3a18b4377847107be09041fa82d107720cfc353401389c2072c10383e707c20844233846908d611dc39e80130886019426e401388960904215862107ba11bc23882570e921b0c316844906120fd404681af067e004c1bf8368889700ec046844b098a01941a844e1840e13843acc74d0db214a2270c059040e1384107873d87ba1d343ab810f033e06f439e46a78bb217e435382170bc919ae208821689c3072c10383e70cd60f741f0868509c21d0c274425186120942335c03900b21d3410383dd07c21d5c087819f037a075c33581d48eaf14bc3a1853e8cd704dc33585108cf306f405045318a6207b433c4753838e0dc43a947558e8617323a9c01b0cd91d463a185fe8e9f159c0fc851e8e9b07e40fb850e8e970e541c281ae8e930bfc361474783da14ba3a2c30d0e211d0e0de86968dc306f43704741837a06aa1fec2e504cd0f9e1ed83e587ce15741ed83e307fa0f942fe873f823206f4349418182de060213fc36f04fd06060f6818084ff0ba413f448583de1212012c1ff00491b6e07c86da833307f40cc407f80fe00da11fc0d900b6021a0bdc17b006d05de06f8177047d0b2e16580868e6b06f410187348e7b1b64288473b813611442a0414f838e053a39cc10f038e07dc32c4737837a1cd608786fc8c8f06f4323473386fa0f3a398c25f06c60d0236fc0d50dbd02de08480b688db) (ReplayFast.packedGroup 6 0x78c2894003800e0044010852b03d6150c0278011004205140014021800e07bc0f6850f0042013e11280e308a10086001800703de004e1f085108023001c00880130a62077439b40138022000c0a28003000e078c05840118026001c0ee801080270084001805d002605141148227021e000c00381dd010602fc2aa8301006e062423c848706fa0ddc0e98065009e0a8c1cd805700d2020437580e1088e126c25e808b06660fc41ee835504ee1564365854a817f0f84001408787560db41a540138026001a02ec00703ba07ec010c00703ba0044003800307c20082027c0bf008602ea010c7470abd000e00381dd0c1207bc0f681e30a5215b400880030a5215040328083021e1d6411482f90102062424381d300ad004611286d88007001c30481ef0a52078c2b681ed0a8201940ee80030106043c3ac8225044e0be42ae80230312121c0ab813903a602e405f80f5008e0bec35e82a306460e6c0088371025212a40b040118bea169c176808704be0b7c1d5836d00d20d2c08881a30d061182003c3e7000e00440dc860a802300441f380070b2e1714277860d009e181c0e583df07e21afc34785e306ce0082027c00707ce18341db800707ce17e41f380070022165c2e283dd0c020f7c35f85e3021a008632b85aa80230f9c3058007802206e402786030c1202f42c985bd09d617d400780030d3a14a439a854102ea0084112856d089a0e8426680d508c6001c09881cc80430044010800e809f00440dc85bd09d617d4304800f00060edc02785eb01c20c0402e85df0186052c29487350a820e441fd84d909a6135c239848f093a08f416686ed066605bc0b9826304be0c6421e40c3802206e402e85df0c12013c2f5830101c2193c18a8407075618da02ec0110372182402785eb060203842c983b7001e06c438e84eb0bea020c2e1873f007200c402e8433044a100c2b6808704e21c1c1d683f70212043c08884cd09a6135c2a0849d020e1b3c199826304ca109c15e405d802206e400781b10e3a1cfc2e18609009e17ac18080e10006020c02e82250ada193c1fb8315099a118c3618059010e0eb40d3864300ad021e176842280bb00440dc8609009e17ac180840b062a1bb438f849a809f003c0d881b90822044c018805d07d217f408c804e80bb177c18f85bf00fa08da008c08707be021c00884e30b6216242f085d900ba037c2ee405d8022162404385b109c60f742ed81b30bae030c1db841102260eac08686f7007200cc16383b90b3a153c112838b06fa159c0bf853b00ba0fd2061c08700221aea043c609010e000c30185f5017a1a7429480c3089a1364239823902ea1cd42a040c3802202262ef83ed0ab9021e04380c306da02242ae841101860eac30d81128187004432f4089802201fe1f685de8023000c00881a100fe18242fb80890c0a0d8435a83f1098e11cc11d823901b205d429585430406043c149408980fe18242fb8003011217b4070823b07ba11c42ff8641075605241f840898b7e0f742ff407f80fe022406181b30bd2162c2d984e50bca037e1b080de8187000c05e85eb01c20c0411d862f07f5022603f82d5063e022406183dd02b616e431d85910b7604342d2415b8bf60d742db84e90b1e037e0e583f0818717cc273858d0b6a072c1ee83f10be216e430a4089863e01fc27585bd0b2617d405e8603018602242fe85b90e62169a044c07f09d616f42c98603018602f42fa831f00220d6c2d382e505be01a41ab84eb0b7a164c061834104ca1c34084835b02ca035406f808908de18b42264089893e14a42c985bd09d6000c11c817502e2056c1da854109b206f4101842f0112067a0b2c003047611bc238862d08920b2c1fd40c38006129c251847309a6060203fc2d5076e01fc06181b30b1616cc2f283dd0bce04342cf86cd09a104360d9800304be0d941f886d3097e131c25e84c5061211cc316845504760e0406f8483083a11d42448259057e09e2061c07f010f000c31a85ea80ff004418f85bf010e08dc11784110df20ebc18f85bf00fe0f740d78524810f00442fa8411063e1b1c37c83af08b2021c294830b0b7e085c06182e50349030e02d82670b4e0b8c12f8069047e0b4a043c0f5010e1d14315401182d605940a3831f01860b54001810d068e16e4008861707e2131c25e84730c5a08ec11c86fb01aa037c106808587c2156a008c4eb0b7a164c2fa80bd0aba180c2d3800304be0d8c0fa846f08f608ec339817701aa0044179827b09a6021438c41f589421cc2086c0c303ea0d7400183f1098e12f4239862d047608e437d80d501be0434106c37f04a205c431d868083eb08d42ae40c382d605940a380030b7e08bc061416b8366051a0b2c5eb019f0f842aa40c38466104418f86f9042e0ebc067852b02d6030c04382f8819f0ebc067820d01a603d43118510819f0ebc18f841104ce0b8c067803702ca0b1c294851106a2188c0fa84be8483016c381414b8482052c04186af0d3615b41128020820b04140e6414b80b6000c06c823b08de052c301862d0482182418586c907f615b41c68225067d09060078240829710440a5404f87560db40c1804f07ad095e30e8498847f123411f4113868a044a117c0d9000608ba0d2c2df034a069c1d64237846e0b8a120c0d9000609041f0822f0abd090606c8003045e))) (q (q (ReplayFast.packedGroup 6 0xa141ef80b5034a0f842a683db0b8a16b413b82af027a0b7414f42bd8b7a16b41438285050600b40158029057a0f6c1ef82af0b8a02d409e8575000613f415fc27908fd0af62d685c1019e126c30e8301050e0a14141802d005600a43088680856b17041c3865d055b170415682a7070e0d841de42af850e0a14141802d005600a41ed83df055e1712159c28b009a09fa158c26d07b10abe0df80b4853f15d400184fc81f3072407c409583820252106c3e304190406195810082070cac081429986560c4214bc32b08350a5619582ae85270cac159429186560c9a028c33d00a10a3e19d805085170ce4028427f866e014207dc0fb00a103fe07f805081cf039c02840eb81d60142076c0ed00a109ee186805081fb03f4028427985ce014213bc2e500a109d6175805084df0b1c028426d85860142134c33500a1099e190805084830c7402841bf863e01420c6c2c100a10626187805082f7104402840f181e201420a1c41700a104f620a805081ef03dc02840cf860214d2060c7130b9d00fe199832f007e0c5a028c0510bd501f60c4817a80a3033c060850300a215540db85ea80a317ac28180c100fa06e42be819900a20f7411c40c18bd606fc29085ed018215a40f4813d04d217a209ec07d021e050c2be81c504ce00cc12081430afa104c060807d030e07f40c680430279099e12081430afa104c03e82c904cb061c0fe8628848317bc1ed85ea8183050c2be807d0bd603040cc41bf80fa050c2be86b90331035611280d48287050c0df850282b7005c15a407d837e140c03e857d0287000c2e440c180a6056c133407d8bd60f741328555018208e4120814300fa09aa132c3e10bd503062e485ed0a7a06fc28180030afa09940f381f10ad214840e280c1014a056c20c42658bd209942f685eb04d318ec2f2426584ca04242f685eb0bd214f41c685e507ea134c25183ee84cb17ac0df850304ca06dc0dc85550afa0f742f58237043e099e1ed85ee84cb17a42f5826704ca17b42f585e90a7a0e342e4830b014d099e1b085e484cb148429b85c9037e140c001857d03fe0a2207cc0f90c3d06fe2f580cf837e033a083c2e9020d06fe0df862502320f742f5425980de018c0df86db043606aa128c1c3009e085400d826a848304640e083ad043608ba11fc177081108c61858231048108ee185872481d303a40c24107834a041a0bfc1a102fd069e09f839c80bb01742e741438342069a048c347028500c604880308107020c01840d5868e0352043c0870061013e027803084731b8401842378e8600c211ac3470cbd08be34b8030842f117c01842158c2600c2106c3470cd108161a9803083f70ec401841f589a200c20e9c27f0061074632b803083970d2401841b38cc200c20d7c4b10061069e31f80308237046c0184117822e00c20d2c2690061068e1d980308233046401841a186da00c20c8c36f006106061b5803082c30d1c0b0417f869a00c20bcc34f006105de1d5803082e30d1c136416b868e099a0b2c3010489056e0f9865a82971294226414188121aa40ea412980360724096412183ce1c6a088c09d039d00c62fe803107c2156204ac255049e08741d340318cbe00c40dd81910bfa00c410f868e806316042e680030a0e06fc04a80310bce1c7415a82b1002e018c359409587ce1802018c5fd07b618042c08129029617fc2fe858103de0c1c15a80170062042408785f10a7e17341c8806f012a0fec26786d709a60adc09084a30d9e0d0c12d85a1022209f2018c5ff056a00c40df871d015e0504031806f033e19d402b85cd040a02b414782f702b60ca42034141828217320a4c1b90017002c10a41418bfe16040018507037e0504195841b02b6052403786750409056e2f8830103ee080c3a9856b0a4a168c36484d302b3123c30841418b02000c283832b083605040a5c5250293019c09c41418bfe17c40018507037e02bc15a8031032e018c010819f0a7e0e44267806f0c8e015c15b86750dae1004056812101660f4a09cc1c300de1a6415a41298b9a000c2834113839e14641fa411185d209b2086c3650b09041e03882e081eb087c34640d9860e0362071c0f904a9038628a81e90075037e0fc851481b30e340f883fa81ab07540a1840881870b141eb403d872200f205fc1a9075a0d12059c28b051e0e7a005c1ef060e12fc059813f037207bc05f86f102b20c1c07083f1090a193426c84d70556031c217849d00160ccc01f83bb02f102ce0dc81ef017e1bc40ac830707b60384061817307be0f84242864d099a136415580c708c610bc229800b08861a1424b831b05e207440a080b28187081c1ee83e10ead02fe23780b18c5a1212048c36d0cc1020e08b826e80ab015404840818a62161c29981e70ac5004604080070006174c29c81ed01061724008800309b211cc2bb820707ba1d52041c00301060f7c2e3401180220fd2041c31f00fa10d437486e107f90206003800300d30f842a8405d870e172a027c1190dc900462e983910b95001e2e880038006001c1f380110a5a07bc306401187ce000c30683e70006001c0ee81ed0a8a1cdc0084021837a1ab2008c01107ce000c348401187ce182c001c0070106000c0dc800f002207bc3574011802215b40f186ae802308943964003800e004400180210ade0784295402183de) (ReplayFast.packedGroup 6 0x2b20fbc1f70159062e0c580ac821f043c0564203840602b20fec1fd015907ee112822e825f199405640b783e202da05ac13d0382087c38e80b5081503d612080ac810b180c0fd812f0a12173c00185830c0603d410f808481eb180c1f080f50ab507ee1ed8606825f180c0fd812f0ab507ee1f0860283eb1ce40564137826e02b20a8c1510159077e049854880f301e405641c387ba0f7c28081bd018106be15d8387099d056e136815a83370bd4028418d800614120b3c5010006171a0b1c1f10d39056e0758050816b099c05a40ed8a5203b4009415587060e4c0c6414d86660bbc1984139809e157207dc063023502fe0bb840e815b150405683e10a5d02b62a080ad017e087c1ed8544817f08dc1ee8540816b0e9c05f40ad8a72024c05a404f815a083402740ad815a087c219804f07d2177a05fc13d053e094a05bc3910d3902b60498007800e142a027c0930a16013c003c0070b09013e056804f0b4d02b608c8191029a070410e821b074e1a92027c5f50126142c2e8804f015a1504022856d038203ec05f805900b614a435080b70c1103ee0f38608817f097c168848f09a6113430440ad838204643138198809f180c08c81bd0d260f94305804f017e09aa02fc3a3077d0076210805f0039025e04f809d036501de323815500ee070c13c8687022a046404b8167006e04e4068816b05b9025e00b80fb012d024e0aa802d838601dc11c86d70e82018c08a809305d205ac0e1809304f201dc01680570dd2033417b81f50cea02b20a5c357070e052c1a04155838608d408c862482a719542d34139803609d404b412f83860f741ef81190d0e1772075c0fb01d600da017c17302de00ba08dc2750d810406226852281bf04040f980de8203192c2b140958382065404a8143049902560a1809481db0f6c1ee82050a5900960128510808b070408c872a80830114020827c81ab198c0de860b07be178c10680c182321a4a048c39107f501e60a186d480df045c3374061823206b410a404b89420d02016c06f00c21a6403c80368017002c02585d1005a03042bc8091054e175406a801109fd035601685d1038e0f841ef80ed0aa103062e882af005a1744025800b032a05dc0d081af004e0e7c1f081fb0aa102460d881b9036a13fc1f385510baa01ce039823900ee0942025c5d100d2024402585650552089406a82368123012c2b285cb001607740f985d30182024411282a8812306f42e78237074a17543948675012211f2025c0690b9e012c0ee85cb01ea174c0ad83db0af2087c2ea40f587ba08da076c1190d0e171a02ec19b0259012e025805d01da0714157822305920e9c07f8254812b086c07f809481db0714126824f01da0e9a02ec5cf0af2002c29c81df0b96056c2e9404b8b9e172c1b0800b0a720e24025805d0af203041f381df0baa03d406e85d3077e12dc1d040f58a3a019c1f081390aa101761ed804b0baa0f841ef855101ea171a025c5cf0b960d84005853909fe012c28e81010af20f6c1ee83e10baa01742a8410183be0a7202ec67f043e046c1bd404b89fe173c2e58361001614e405784310af20f6c1f085d50aa206ec33f821f0d3e093402581008017174c005805d005a0a1c067c10f037a04640d0818b024d00b61ee85d08017174414985650ba6033c2bc81e3001600b42e7400b80160f6c2ea83dd02ee085a065c15702a6010c06540cf830e174c0b181fd052615941268255025e07a4067851c825f081c00585d303fa0a4c2b283f5099a118c097804305920aba097c155025e0732067c0cf00d1058e0dd80688197032c0b1402d82b6172a005c5d30ba20abc005857907c200b42a84241821e07140fe86fc80170a4c2b281e30016173c2e585d102b70f842a883dd0c760f7c0d881b90b8e13fc08c868680171744142855107ce1754016857900161cd428e400b852615940f482850aa20f9c2ea83f509b211cc141810f0316002c0dc815a8017002c0adc4ff02b60f740d0400b80160aac12083d4819f080c0dd80ce855f0f6c2ea429385260aa2155c1ef0c790a4e14982ab08150ab6112806885570894143429f81da03fc01b429385520a7c14942a98baa0a9e1ed85d0853f10140fb81d70ba2014c1f080210aa10a4e39482878aa20a161f085d085070e641cb84da82c7058c01b421186e20ac20adc1c302b604b2100c18307ad07d617b82928237046c0a6402980521d2a06bc02901ad06ce0148650831b00a422e417d805210a20afc029087d00be014802e80d700a4035401d80520072067c201049e095410e817c816b13cc0018532805316f41ee8028805b06ec0fe815e805709dc21a40298b7a16b42e085b5005216ec15683610972127410880cf055e0ad412f802d0b3100a62de802b0b6a00a42cc85ad04be08440d980b5031a05dc0fa42118b7a0f7c2d841f583ea06fc33e8210836706842da81f50b7a16b415482a707b600a42e2859902ee0d9412f8733096902d62e085ad05560a9c180832c805b069413b82da80570f6c2e24029830216f41438285050600b4015802907b60f7c2e280b5034a06ca0fac2bd0b3216f42e085ad05560a9c1ed85c5053e0c0437381f5082616ec1c385b483eb0a7c2de83dd050e00a4016802b05060a141ef80b5034a0f6c2e281f5052d0a7e2de83dd050e00a4016802b0506)) (q (ReplayFast.packedGroup 6 0x6a61f081de8123024408dc5830b0a0f741f080ad0a910246008804b03c601940108573012204fc1f085848123024403381c70235069e1c380a68147070c09f407983c601e40518036834705dc01b40c38202030c05c4197824a0704358829e80ef04f403b81250382094c1d3817d037506160ca81a1027a065a071c18501c504de079824a819f17d409b8557019e15fc1ed819f87ba066e0928236832f045c1eb826f0171017e02f819682d303fc36e4143820a06aa068c1510351033e2fa80d10466024c067413787c217d2051c177014501e60bd807881471d3405181d68173056c05c412787c2024c2af40f780ce067a00fc2b9003d03ae01881a681a30f842ab40bb822e068a05cc1170202068a054c125027a094a03cc13703a9014e05280ba80630f9c018808300f202a4136808300a603442bd80b9010600d40be80f702cd03460a180a880a70f7c02940a9806202a4029808300f20f7c2ec40a98106014c054835f022e0342054c0530152020c018807907be1672054c08306fa0bec047c08f001502562d485f70ba60d94047c25f092101e603e81be80a7014c1f282a30e220dd4054804f01a20fac2ae405387ca0bd405481bf006300c40e28031038e0f1c0058079011d00c61ba82a3040a00c404a80790002142c2c2808f00a502560fe809480f30f6c1ee811680eb000c0e1403187960dd41e383c5054600c403a816900f2002c09f83e1011f142c001858480630f2c1ba83c5054600c40b4807583ee049a018c0eb00620f241e383c50546083404780750d75023e033808f03360c4a0fbc205021d07d603b81cf04a9056e0ae815b006d050e1b8826d0286194a0f9c00f0e1613e2068c1a1037e068c13480d1040101e614f807883cb1abc2c3418383420464093418187be013a0afc125037503860708608803f0e4c182801f04ba0a6a0aac15f02aa0d02061c1810185012e2c2804b03620f7c1ee83e10af603042a4404b8afe097c2c2838706ca0fc402584bc82e3045c0bf410385d205c201dc1f10075039e14582b301ce00da05cc1830de902be0578102802702e400940bb8176004a0f1c2030025039e07380128313062400941e184f6004a072c0e50025008e011801281e703cc00940ef81de004a0e7c1ff00250196032801280cf019c00940a38146004a052c0a50025035620780d4837f101c06a41bb881603520d1c40901a9065e20680d482fb099c06a413d827a03520bdc22701a905de11480d482bb088c06a415b844203520a8c22b01a9053e11680d48297068c06a414184320352092c21f01a904861d480d4822f05dc06a411187fe0352082c22501a9040620980d4812f079404b402983ce00a207ec1f1047500360dc800c819b078406640f784ea056a07ac1bb0dc501860de8060802f043c00b4073832e01ca037c1a100dd032e0ae80ca801f003c07a4011802215e207ac549036e1612066c20b022102fe0fc80128023174403480bf07ce035404984ff0372004205fc5d100a613fc049806880a717442e981b90b9602fc04280530aca078c31d4053819a0f842a881f703ae014c01040cd87ce0ab406a40bf87c21544043c3dd0159020e0bd80d480fb06fc06a406d81ea004a00bc1fd030e0542004c1070bbd00060e3859309d600c43018609002e04040ee81fd0b0a07dc2b680930aba08242fa814b0e1e113400484cd08c60414000401780c6005c0ee810f033d005e031819900c600c430180930aba0f942c280d50bea174405e814f021e07d4009856d06160824089809b00ae01c4036808300fa00dc12280170b4e06440964031842a0f9406a8063012615741f580870062068408b826b041a005c01b8071064a015c06680be81e30fb4049855c81db078c38240e183ce15b2062c125030e1a2c0a840a9876e0f94054407581d609e403a409f81fa1ada04ec3830685025e0e687010262025a014c46509a607340e783f90262027c04e8028816b074c2a9403d860200f2048c0f1002501de07b801380261472039c371018501160f68090802714a40be8073036201dc28980130a2a0f9c0da852d03f61442009c0770a26011427885290026084c323404580ee144c039817d0a52000c0db80450a2901de2958077016a13c407680e0816b0314049851080ef01cc29480770a2206d4090407787ce14b403b84f1000602d428a412181da1452039c0ed0a2a000c27881c7024203b428a800309e201cc11f4101821e1962039c0ed0a2a14a41a884bd0c5a14ac03981e3020101160228510824314a41a884bd0c5a01cc29583e70a5a1bfc28a852b00e618b40908513071a07cc10c8141027a0c043754073846a145400184f102fa149c29481c707ce14b40398012847f144c08781f70cb108d60be85270a5208d42968413047e087c00942118316084211ac3db0a5105f61ee8528805305f4014422f8126154a10ec50d0006174a10dc4fb0006166a08ec11d025506361ac8361015a021209fc5490aa2000c27a40e180060382067c5cb031a15fa056c0cf0159032e06580ac802304fc008407d80fa02b210bc2650159050609f8140816704fc0594081827e0202010c0210159053e0a780ac842b1d4c0564199833202b2055c13f0155083633680ac824b04940564023804602b2102c13f073d061e0c380ac827704fc09d415782ae) (q (ReplayFast.packedGroup 6 0xf841ef849104b6024c05a400f800e00c4007800680370e44093400f803602141ee8020800f0014001800b019e001c007401d821609cc035808a801f18242d380110722008c269830702b1001e00380110006003c0ba800b019e0e241db800503d6037430482970046136426b8473093a08f410381bb062a1912007c0110016033c00186090722001401184d3091e136422984cd08c60c1c09c84eb0b260374031801d0ada00bc007800987da0022007c08506e2006c00783cd007a096c166400f809e02141b8801b038e04ac08e800f02c200cc01a81db015e0152017c003000a002c06e859309d604e430480cf060e0e4401184cd08c61364229801d0ada006c04281c70032045c05d806f00e6068a00ec1eb099208240e680cd02de05cc099801d005d00f6140810304f900661f58138801f19ec08e4005800a0064007803187c2004403a813e801f003c0938004801f033c0018005001e021400c801102420f841ee802d020e0f7c117402d8a9600b408a4021820e018435d4019801e021400280030016033c2c3839100220c0401083fb09a6123c25183e10a9206f4048803106b2043403081190ae600640d68036806300441f08549037a0c041ef83430c2215ec0848573015a0282010c58703ce02041f080c90a91003e06780050006002c0078021043a0d840ba800d83da00341f080a28043001400580030b0e033c1b080110602034425e83e107e20f7c1ee8549036203042bd400f8016001400180cf0356049c0088361071207b4007812106020f7c0da87230126154c1ee801584b6074c2a54005800e033c00580030b0a164c27586090272019c0e381ed00220c0402284cd09a6135c231848f093a001405f856d041207340988135007a169c00d8015099200842ef81530ced00861668263007d00560e380d3013203c40a940058c1204e403381ed072200142b682090226026c02b807100fd001603380ab014a075c0ec817702f604ec01b828d01de0a640294003800a00540018010802b0054286812700010056002800b019e00540104023860e07bc1fd402180020214008802106fa00c40118365031a012a018c10f036200c402881f309f619e40a7870880a308540438716806306d40d8810f0602062c1ee86110306123c27a84d3090a00c2011c10f010a062c1f884bd0c5a03b4028803103c613dc0ab802300f101461f880b109790086000802106ca0634042804b81ee08541f0854a804300040878011060202140c58021036206d41ee83df0922060c2a9825b04be07cc0e987168043003c0004015800a002c0678001002a008401cc1c303e500ae0e184f480430d840088301034d005600a83dd07be0f84049822f020e152a00ac1af0061003e0088301014d00162c3802b0b0a002c06780110072021401080db00b6003c0258004801f1614043800e800b0c041f884c7097a1314217861d093a023400a8005048d012e0c680ea804316140f18065004203aa01cc04b0ae616141f083df07ba15240e8857a805706ac27c4029819e0d84042400b805604f400581c1032e02a41d3817d02bd002e0a3802b001601dc0e081970152061c0ca80390109002e0058029005604f403e81ba807307c4067838700520d84005802b027a094c0b683a702fa017a005c0290056002c04283dd0309002e041803903e2033c1c880890056056c07f8125005204f41b086bb00a209e413b800b02c603f427d40518566014417d82b707f6135422083bd074606fa044c02b024a00a403ec07d0d7500e6015815b027a00e40474083805604f404f8039838a00aa014c0290056022409e81ba8053033c0158207028205740ad83a7010600e42b684eb0b2604f40e2816903ba02dc0fe85d10722016c185802907f2123c2668463039a04d420f8096810700ac0ad815d010502de09e81f4813f05741d381f4811f07f40b4408980fa0222041c1410ada00040f3813d0a1603fc0678391074e072404f80fb0ba2169c12f80e70616073a000c0010a1500ae01580110006033c04180df0a1a023c090821b016e01f413b8435000603da05bc02b016e037e06f811a824307b41c8836504be199c1fa411b8112024c35d411584d60f740b84089809e0222082c11703420f5a073c6d107f1014e05f8052810700ac00880030106039c0e180110006039c07bc3e109e9039e0478010810700ac04180df80fa0afa041c0110006020c0b383df0a15020e0498082816f059c0c08011000619c2047c0030a15020e35d80008063043c0e381e301ed00ae01581ab0062033c0088587016e13e2015c011022a161c047808300560212064c105037a037c0c78142815b053c362408f8022046c2c18587022a00c406780ad00fa023c2b9837104da09dc064827e811f01f41c8858506ca0f740478119047208dc08b82fb02fe0b640a880e68237161c08a802b809615cc056807d005502b60568584822b1614075c3e10a910346316839107e5032601881e1031203ac24a8121079d02b61ef857a806300c42c34091822a0342018c11b0362043c0488583010606ac0f980ad0ae60dc4136821101420834018817d029e048c064828e815b02b413883e902d615ec03e86e88123033c00880910b0a07540d484f883ab0e1c1184171823205c208dc11b002202441858585019e0d840d341ab8b0a) (ReplayFast.packedGroup 5 0xf9c0008003000a002400580cf000e003c0088029002202140ea800d036e067c2a8400f8006001403640078002000c00281fd0012066400785d1020202f424580070ada0504324400783d21a72000c0090016001400080cf00060044042800707c200aa003c00707c20062003c16507ba0f840c3810f04b2001c2a540118202003a006c307034d00260028609000607f4005810f0ba60024286800d001e04040148011036e157c09280f480230fc412b84bc801f043c0c381c503fa085c12a814102b6032c0218047002e0ddc062400d800a000c25d8198801300140978002800f06440944005819e006c0428389000e0024001800f03360014006806902c603da006c19b028900160048003001e066c06780070016001404280290712049c0f8830700d2059439183e1002a1aea002c003038a003c08081170342065400283d701720134024805d00210026001800f0336071400383e10049001e005801b010a001c004800c800f006c001800f0016033c04281390ba218240b285a70322001c0e5807e800f02140038139039e1744304830102ca169c0098191071207140a5811107da0a842ef8059034a0a24171817900f6047c09b8036802706440038609039e0e24103814102b609242b680e10226122c121809b04b6004c02083ed034a177a004c609019e006c042800b0ba205942d38139001e002200dc003038a003c0808117034206541eb80b9009a012412a819d0259006612c85508023003c001800b0202068408b8195020a009c06183d104a60a54059815d0db603e40df82d70521003e1ee8018801b142c30480d909a6123c24c85d0800f073c0e2800703260e9c0ad80e5049d001e0e7824d04aa03cc0ad4005800a0934074824e800b0574071815a8007001c00280030016003427c858700760042006c1ab000f0014001800b019e001c006800f06c210c400d84fb035e143200dc17506c20e2400d81b50126152c1e18010803705d41b081eb0d29003e006800b000e001400181eb01ba033c042800f00360d941ee81a1022e00741be839307220e0c276859503ca0fc434a84c7098a05b40b7817308e612741e98633056e0cc40a680c70365007600e81b9007100761ee836503d6037434a83f102de05cc26384bd098a130c239842f094218b424e801f0c660a94011820709da143411b855f041e035418a832f06620bf406b8155013a098400e401b8b52052427d400f800e033c001801b002200140058303019e000c003800d012a04841f0802c801b002c00380cf000a000c007836102ea10c4010800d0a1900860078007000a000c00580cf00220f741b083890606)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2197786 : (runProg 5 (evenMask 217) (s2197786,get4 s2197786 0) p2197786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h44 h59 h64 h73 h84 h90 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2197786 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1540,Z3246,Z4161⟩,⟨(R Z544 u67 67),Z1870,Z3663,(R Z544 u67 67)⟩,⟨Z806,Z2341,Z3952,Z806⟩,⟨(R u84 Z1213 84),Z2758,Z4074,(R u84 Z1213 84)⟩⟩,⟨⟨(R Z269 u5 5),Z1588,Z3321,(R Z269 u5 5)⟩,⟨(R u73 Z626 73),(R u101 Z1935 101),Z3776,(R u73 Z626 73)⟩,⟨(R u84 Z1000 84),Z2418,Z3973,(R u84 Z1000 84)⟩,⟨Z1341,(R (R Z2805 u114 114) u126 126),(R Z4108 u114 114),Z1341⟩⟩,⟨⟨(R u71 Z361 71),(R Z1632 u64 64),Z3385,(R u71 Z361 71)⟩,⟨Z704,Z2051,Z3861,Z704⟩,⟨Z1079,(R (R Z2562 u49 49) u58 58),(R Z4014 u124 124),Z1079⟩,⟨(R u84 Z1425 84),(R Z2883 u64 64),(R Z4128 u126 126),(R u84 Z1425 84)⟩⟩,⟨⟨(R u73 Z467 73),Z1728,Z3574,(R u73 Z467 73)⟩,⟨Z777,(R (R Z2220 u105 105) u123 123),Z3905,Z777⟩,⟨(R u71 Z1167 71),Z2658,Z4049,(R u71 Z1167 71)⟩,⟨Z1503,(R u59 (R u57 Z3003 57) 59),(R Z4145 u126 126),Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1554,(R (R Z3259 u123 123) u125 125),(R (R Z4165 u124 124) u126 126)⟩,⟨(R Z570 u44 44),(R u37 (R Z1888 u5 5) 37),Z3689,(R Z570 u44 44)⟩,⟨Z864,Z2346,Z3956,Z864⟩,⟨(R u84 Z1220 84),Z2766,Z4087,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z306 7),Z1595,Z3328,(R u7 Z306 7)⟩,⟨Z635,(R u37 (R u7 Z1971 7) 37),Z3795,Z635⟩,⟨(R u84 Z1019 84),Z2432,(R Z3977 u124 124),(R u84 Z1019 84)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2834,(R Z4112 u126 126),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z367 71),Z1642,Z3434,(R u71 Z367 71)⟩,⟨(R u71 Z736 71),Z2059,Z3866,(R u71 Z736 71)⟩,⟨Z1100,(R (R Z2641 u113 113) u123 123),Z4035,Z1100⟩,⟨(R u84 Z1437 84),Z2888,(R Z4133 u106 106),(R u84 Z1437 84)⟩⟩,⟨⟨Z493,Z1799,Z3610,Z493⟩,⟨Z790,Z2258,Z3929,Z790⟩,⟨(R u71 Z1174 71),(R Z2670 u20 20),Z4058,(R u71 Z1174 71)⟩,⟨Z1510,(R u59 (R u57 Z3013 57) 59),Z4149,Z1510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1579,Z3298,(R u7 (R u1 Z101 1) 7)⟩,⟨Z593,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3712,Z593⟩,⟨Z917,(R (R Z2376 u106 106) u126 126),Z3963,Z917⟩,⟨Z1224,Z2771,Z4095,Z1224⟩⟩,⟨⟨(R u71 Z320 71),Z1605,Z3351,(R u71 Z320 71)⟩,⟨Z675,(R u101 (R u71 Z1997 71) 101),Z3823,Z675⟩,⟨Z1025,(R (R Z2460 u44 44) u64 64),Z4001,Z1025⟩,⟨Z1394,Z2843,Z4116,Z1394⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1656,Z3456,(R u73 (R u65 Z415 65) 73)⟩,⟨(R u71 Z751 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3875,(R u71 Z751 71)⟩,⟨Z1123,(R Z2645 u123 123),(R Z4041 u106 106),Z1123⟩,⟨(R (R Z1472 u25 25) u61 61),Z2907,(R (R Z4137 u106 106) u124 124),(R (R Z1472 u25 25) u61 61)⟩⟩,⟨⟨(R u73 Z523 73),Z1818,Z3616,(R u73 Z523 73)⟩,⟨Z797,(R u37 Z2291 37),Z3939,Z797⟩,⟨Z1191,(R u84 Z2692 84),Z4064,Z1191⟩,⟨Z1520,(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z4153 u114 114),Z1520⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1583,(R (R Z3311 u124 124) u126 126),(R u84 Z186 84)⟩,⟨Z598,(R u37 Z1912 37),Z3756,Z598⟩,⟨(R u84 Z952 84),Z2389,Z3968,(R u84 Z952 84)⟩,⟨Z1228,Z2795,Z4103,Z1228⟩⟩,⟨⟨Z334,(R Z1628 u64 64),Z3373,Z334⟩,⟨Z699,Z2022,Z3831,Z699⟩,⟨Z1058,Z2484,(R Z4008 u106 106),Z1058⟩,⟨Z1413,Z2872,Z4123,Z1413⟩⟩,⟨⟨Z440,(R u37 (R u1 Z1672 1) 37),Z3495,Z440⟩,⟨Z770,Z2205,Z3879,Z770⟩,⟨(R u7 Z1137 7),Z2649,Z4045,(R u7 Z1137 7)⟩,⟨(R (R Z1498 u89 89) u125 125),Z2911,(R Z4141 u114 114),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u73 Z531 73),(R Z1839 u44 44),Z3651,(R u73 Z531 73)⟩,⟨Z801,(R (R Z2325 u105 105) u125 125),Z3945,Z801⟩,⟨(R Z1205 u20 20),(R u101 Z2742 101),(R Z4070 u106 106),(R Z1205 u20 20)⟩,⟨(R u90 Z1532 90),(R (R Z3183 u58 58) u61 61),(R Z4157 u114 114),(R u90 Z1532 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u90 Z1543 90),Z3247,(R Z4162 u124 124)⟩,⟨Z546,(R u37 Z1873 37),Z3665,Z546⟩,⟨Z808,Z2342,Z3953,Z808⟩,⟨(R u84 Z1215 84),Z2760,Z4075,(R u84 Z1215 84)⟩⟩,⟨⟨Z287,Z1589,Z3322,Z287⟩,⟨Z628,(R u101 Z1939 101),Z3778,Z628⟩,⟨(R u84 Z1004 84),Z2420,(R Z3974 u114 114),(R u84 Z1004 84)⟩,⟨(R Z1362 u25 25),Z2806,Z4109,(R Z1362 u25 25)⟩⟩,⟨⟨(R u71 Z362 71),Z1637,Z3386,(R u71 Z362 71)⟩,⟨(R u7 Z719 7),Z2054,Z3862,(R u7 Z719 7)⟩,⟨Z1089,(R (R Z2563 u49 49) u58 58),(R Z4015 u126 126),Z1089⟩,⟨(R u84 Z1428 84),(R Z2885 u64 64),(R Z4129 u126 126),(R u84 Z1428 84)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1729,Z3589,(R u90 (R u73 Z469 73) 90)⟩,⟨Z778,(R (R Z2222 u105 105) u123 123),Z3923,Z778⟩,⟨(R u71 Z1169 71),Z2659,Z4050,(R u71 Z1169 71)⟩,⟨Z1504,(R u59 (R u57 Z3010 57) 59),Z4146,Z1504⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1556,(R (R Z3260 u123 123) u125 125),(R Z4166 u124 124)⟩,⟨(R Z571 u44 44),(R u101 Z1891 101),Z3696,(R Z571 u44 44)⟩,⟨Z871,Z2348,(R Z3957 u124 124),Z871⟩,⟨(R u84 Z1221 84),Z2767,Z4089,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 Z315 7),Z1597,Z3331,(R u7 Z315 7)⟩,⟨(R u73 Z644 73),(R u37 (R u7 Z1973 7) 37),Z3801,(R u73 Z644 73)⟩,⟨(R u84 Z1021 84),Z2435,(R Z3978 u126 126),(R u84 Z1021 84)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2837,Z4113,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z1653,Z3437,(R u71 Z368 71)⟩,⟨(R u71 Z739 71),Z2135,Z3868,(R u71 Z739 71)⟩,⟨Z1101,(R (R Z2642 u113 113) u123 123),Z4038,Z1101⟩,⟨Z1447,Z2889,(R (R Z4134 u106 106) u114 114),Z1447⟩⟩,⟨⟨Z499,(R (R Z1813 u67 67) u97 97),Z3612,Z499⟩,⟨Z791,Z2267,(R Z3933 u124 124),Z791⟩,⟨(R u71 Z1175 71),Z2679,Z4060,(R u71 Z1175 71)⟩,⟨Z1514,(R u59 (R u57 Z3014 57) 59),(R Z4150 u124 124),Z1514⟩⟩⟩,⟨⟨⟨Z159,Z1580,Z3299,Z159⟩,⟨Z595,(R u37 Z1906 37),Z3715,Z595⟩,⟨(R Z942 u20 20),(R (R Z2380 u106 106) u126 126),Z3964,(R Z942 u20 20)⟩,⟨(R u84 Z1225 84),Z2772,(R Z4097 u124 124),(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1606,Z3352,(R u71 Z321 71)⟩,⟨Z676,(R u101 (R u71 Z1999 71) 101),Z3827,Z676⟩,⟨Z1028,(R (R Z2461 u44 44) u64 64),Z4002,Z1028⟩,⟨Z1400,Z2850,Z4118,Z1400⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1657,Z3458,(R u73 (R u65 Z418 65) 73)⟩,⟨Z758,(R (R Z2143 u44 44) u58 58),Z3876,Z758⟩,⟨Z1124,(R (R Z2646 u113 113) u123 123),Z4042,Z1124⟩,⟨Z1487,Z2908,(R (R Z4138 u106 106) u126 126),Z1487⟩⟩,⟨⟨Z525,Z1831,Z3619,Z525⟩,⟨Z798,(R (R Z2299 u41 41) u61 61),Z3941,Z798⟩,⟨Z1196,(R (R Z2722 u49 49) u61 61),Z4067,Z1196⟩,⟨(R u90 Z1527 90),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4154 u114 114),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1584,(R (R Z3316 u124 124) u126 126),(R u84 Z187 84)⟩,⟨Z599,Z1931,Z3759,Z599⟩,⟨Z961,Z2408,Z3969,Z961⟩,⟨(R u90 Z1331 90),(R (R Z2800 u114 114) u126 126),(R Z4105 u106 106),(R u90 Z1331 90)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1629 u64 64),Z3380,(R u7 Z340 7)⟩,⟨Z701,Z2028,Z3854,Z701⟩,⟨(R (R Z1072 u69 69) u81 81),Z2485,Z4009,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u90 Z1421 90),Z2878,Z4124,(R u90 Z1421 90)⟩⟩,⟨⟨Z453,Z1712,Z3506,Z453⟩,⟨Z771,(R (R Z2217 u105 105) u123 123),Z3881,Z771⟩,⟨(R u7 Z1143 7),Z2650,Z4046,(R u7 Z1143 7)⟩,⟨(R (R Z1499 u89 89) u125 125),(R u59 (R u57 Z3000 57) 59),Z4142,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u73 Z532 73),(R Z1842 u44 44),Z3653,(R u73 Z532 73)⟩,⟨Z802,Z2329,Z3948,Z802⟩,⟨(R u84 Z1209 84),(R (R Z2748 u113 113) u125 125),Z4071,(R u84 Z1209 84)⟩,⟨Z1534,(R (R Z3184 u58 58) u64 64),Z4158,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z1550 u126 126),Z3257,(R Z4163 u126 126)⟩,⟨Z557,(R u37 Z1879 37),Z3670,Z557⟩,⟨(R u1 Z817 1),Z2344,(R Z3954 u114 114),(R u1 Z817 1)⟩,⟨Z1217,Z2762,(R Z4076 u124 124),Z1217⟩⟩,⟨⟨Z293,Z1592,Z3325,Z293⟩,⟨(R u73 Z631 73),(R u101 Z1941 101),Z3780,(R u73 Z631 73)⟩,⟨(R u84 Z1017 84),Z2427,Z3975,(R u84 Z1017 84)⟩,⟨Z1373,Z2811,Z4110,Z1373⟩⟩,⟨⟨(R u71 Z364 71),Z1638,Z3390,(R u71 Z364 71)⟩,⟨(R u7 Z722 7),Z2056,Z3863,(R u7 Z722 7)⟩,⟨Z1092,(R Z2567 u58 58),Z4016,Z1092⟩,⟨(R u90 (R u84 Z1431 84) 90),Z2886,Z4130,(R u90 (R u84 Z1431 84) 90)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1732,Z3593,(R u90 (R u73 Z472 73) 90)⟩,⟨Z787,Z2254,Z3925,Z787⟩,⟨(R u71 Z1171 71),Z2661,(R Z4056 u106 106),(R u71 Z1171 71)⟩,⟨Z1508,(R u59 (R u57 Z3011 57) 59),(R Z4147 u114 114),Z1508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1558,(R Z3262 u123 123),(R Z4167 u126 126)⟩,⟨(R Z572 u44 44),(R u101 Z1892 101),Z3708,(R Z572 u44 44)⟩,⟨(R (R Z885 u20 20) u26 26),Z2359,(R Z3958 u126 126),(R (R Z885 u20 20) u26 26)⟩,⟨Z1222,Z2768,(R Z4091 u114 114),Z1222⟩⟩,⟨⟨(R u7 Z316 7),Z1598,Z3337,(R u7 Z316 7)⟩,⟨(R Z649 u69 69),(R u37 (R u7 Z1974 7) 37),Z3820,(R Z649 u69 69)⟩,⟨(R u84 Z1022 84),(R (R Z2456 u44 44) u64 64),Z3979,(R u84 Z1022 84)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2839,(R Z4114 u106 106),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z369 71),Z1654,Z3439,(R u71 Z369 71)⟩,⟨(R u71 Z745 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3873,(R u71 Z745 71)⟩,⟨Z1108,(R Z2643 u113 113),Z4039,Z1108⟩,⟨(R (R Z1469 u25 25) u61 61),Z2905,(R Z4135 u106 106),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u73 Z520 73),(R (R Z1814 u67 67) u97 97),Z3613,(R u73 Z520 73)⟩,⟨Z794,(R (R Z2275 u106 106) u124 124),(R Z3935 u126 126),Z794⟩,⟨Z1182,(R u84 Z2680 84),(R Z4062 u124 124),Z1182⟩,⟨Z1515,(R u59 (R u57 Z3015 57) 59),(R Z4151 u126 126),Z1515⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z1581,Z3300,(R Z164 u20 20)⟩,⟨Z596,(R u37 Z1907 37),Z3739,Z596⟩,⟨(R u84 Z948 84),Z2382,Z3965,(R u84 Z948 84)⟩,⟨(R u84 Z1226 84),Z2773,(R Z4099 u126 126),(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1612,Z3359,(R u71 Z330 71)⟩,⟨Z678,(R u101 (R u71 Z2000 71) 101),Z3829,Z678⟩,⟨Z1032,Z2463,Z4003,Z1032⟩,⟨Z1401,Z2855,(R Z4120 u114 114),Z1401⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1658,Z3477,(R u73 (R u65 Z424 65) 73)⟩,⟨Z764,Z2170,Z3877,Z764⟩,⟨Z1126,Z2647,Z4043,Z1126⟩,⟨(R (R Z1495 u89 89) u125 125),Z2909,(R Z4139 u106 106),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z526,Z1834,Z3620,Z526⟩,⟨Z799,(R u101 Z2304 101),Z3943,Z799⟩,⟨Z1197,(R u101 Z2729 101),Z4068,Z1197⟩,⟨Z1529,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4155 u114 114) u124 124),Z1529⟩⟩⟩,⟨⟨⟨Z264,Z1585,Z3318,Z264⟩,⟨Z602,(R u101 Z1933 101),Z3762,Z602⟩,⟨(R (R Z969 u67 67) u81 81),Z2411,(R Z3971 u106 106),(R (R Z969 u67 67) u81 81)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z2801 u114 114) u126 126),Z4106,(R u122 (R u90 Z1332 90) 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1630 u64 64),Z3382,(R u7 Z341 7)⟩,⟨Z702,Z2034,Z3859,Z702⟩,⟨(R (R Z1075 u69 69) u81 81),Z2486,Z4010,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z2880 u64 64),(R Z4126 u124 124),(R u90 (R u84 Z1422 84) 90)⟩⟩,⟨⟨Z455,Z1724,Z3534,Z455⟩,⟨Z774,(R Z2218 u105 105),Z3897,Z774⟩,⟨(R u71 Z1163 71),Z2652,(R Z4047 u124 124),(R u71 Z1163 71)⟩,⟨Z1500,(R u59 (R u57 Z3001 57) 59),Z4143,Z1500⟩⟩,⟨⟨(R u73 Z535 73),Z1867,Z3658,(R u73 Z535 73)⟩,⟨Z803,Z2333,Z3949,Z803⟩,⟨Z1210,Z2753,Z4072,Z1210⟩,⟨(R u90 Z1537 90),Z3211,(R Z4159 u124 124),(R u90 Z1537 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z1553,(R (R Z3258 u123 123) u125 125),Z4164⟩,⟨(R Z569 u44 44),(R u37 Z1880 37),Z3675,(R Z569 u44 44)⟩,⟨(R (R Z833 u25 25) u49 49),Z2345,Z3955,(R (R Z833 u25 25) u49 49)⟩,⟨(R u84 Z1219 84),Z2764,(R Z4077 u126 126),(R u84 Z1219 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1594,Z3327,(R (R Z296 u66 66) u69 69)⟩,⟨(R u73 Z632 73),(R u37 (R u7 Z1962 7) 37),Z3783,(R u73 Z632 73)⟩,⟨(R u84 Z1018 84),Z2430,Z3976,(R u84 Z1018 84)⟩,⟨Z1384,Z2831,(R Z4111 u124 124),Z1384⟩⟩,⟨⟨(R u71 Z365 71),Z1639,Z3433,(R u71 Z365 71)⟩,⟨(R u7 Z725 7),Z2057,Z3864,(R u7 Z725 7)⟩,⟨Z1098,Z2594,Z4034,Z1098⟩,⟨(R u90 (R u84 Z1434 84) 90),Z2887,(R Z4132 u106 106),(R u90 (R u84 Z1434 84) 90)⟩⟩,⟨⟨(R u90 Z478 90),Z1791,Z3609,(R u90 Z478 90)⟩,⟨Z788,Z2256,(R Z3927 u114 114),Z788⟩,⟨(R u71 Z1172 71),Z2664,Z4057,(R u71 Z1172 71)⟩,⟨Z1509,(R u59 (R u57 Z3012 57) 59),Z4148,Z1509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1559,(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7)⟩,⟨Z587,(R u101 Z1901 101),Z3710,Z587⟩,⟨(R u90 (R u84 Z901 84) 90),Z2370,Z3961,(R u90 (R u84 Z901 84) 90)⟩,⟨Z1223,Z2770,Z4093,Z1223⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1600,Z3339,(R u7 (R Z317 u5 5) 7)⟩,⟨Z652,(R u101 (R u71 Z1988 71) 101),Z3821,Z652⟩,⟨Z1023,(R (R Z2458 u44 44) u64 64),Z4000,Z1023⟩,⟨(R (R Z1393 u89 89) u123 123),Z2841,(R Z4115 u106 106),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),Z1655,Z3452,(R u71 Z370 71)⟩,⟨(R u71 Z748 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3874,(R u71 Z748 71)⟩,⟨Z1121,(R (R Z2644 u113 113) u123 123),Z4040,Z1121⟩,⟨(R (R Z1470 u25 25) u61 61),Z2906,(R Z4136 u106 106),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u73 Z522 73),(R (R Z1817 u67 67) u97 97),Z3615,(R u73 Z522 73)⟩,⟨Z795,(R u37 Z2278 37),Z3937,Z795⟩,⟨Z1184,(R u84 Z2683 84),(R Z4063 u126 126),Z1184⟩,⟨Z1516,(R u59 Z3061 59),Z4152,Z1516⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1582,Z3310,(R u84 Z184 84)⟩,⟨Z597,(R u37 Z1910 37),Z3754,Z597⟩,⟨(R u84 Z950 84),Z2383,Z3966,(R u84 Z950 84)⟩,⟨(R u84 Z1227 84),Z2783,Z4101,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1614,Z3372,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z689,Z2011,Z3830,Z689⟩,⟨Z1051,Z2482,Z4006,Z1051⟩,⟨Z1404,Z2859,Z4122,Z1404⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),(R u37 (R u1 Z1666 1) 37),Z3481,(R (R (R u73 Z436 73) u89 89) u105 105)⟩,⟨Z768,Z2203,Z3878,Z768⟩,⟨Z1128,Z2648,(R Z4044 u114 114),Z1128⟩,⟨(R (R Z1496 u89 89) u125 125),Z2910,Z4140,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z529,Z1837,Z3645,Z529⟩,⟨Z800,(R u101 Z2317 101),Z3944,Z800⟩,⟨Z1202,(R u101 Z2736 101),Z4069,Z1202⟩,⟨(R u90 Z1531 90),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z4156 u114 114) u126 126),(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨Z267,Z1586,Z3319,Z267⟩,⟨Z609,(R u101 Z1934 101),Z3763,Z609⟩,⟨(R u84 Z997 84),Z2414,Z3972,(R u84 Z997 84)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R (R Z2804 u114 114) u126 126),Z4107,(R u90 (R Z1335 u89 89) 90)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1631 u64 64),Z3384,(R u7 Z344 7)⟩,⟨Z703,Z2035,Z3860,Z703⟩,⟨Z1076,Z2553,Z4012,Z1076⟩,⟨(R u90 Z1423 90),(R Z2881 u64 64),(R Z4127 u124 124),(R u90 Z1423 90)⟩⟩,⟨⟨Z458,Z1726,Z3545,Z458⟩,⟨Z775,(R (R Z2219 u105 105) u123 123),Z3901,Z775⟩,⟨(R u71 Z1165 71),Z2655,(R Z4048 u126 126),(R u71 Z1165 71)⟩,⟨Z1502,(R u59 (R u57 Z3002 57) 59),(R Z4144 u124 124),Z1502⟩⟩,⟨⟨Z538,Z1868,Z3661,Z538⟩,⟨Z804,Z2335,(R Z3951 u106 106),Z804⟩,⟨Z1212,Z2755,(R Z4073 u114 114),Z1212⟩,⟨(R u90 Z1538 90),Z3245,(R Z4160 u126 126),(R u90 Z1538 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2197786 ok2197786)
