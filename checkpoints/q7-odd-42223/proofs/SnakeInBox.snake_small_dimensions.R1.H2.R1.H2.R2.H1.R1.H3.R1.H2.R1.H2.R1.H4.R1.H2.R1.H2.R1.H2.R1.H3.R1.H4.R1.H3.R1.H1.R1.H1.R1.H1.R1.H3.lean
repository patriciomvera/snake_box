import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2362460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359011) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 16107765832) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 140202833862871)) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 1646665) (lf 1908841)) (node (node (lf 117110136316053) (lf 109961363914776) (lf 117110136316053) (lf 117110136316053)) (lf 16174817457) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 103914386186381) (lf 1491011) (lf 103914386186381) (lf 103914386186381)) (lf 105016045559979) (lf 5973286937) (lf 141304358985967))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 2080847) (lf 12148056227) (lf 12148056227)) (lf 1441187619047702560) (lf 141302345490653)) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (lf 90673421238057828838834188) (lf 128107668906181) (lf 16040960235)) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (lf 169328347742228) (lf 14430150867) (lf 9445818464106941382832)) (node (node (lf 8117414157133615890572) (lf 12482895930) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064504349) (lf 6241869851) (lf 141304359002305))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 161631296610310) (lf 15436873824) (lf 161631296610310) (lf 161631296610310)) (lf 565315) (lf 15504007331)) (node (node (lf 1234000593027235859) (lf 12886007872) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 8707709976289488437388) (lf 1925327) (lf 59930162339885)) (node (node (lf 88520954929301) (lf 105564659515436) (lf 88520954929301) (lf 88520954929301)) (lf 6936804533563976614036) (lf 117112149942421) (lf 16443547861)) (node (node (lf 8191210140627843104918) (lf 14362869824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 68725718605853) (lf 3260675))) (node (node (node (lf 13490004101) (lf 3277151) (lf 13490004101) (lf 13490004101)) (lf 12416508041) (lf 117111478853765) (lf 8707908163813707907236)) (node (node (lf 29138736029701) (lf 1884167) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 15906480325) (lf 139104127590573)) (node (node (lf 120407060603027) (lf 105565196386356) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 122609976533143) (lf 208915598770268)) (node (node (lf 88521223381137) (lf 15301640259) (lf 88521223381137) (lf 88521223381137)) (lf 139100905906333) (lf 139103322218701) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326247) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 14228774996) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 140202699579551)) (node (node (lf 253959) (lf 3408249) (lf 253959) (lf 253959)) (lf 129205167055019) (lf 57729796874249) (lf 128108608659657)) (node (node (lf 117110136283269) (lf 14362542104) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 132505178579145) (lf 9372022478413690945710)) (node (node (lf 121506840682645) (lf 1695926) (lf 121506840682645) (lf 121506840682645)) (lf 7010609527555859234970) (lf 123709622509769) (lf 140204578824415))) (node (node (node (lf 4630814725) (lf 3211583) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421873) (lf 123709890896033)) (node (node (lf 11879456909) (lf 10201653272) (lf 11879456909) (lf 11879456909)) (lf 103915460059301) (lf 8560262138234951729288) (lf 16040943843)) (node (node (lf 6715326495144419672198) (lf 13892812828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973740181) (lf 14430134419) (lf 2007251)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 14832853203) (lf 141304224686305))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 15436906596) (lf 12282355879) (lf 12282355879)) (lf 1728707) (lf 59930430971973)) (node (node (lf 10403111059) (lf 1597575) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1053962173398220994) (lf 139104396091627)) (node (node (lf 119309428007061) (lf 11543371820) (lf 119309428007061) (lf 119309428007061)) (lf 9002857884217955877012) (lf 134705007206549) (lf 25233784920)) (node (node (lf 35736342732825) (lf 16107700288) (lf 35736342732825) (lf 35736342732825)) (lf 103916399599773) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 13490135177) (lf 3490145) (lf 13490135177) (lf 13490135177)) (lf 828759099600830600) (lf 125908377182341) (lf 131407277777095)) (node (node (lf 46732801122309) (lf 16912449543) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783085) (lf 15906480269) (lf 9298240007368016167084)) (node (node (lf 837756402579759250) (lf 12080242740) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719513) (lf 999917878962077846) (lf 1711436585126035516)) (node (node (lf 123705863938193) (lf 1966147) (lf 123705863938193) (lf 123705863938193)) (lf 1564735) (lf 121510330736797) (lf 3391763)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 15301640271) (lf 1351717) (lf 1351717)) (lf 7084410014100092207262) (lf 1843297)) (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064430763) (lf 99135754527527676485861384) (lf 15638257865)) (node (node (lf 7822230220957683957892) (lf 16107372568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388643) (lf 132505178579089) (lf 141303419363505)) (node (node (lf 121506572181645) (lf 15302312036) (lf 121506572181645) (lf 121506572181645)) (lf 9224218816401005428890) (lf 123709622493337) (lf 1153061709118554334))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 17047388244) (lf 12148056197) (lf 12148056197)) (lf 141300197695649) (lf 9445746397716005191840)) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (lf 130304812916909) (lf 745551) (lf 16846250155)) (node (node (lf 7896026205551422750854) (lf 125354795368476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916265447589) (lf 1531274456747122756) (lf 2056371)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 16846151899) (lf 1157564759124345056))) (node (node (node (lf 1630343) (lf 3293515) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1966310) (lf 127005875364007) (lf 127005875364007)) (lf 46734143692805) (lf 1603340847951945796)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 7315497029) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 123156845821996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841239) (lf 9002984002601856041108) (lf 16980598971)) (node (node (lf 53330676293657) (lf 1597519) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138589) (lf 139103322218715) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 3424613) (lf 95117487743109) (lf 95117487743109)) (lf 1044936280432230536) (lf 8412670170696942895236) (lf 131407143526567)) (node (node (lf 99516339626131) (lf 85772107743256) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 778319) (lf 9298240007367613317292)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 6510288981) (lf 141304224653533)) (node (node (lf 123708011454617) (lf 2080835) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 9298167940976811344028) (lf 3375385)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1966159) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 12986944728738332016672)) (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (lf 59926403964965) (lf 110514274869385) (lf 16175145161)) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 8117288054694580748428) (lf 2080950) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026797) (lf 977398781112287384) (lf 1153061708313116862))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 1966294) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595480224) (lf 15504023779)) (node (node (lf 7674638256168252833928) (lf 1491079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 1679555) (lf 59930565189677)) (node (node (lf 10330573015638421454868) (lf 17046929436) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996881045) (lf 12544200349672429617172) (lf 1126034062429536434)) (node (node (lf 14966579355) (lf 109964048269376) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 9224371956933029675162) (lf 3187075))) (node (node (node (lf 9731907717) (lf 3424597) (lf 9731907717) (lf 9731907717)) (node (lf 15637733541) (lf 2081008) (lf 15637733541) (lf 15637733541)) (lf 117111747322053) (lf 125909316706469)) (node (node (lf 46730922074131) (lf 15033171975) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 14832771277) (lf 139104396091597)) (node (node (lf 10404368998033204142098) (lf 138550008840236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552530070) (lf 122610110881991) (lf 16846250171)) (node (node (lf 123705863954589) (lf 1753155) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 139103053766813) (lf 3178765))) (node (node (node (lf 95118293049477) (lf 3359083) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 127008023060679) (lf 1071984270166999206)) (node (node (lf 99516339658901) (lf 102264782405656) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 1827023) (lf 132507192090799)) (node (node (lf 103914654638235) (lf 138550545711156) (lf 103914654638235) (lf 103914654638235)) (lf 11584834534455803985946) (lf 5973385241) (lf 9445872513900345000124)) (node (node (lf 8265006124671624741008) (lf 14362935368) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372719) (lf 1826911) (lf 3522841))))) (node (node (node (node (node (lf 155655) (lf 3424547) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 123710025162911)) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (lf 102815948431523) (lf 57729796874309) (lf 7047258185)) (node (node (lf 99516339626117) (lf 10201194520) (lf 99516339626117) (lf 99516339626117)) (lf 16174686353) (lf 12396576851988690042896) (lf 140203773452463)) (node (node (lf 121506572230797) (lf 1597622) (lf 121506572230797) (lf 121506572230797)) (lf 105016045559963) (lf 123709622509781) (lf 141304358887647))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 2080975) (lf 15369281699) (lf 15369281699)) (lf 11806208975238779502624) (lf 123710025212065)) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (lf 97318390292645) (lf 119310502109321) (lf 15906726115)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136010772) (lf 14698586323) (lf 9445818463007429755056)) (node (node (lf 4228128799) (lf 13893058618) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 6376087579) (lf 141304358904033))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 16107962464) (lf 11745419427) (lf 11745419427)) (lf 581699) (lf 15772442787)) (node (node (lf 10134659219) (lf 548871) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1794243) (lf 68726792233005)) (node (node (lf 119307280507029) (lf 11543273516) (lf 119307280507029) (lf 119307280507029)) (lf 9002857885867424759972) (lf 121510599237829) (lf 16443547829)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 68725987057749) (lf 3285391))) (node (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (lf 15637880999) (lf 125907571875973) (lf 9003056068993060733092)) (node (node (lf 46730922074117) (lf 1884295) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605713) (lf 13758931085) (lf 130307497500845)) (node (node (lf 120409073885339) (lf 12080144436) (lf 120409073885339) (lf 120409073885339)) (lf 12416639157) (lf 999917878962176198) (lf 208915598770236)) (node (node (lf 106113677893785) (lf 15302418532) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 123709890863261) (lf 3244303)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1753167) (lf 15235080355) (lf 15235080355)) (lf 140200551866527) (lf 8265145767599913156766)) (node (node (lf 385031) (lf 3424633) (lf 385031) (lf 385031)) (lf 129205167022243) (lf 99135754527527676485877828) (lf 15638257893)) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170915) (lf 114912724066449) (lf 141303419363565)) (node (node (lf 121506840682637) (lf 14228570196) (lf 121506840682637) (lf 121506840682637)) (lf 9224227824150620029098) (lf 123709622509721) (lf 140204578824383))) (node (node (node (lf 9463472261) (lf 3244351) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 15436775508) (lf 12148121765) (lf 12148121765)) (lf 106115691421857) (lf 141302345474209)) (node (node (lf 14026940557) (lf 10469212167) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 8560262142083443769480) (lf 16846282987)) (node (node (lf 7895918115861830975622) (lf 116558702215196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996995749) (lf 14698569875) (lf 2007219)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 16846135515) (lf 141304224686273))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 16107995236) (lf 15503581351) (lf 15503581351)) (lf 1859779) (lf 59930430971941)) (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 1679437) (lf 132507057873069)) (node (node (lf 6789122479188201341064) (lf 13892943916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9002857885867424645268) (lf 9003002018649834406084) (lf 17114833147)) (node (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 68725718556749) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044936280432230564) (lf 8412670172896167502018) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 16912539772) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 981871590655615122) (lf 13893009460) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639129) (lf 999917328870719638) (lf 141304224768237)) (node (node (lf 123708011454621) (lf 1966275) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 139103053717661) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 15302516836) (lf 29140078338083) (lf 29140078338083)) (lf 9371810785588751483038) (lf 12986944728738600517712)) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 114912455614661) (lf 132506789388489)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 132506252353737) (lf 132507057856721)) (node (node (lf 121508719730837) (lf 1884342) (lf 121508719730837) (lf 121508719730837)) (lf 9224227823600260169882) (lf 119311307448473) (lf 1153061709118554302))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 15034138720) (lf 15369412773) (lf 15369412773)) (lf 7121298999747529801888) (lf 9445746397716005126304)) (node (node (lf 11879587985) (lf 12080021511) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 1253401) (lf 15436316700) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 1531274456747122708) (lf 1859795)) (node (node (lf 14966595743) (lf 17047175226) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 14967070875) (lf 1157564758318907584))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 16913318012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530236715013) (lf 1603340847951945764)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 5167947789) (lf 139104396091621)) (node (node (lf 7969822190145161576584) (lf 125355869110316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 9003002017000365523092) (lf 17114816747)) (node (node (lf 53330676293649) (lf 1695939) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472885) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 112709673787525) (lf 3457381) (lf 112709673787525) (lf 112709673787525)) (lf 1044936280432214152) (lf 8412670172895966150788) (lf 127008828350631)) (node (node (lf 117108525670547) (lf 94568200896536) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 909391) (lf 201218077605934)) (node (node (lf 85837127663781805736280076) (lf 125356405981236) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12953526425) (lf 53332287332377) (lf 141304224522429)) (node (node (lf 123708011454609) (lf 2080963) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405487) (lf 9298167940976811278492) (lf 3408153)))) (node (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 1966287) (lf 55528894275589) (lf 55528894275589)) (lf 35738356260897) (lf 12986944727638820388896)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 119311039013063) (lf 1925227)) (node (node (lf 118207768879251) (lf 12215091228) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 1008925627905540248) (lf 1148555359906676926))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 16913186940) (lf 125905692565637) (lf 125905692565637)) (lf 9445602264933327044768) (lf 15772459235)) (node (node (lf 1204243) (lf 12482723847) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 1794253) (lf 68726792478765)) (node (node (lf 10330573011789929414664) (lf 98967589650476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 134702859460773) (lf 121510599237843) (lf 16980549861)) (node (node (lf 12819095703) (lf 12885549120) (lf 12819095703) (lf 12819095703)) (lf 68723570745373) (lf 1810525) (lf 3195139))) (node (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416589991) (lf 17047715964) (lf 12416589991) (lf 12416589991)) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 46732801122323) (lf 15033491552) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 15906513101) (lf 139104396091565)) (node (node (lf 87421711769747) (lf 17047060524) (lf 87421711769747) (lf 87421711769747)) (lf 828762948696850582) (lf 122610110881943) (lf 16846119099)) (node (node (lf 106113677910169) (lf 1753283) (lf 106113677910169) (lf 106113677910169)) (lf 103915996946589) (lf 123709890928845) (lf 3195149))) (node (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (lf 58827831877675) (lf 7896134315035445444742) (lf 1044962122311188646)) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 1958095) (lf 140203907735783)) (node (node (lf 121506840682651) (lf 17047126068) (lf 121506840682651) (lf 121506840682651)) (lf 1414164371881812010) (lf 6510288969) (lf 9445872513899808129212)) (node (node (lf 1335331) (lf 123158724870216) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 1576312102422429726) (lf 3195163))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 17047289928) (lf 12013838499) (lf 12013838499)) (lf 105015911309471) (lf 140202833862815)) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 44535120437257) (lf 197919140249672)) (node (node (lf 117108525670533) (lf 13892780056) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 12396644407632502292496) (lf 8855513644349823500462)) (node (node (lf 121508719730843) (lf 13423263816) (lf 121508719730843) (lf 121508719730843)) (lf 105015911211163) (lf 119311441764553) (lf 141304358887615))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 14363033684) (lf 99517413499043) (lf 99517413499043)) (lf 1441187619047604256) (lf 123709890961617)) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (lf 103915728511147) (lf 8560262142083443769540) (lf 16846266603)) (node (node (lf 118209782145171) (lf 109961632350236) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136010772) (lf 14295916691) (lf 2056437)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 1558297154291458074) (lf 141304358904001))) (node (node (node (lf 188423) (lf 3408201) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 138553498501216) (lf 12282290339) (lf 12282290339)) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 10403094675) (lf 1597447) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 1925315) (lf 13429720636300764741676)) (node (node (lf 88520954912905) (lf 13087637548) (lf 88520954912905) (lf 88520954912905)) (lf 9002857885867424759956) (lf 119311307415701) (lf 16443416757)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 53332555767837) (lf 3293443))) (node (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (lf 11879620745) (lf 125908377247941) (lf 9003074083391570215076)) (node (node (lf 46732801155093) (lf 1966087) (lf 46732801155093) (lf 46732801155093)) (lf 1369121227842879504) (lf 15906611405) (lf 139104127393965)) (node (node (lf 120409073901723) (lf 13087703092) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 999917878962176150) (lf 208915598639164)) (node (node (lf 123705863938201) (lf 1884227) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 139103322218653) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 15033172047) (lf 15235113123) (lf 15235113123)) (lf 140200551833775) (lf 9371954918371161129118)) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 99135754527523827993837576) (lf 132506789404873)) (node (node (lf 7822122132367603810436) (lf 125354526933016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 121508719763613) (lf 1753270) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150620029082) (lf 119311441666201) (lf 140204578693311))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 16107864148) (lf 11611185285) (lf 11611185285)) (lf 106115691389105) (lf 9445746397716005191888)) (node (node (lf 10805715081) (lf 10470088732) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 7896026202252887867526) (lf 14362574876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103915996995733) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 10805829787) (lf 15436562490) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 14832853147) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 138553766936676) (lf 15503646887) (lf 15503646887)) (lf 1613893) (lf 57731139018789)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 5436448837) (lf 139104127639781)) (node (node (lf 7969714099905612644488) (lf 116559775957036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 8117540287063797563540) (lf 16980599019)) (node (node (lf 53330676293661) (lf 17047224384) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 68725718556701) (lf 3449251))) (node (node (node (lf 9887797112474236461060) (lf 3539297) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881714614408) (lf 7822338331541218279556) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 2080775) (lf 99516071190675) (lf 99516071190675)) (lf 12953460911) (lf 663631) (lf 9298240007368015970476)) (node (node (lf 981886983952629915) (lf 116560312827956) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953526453) (lf 1777753) (lf 141304224768221)) (node (node (lf 106113677861009) (lf 16912449603) (lf 106113677861009) (lf 106113677861009)) (lf 35738356244511) (lf 139103053652125) (lf 3227927)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 1884239) (lf 55528357404707) (lf 55528357404707)) (lf 9371810785588483047582) (lf 106389051217826615441096736)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 119310502125765) (lf 16175145189)) (node (node (lf 1252017190627065862) (lf 17046896664) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12550824099) (lf 123709085524113) (lf 141303419347153)) (node (node (lf 121508719730829) (lf 1966262) (lf 121508719730829) (lf 121508719730829)) (lf 1548349) (lf 123709622395033) (lf 1153061709118423230))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 15302574180) (lf 15369281669) (lf 15369281669)) (lf 9445602264933595545776) (lf 9445746397715736690848)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (lf 130304812884109) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 10330320810210796666888) (lf 16107405340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973625493) (lf 1531272257522401300) (lf 1859763)) (node (node (lf 10671579287) (lf 12885450816) (lf 10671579287) (lf 10671579287)) (lf 33538661785629) (lf 14698569883) (lf 1157563658807279808))) (node (node (node (lf 40133852274697) (lf 3178833) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 2080998) (lf 11879637157) (lf 11879637157)) (lf 97926090784102505085681668) (lf 1603338648727093284)) (node (node (lf 1220629) (lf 1753095) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 7315628109) (lf 132507057823949)) (node (node (lf 7969822190145161560200) (lf 15436447788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010591510958326464662) (lf 9003002018649834291348) (lf 17114816731)) (node (node (lf 88521357631641) (lf 14227767363) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 139103053766869) (lf 3178761))) (node (node (node (lf 95118293082253) (lf 3228009) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 1630279) (lf 131407143297191)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 1712335) (lf 132507192090855)) (node (node (lf 88521223397525) (lf 15436513332) (lf 88521223397525) (lf 88521223397525)) (lf 864792845495992472) (lf 5973385289) (lf 9445872513900345131228)) (node (node (lf 7084274890716363292816) (lf 13422420040) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 9298154428528259072156) (lf 3424537)))) (node (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 16912449615) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356162593) (lf 123710025212121)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307651620) (lf 119310502125705) (lf 7315742763)) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (lf 169328817643556) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939724) (lf 13087752250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311931) (lf 1008925627771322520) (lf 141304359002353))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 2080982) (lf 125906229436549) (lf 125906229436549)) (lf 9445602263833815416992) (lf 15369789603)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 1925325) (lf 68726792429645)) (node (node (lf 10330573015638421454856) (lf 12215222316) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 134702859460757) (lf 119311307530437) (lf 16980549845)) (node (node (lf 14966579351) (lf 13893107776) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 68725987057755) (lf 3227907))) (node (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (lf 11879637129) (lf 112713432342661) (lf 9003074085041039229124)) (node (node (lf 29139004497941) (lf 15301640199) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 14027432077) (lf 132507057627309)) (node (node (lf 102815008792731) (lf 12215287860) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 119311441649815) (lf 9372081034554964132026)) (node (node (lf 123705863954585) (lf 15033172035) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 139103322218709) (lf 3326221))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 99516071190661) (lf 10201096216) (lf 99516071190661) (lf 99516071190661)) (lf 132503030833297) (lf 1712209) (lf 132507192058031)) (node (node (lf 86322065875085) (lf 12483739706) (lf 86322065875085) (lf 86322065875085)) (lf 1414164371881811994) (lf 53332287234073) (lf 9335178535360133824700)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (lf 140200686117047) (lf 123710025195735) (lf 3326235))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 14227767375) (lf 15235063971) (lf 15235063971)) (lf 140200551866551) (lf 140202699612375)) (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 57729259970569) (lf 132506789404901)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 12282405043) (lf 123709085556937) (lf 9372026984762365821102)) (node (node (lf 103914654638229) (lf 1491023) (lf 103914654638229) (lf 103914654638229)) (lf 102816351084699) (lf 119311441764505) (lf 141304358756543))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 123159530176596) (lf 125905692565667) (lf 125905692565667)) (lf 1441187618913386528) (lf 123709890961569)) (node (node (lf 10805715085) (lf 10200743943) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 118209782210711) (lf 10469629980) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447603) (lf 14698602707) (lf 2007267)) (node (node (lf 4228112411) (lf 14362820666) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 14967087323) (lf 141304358772929))) (node (node (node (lf 319495) (lf 3490121) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 17047486560) (lf 15503515811) (lf 15503515811)) (lf 1630403) (lf 1876069)) (node (node (lf 12013707411) (lf 1105987) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 1925339) (lf 132507057873125)) (node (node (lf 101715631349909) (lf 109962706092076) (lf 101715631349909) (lf 101715631349909)) (lf 9002839869819446395028) (lf 121510330671253) (lf 1135041811574325428)) (node (node (lf 53330676293663) (lf 15436611648) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 13490069641) (lf 3440993) (lf 13490069641) (lf 13490069641)) (lf 15637880997) (lf 117111747289221) (lf 9003074085041038983332)) (node (node (lf 46732801187861) (lf 1966215) (lf 46732801187861) (lf 46732801187861)) (lf 11879702701) (lf 14832738445) (lf 9298240007368016167116)) (node (node (lf 120409073868947) (lf 109963242962996) (lf 120409073868947) (lf 120409073868947)) (lf 12953526455) (lf 972895731106496662) (lf 1711436585126035516)) (node (node (lf 106113677893777) (lf 1884355) (lf 106113677893777) (lf 106113677893777)) (lf 9298010295745849426076) (lf 139103053717709) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 15034081376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551833759) (lf 9371950412022486253726)) (node (node (lf 647215) (lf 3506553) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 99135754527527676485877768) (lf 16175145191)) (node (node (lf 7822230218758660702340) (lf 15436283928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550856883) (lf 123709085556881) (lf 132507192107185)) (node (node (lf 103914386137229) (lf 15033876576) (lf 103914386137229) (lf 103914386137229)) (lf 9224227824150619963546) (lf 123709622493385) (lf 140203773386943))) (node (node (node (lf 11074084997) (lf 3326271) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 138552693194836) (lf 15369347237) (lf 15369347237)) (lf 141300197744817) (lf 8302034753247350751392)) (node (node (lf 11879456905) (lf 11543085063) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 647245) (lf 15772442795)) (node (node (lf 7896026205551489900678) (lf 123155772080156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 99517816152213) (lf 1744981) (lf 2056403)) (node (node (lf 10805829783) (lf 16107651130) (lf 10805829783) (lf 10805829783)) (lf 35738221912093) (lf 14967070931) (lf 141303419248833))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 17047519332) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 59930162274341)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 6241755205) (lf 130307900350637)) (node (node (lf 7969822190145161576596) (lf 14362705964) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841255) (lf 9003002018649834406036) (lf 16980599003)) (node (node (lf 35736342700049) (lf 13423370312) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138605) (lf 123709890978005) (lf 3482023))) (node (node (node (lf 86321394720901) (lf 3391845) (lf 86321394720901) (lf 86321394720901)) (lf 1044936279761125512) (lf 8412634141899923931268) (lf 131407143526599)) (node (node (lf 117108257235091) (lf 2080903) (lf 117108257235091) (lf 117108257235091)) (lf 16174686383) (lf 647239) (lf 9298226494919463764140)) (node (node (lf 981886983952621714) (lf 14362771508) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703129) (lf 53332287332425) (lf 141304224768189)) (node (node (lf 123705863905425) (lf 16913031292) (lf 123705863905425) (lf 123705863905425)) (lf 1432179320012783646) (lf 9298167940976811344076) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1884367) (lf 55528894275619) (lf 55528894275619)) (lf 9371806279240076607646) (lf 12986944728738600517664)) (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (lf 26941055131661) (lf 128106595147973) (lf 15638241481)) (node (node (lf 87421443301523) (lf 94568469331996) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 132505178546321) (lf 141303419314385)) (node (node (lf 6936696433977169445004) (lf 16912924796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 1008925627905638600) (lf 9445881521099197104318))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 1884374) (lf 99517413499013) (lf 99517413499013)) (lf 9445602264933595545760) (lf 9445746396616225063072)) (node (node (lf 14027202705) (lf 1490951) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 1695949) (lf 68726792478821)) (node (node (lf 84628054144109948558278664) (lf 138548935098396) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 134702591025301) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 12819095707) (lf 13087801408) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 16846119067) (lf 3162371))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 16913399932) (lf 11208532105) (lf 11208532105)) (lf 97926681079912863791333380) (lf 1603340847750348836)) (node (node (lf 29138736029715) (lf 1753223) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 14027432133) (lf 132507057823917)) (node (node (lf 1269787) (lf 16107536428) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 119311441748167) (lf 17114816699)) (node (node (lf 106113677910173) (lf 14228676692) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 121510733455517) (lf 3211529))) (node (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (lf 32438747504683) (lf 1468216364241534982) (lf 1071984270166999238)) (node (node (lf 86321931657349) (lf 12215058456) (lf 86321931657349) (lf 86321931657349)) (lf 16174686381) (lf 1695943) (lf 140203907735787)) (node (node (lf 88521223397517) (lf 16107601972) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 48933972287513) (lf 9445872513900345131196)) (node (node (lf 8264866511433774596240) (lf 116561655005256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 9298167940976408625308) (lf 3490073)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 16913129596) (lf 11611185315) (lf 11611185315)) (lf 1441187619047702576) (lf 123710025212113)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651596) (lf 119311039013061) (lf 1630363545496281130)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (lf 169328817643540) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 8117414155484147122316) (lf 109963645616186) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504365) (lf 6376104027) (lf 141304359002337))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 15772475619)) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 1794255) (lf 68726792429613)) (node (node (lf 10330573015638421438472) (lf 102266124582956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 134702322458773) (lf 121510330785941) (lf 16980549813)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 68725718605909) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 3490139) (lf 110511187370117) (lf 110511187370117)) (lf 15637815463) (lf 125908377215173) (lf 9003074085041039229092)) (node (node (lf 46731190542357) (lf 15301927012) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 14832738501) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 118211661586583) (lf 2072701)) (node (node (lf 123708011454623) (lf 15033983072) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 123709890928797) (lf 3162383))) (node (node (node (lf 774704907479523460) (lf 3244399) (lf 774704907479523460) (lf 774704907479523460)) (lf 102816082665643) (lf 8486466157489704943750) (lf 1071983720075411622)) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (lf 12953460881) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 121506572230805) (lf 12886392896) (lf 121506572230805) (lf 121506572230805)) (lf 1414163272302936090) (lf 6510288921) (lf 9445872510601273245884)) (node (node (lf 1306066984232058915) (lf 15436677192) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200686117039) (lf 140202833862875) (lf 3522845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132252ec45f0a95 0x7252fc5d90bda 0x9341384a61898a 0x8c400e4a638d1e) (w 0x9344ff4a658442 0xf540f5843894cf 0x7a40ec809c94d3 0x1d4c3aa84c894d7)) (q (w 0xf241c282bc94db 0x1f7c449880e94df 0x1c6a407c09105ca 0x226c40b4a7185ee) (w 0x1f1a53ac88914e7 0x1c823e3c0090f92 0x206253bc5190606 0x8041294a798f9a))) (q (q (w 0x17d253dc27104e6 0x22144264a7d898e 0x29fe00484b50f7a 0x2a0604a80970821) (w 0x2a0e2e885e10991 0xf8a542c89b10ad 0x1322543c3fd080e 0x20ea544c5d50bce)) (q (w 0x220c439483b8fa6 0x1ef2546c81b1517 0x1f823dec0090f7e 0x2404887bb112a) (w 0x222c44688368f7f 0x1912548c421151f 0x2c43914a93840e 0x8cc34a830304e6)))) (q (q (q (w 0x2a5e1b68434952b 0xd1a54cc5190c65 0x226c44c4a9b8466 0x1d9454fc835153b) (w 0x1082551c4211543 0x7445514aa5953e 0xaf410182929547 0x1f4442e4aa78582)) (q (w 0x2aae53c889c9553 0x29ea556c6d70cbd 0x1004180809d00c6 0x7cc04e4a7b86e6) (w 0x8241294aaf83be 0xedc10c831c9563 0x2ad603a80b89567 0x1f9a55bc5c90c2d))) (q (q (w 0xb023e4c0910f92 0x41c1a447e780ea 0x2aee0ae838c9573 0x15c3ef88930fa9) (w 0x14c09e47d58122 0x2afe0f7809c957b 0x2072560c5cd0ec9 0x19342984ac39552)) (q (w 0x1f3440c8859063a 0x1d8a562c765113a 0x226c3f94ac78d6a 0x14842b14ac9902e) (w 0x2b363e9881e9597 0x2b3e2f185d30991 0x72568c5210ac9 0x1a2c33c4ad38626))))) (q (q (q (q (w 0x22344454ad58c72 0xd1407a8a6495af 0x73430b4ad98686 0x3d41a24adb8b8a) (w 0x14842b34add861a 0x2b8644d886495bf 0x2b9630b8ae39132 0x20e4434c86b10d1)) (q (w 0x109a574c61715cf 0x17742a74aeb953e 0x2bbe2f5877895db 0x1ddc3bc86d11511) (w 0x2bce2ef854e95e3 0xd5c1ad81bb0255 0x1f8444a884a95eb 0x5aa57bc091096a))) (q (q (w 0x190c39c4af98372 0x2bf6180872095f7 0x1a5c1b8823304dd 0x1cfc3a28a2e95ff) (w 0x16540f881529603 0x267445e801c9607 0x21c64468870960b 0x272583c52501a5)) (q (w 0x72584c8d31412 0x2a1444449d793ae 0x164c07781509617 0x2c3e5398834961b) (w 0x2c464a0830112ad 0x2c4417982f71391 0x8ac1b682689623 0x2b8442b4b1385e6)))) (q (q (q (w 0xc34076834495c3 0x2c5e07a8b06962b 0x1fae3f588950ff5 0x10923fdc4790cf5) (w 0x1ebc3914b19951e 0x2c6e36b82fb0a26 0x1ddc3bf874d1511 0x2bc639e8af0963b)) (q (w 0x12ac25484d708e5 0x2c86291854e963f 0xd0a591c6db0eed 0xfdc1c64b258616) (w 0x2ca61108342964f 0x9cc1388201047d 0x21be44d886e9657 0x1ffa596c2ed0139))) (q (q (w 0x92413847ff8fa6 0x6c404e4b2f85da 0x2282599c2cd1663 0xfe41ae4b3590d6) (w 0x220c42d4b378492 0xfd404e4b3990e6 0x2cf654686549677 0x2cfe22284470951)) (q (w 0xff43c94b41803a 0x914188835a9687 0x1d0422f8662968b 0x220e441889e968f) (w 0x1e6a44fc74b15e1 0x2a3c2134af18cea 0x2d2623c8566951f 0x1e4a1c9c7570725)))))) (q (q (q (q (q (w 0x1d2c3ba4b4b8df6 0x1cfc1ee8342969b 0x2d46126826e969f 0x2d4e27084df0ee9) (w 0x2d5611582f704e5 0x18b431b81b303e9 0xbdc36d872296af 0x2d6e369865e96b3)) (q (w 0x2c725aec6390cb9 0xb4c04e4b5f87ae 0xc5c18a801c96c3 0xea41d6895896c7) (w 0x2d9e177827096cb 0x14d25b4c3ad1225 0x92404e4b6b9586 0x2dbe122835a96db))) (q (q (w 0x9ca5b8c3f106b1 0x2725b9c2710402 0x24fa5bac3ff0802 0x227a5bbc3a9072e) (w 0x24dc49c89170f3e 0xf643bc489f925e 0x13225bdc5eb16f3 0x2dfe3a68b7d8e9e)) (q (w 0xd625c0c7330a9d 0xf343bc4b83880e 0x2e1e173809c970b 0xe341c881b116c1) (w 0x2cee1f98b3a96c3 0x2e263a8875714b5 0x153a5c5c1630991 0x2e362f5873d0a42)))) (q (q (q (w 0x15925c7c2830721 0x87c1344b918e5e 0x2e560ae809c9727 0x1e52569c31115a5) (w 0x2e663cf8b978c02 0x2e6e204840b0139 0x2e764be839f1279 0x20d43e588570a69)) (q (w 0xec44a84b9f884e 0xe644d84ba1948a 0x2e96157819c9747 0xe325d3c4030715) (w 0x212c25a4ba98786 0x2eae31e865e9097 0x19725d6c4790ad5 0x9fc5ca4baf88be))) (q (q (w 0x2e9e13f8ba6972b 0x2ec60ae84050719 0x1dfa5d9cba7013a 0x2e4a3bdc77b0e4a) (w 0x223442c4bb585e6 0x270a5dcc89d176f 0x1c825ddc1e303ca 0xc725dec6ff05de)) (q (w 0x2f0632a8bbf951a 0x2f0e3a48683149d 0xdac01580a500d5 0x272015c26b04da) (w 0x1ccc33d40a583aa 0x2df25e2c4791692 0x1dec3bc86c90db2 0x2f1e0db816896fb))))) (q (q (q (q (w 0x1d8a5e4c88d1139 0x1a4423d4bcb9556 0xe5c18e4bcd88fe 0x2f460908b48979f) (w 0x246c49589250a42 0x15c42bd8933125a 0x23c25e9c7490ada 0x2f4e5e987490afe)) (q (w 0x1ee63dc88490969 0x2f5605982cf0139 0x249449584791595 0x2f5e2b685810af2) (w 0x11e449585751249 0x4842b285690a42 0x2f5e2b68bd711e2 0x10ea5ecc5170139))) (q (q (w 0xbc404e4bdb86e6 0x11642a54bdd860a 0x18045eb874897bf 0x246c49689331272) (w 0x2d2e3a58b4a97af 0x2f4e5eb8bd3125d 0x1e4a5ebca8917bd 0x93433c4bdf8e5a)) (q (w 0x246c5f1c6fb17c3 0x24c449986391272 0x2f965e986810d06 0x2f9e23c824d0cf9) (w 0x24cc496891b0df6 0x12a25f4c6811272 0x15425f5c05f08c2 0x2fa44924bed81fe)))) (q (q (q (w 0x19ea5e9cbd317ca 0x2fa623c8be5849a 0x19725e9cbd31269 0x2725f7c6c70c76) (w 0x148c2a54bf185de 0x2fd6108831c97e7 0x17f45fbc5270ac5 0x1bd431f867697f3)) (q (w 0xfdc117828c97f7 0x1acc32f82470496 0x1c0436686790f26 0x2ff639d874b0c72) (w 0x10045ffc6050f31 0x300637d872117ba 0x11ea601c11f0ac9 0x29b433b87910c02))) (q (q (w 0x11a43314c058df6 0x1322603c741046a 0x152c3a6874f08ca 0x117c34486629813) (w 0xf4c3bc4c0b8c72 0x303e2918552981b 0x72604c72f1811 0x272113c23b044e)) (q (w 0x8d41374c118166 0x1f94440882c9827 0xd0a60ac09107de 0x2f6a60bc3bd0612) (w 0x13225edc1ed05fe 0xc7260cc4e50d4e 0xfc41c64c1b876e 0x17546074c1d861e))))))) (q (q (q (q (q (q (w 0x307e53a831c981f 0x2bac3b14c2197a6 0x6d40b54c2383a2 0x30961c583890eb6) (w 0xd061a0872b0695 0xc7a1a5c68b04d5 0x1a2433d4c2794ea 0x2a0a614c63908f2)) (q (w 0x2a0e3bf87770e9a 0xd6a615c5810e91 0x15ec3a44c2d8242 0x2afe0ee8abe985f) (w 0x198c270803108d9 0x301c11a826f0cbe 0xf2c14382be9863 0xb34057809c9867))) (q (q (w 0x2996532826f04d6 0x1fda231c4630cc5 0x4e44478c3590d6 0x6d40b74c378e92) (w 0xb4410482929873 0x11642c2854a9877 0xb0261ec72f0e4a 0x1f0c4274c3f80fa)) (q (w 0x1ea452c47c3896a 0x309c3a4484f948e 0x31061228356984f 0x310e52a8bd11331) (w 0x311622e803309d5 0x1d34397872517ad 0x1d2c4f98a2316fe 0x297c372877e97af)))) (q (q (q (w 0xe841cf893912b6 0xe7e51189f3072a 0x1c8a623c1190039 0x1b6452c4c498602) (w 0x27cc5118b7f1897 0x9d41bf4c4d8e96 0x1f40cf82bf02ae 0x24546218a04989f)) (q (w 0x310e2b685790aea 0x14242c484790949 0x1a045e18a0514b2 0x314436f865c98a3) (w 0x14d42e2844d148e 0x1f44444885d0a66 0x205c40e86810f96 0x1cb4392831f184e))) (q (q (w 0xe844f98a2316fe 0x310c07387511366 0x1d2c52a872f147a 0x310e3a5897b1272) (w 0x113c10c8bbf0ca1 0x1b941cf8a4f12b6 0x1c9435a876b0dbe 0x27cc5118b7f0e9a)) (q (w 0x2efe3a8874b1366 0xf6452c87ab16f9 0x1d345118a5f0e4a 0x1d22628c74b13e6) (w 0x205c629c7cb1112 0x1c9432f8211179e 0x1d2c3a889b30e5a 0x2cf659e8bce98ab))))) (q (q (q (q (w 0x19e438882e70e0d 0x1f4126877f0582 0x84410c895b07c2 0x3154527844f167a) (w 0x26cc3968725177e 0x288c52f8b7f0ea2 0x15d43a589f30e9a 0x315e072853498ab)) (q (w 0x1f441b5885d122a 0x2f3c092881d06b6 0x8d4108844d003a 0x197c32e824d0446) (w 0x31543418a4f0dbe 0x23bc398872d0e4a 0x288c5bf87511366 0x15d43a58a3d13e6))) (q (q (w 0x315603e81a08fa3 0x309c53580d50341 0x1dfc16087b305ce 0x256c1f0807d0d1e) (w 0x113c59e82110432 0x1a045df868b149e 0x31444e683970fa2 0x2dfc47787251332)) (q (w 0x288c52f87511366 0x28142ba89f30e9a 0xf8462747d18e96 0x313e345865e977f) (w 0x25ea628c2110641 0x29543a58c430fa2 0x70c0ce47d18e96 0x2fa44cc4c4382ae)))) (q (q (q (w 0x29525f4c72d14aa 0x1d2c51e8be90d22 0xbcc16047d18fa2 0x84410c895b00fa) (w 0x3166090835897d3 0x1dfe52f83d90efd 0x4e252fc0c91871 0x24e261cc57303a2)) (q (w 0x159a5dfc95b177e 0x1a3c52c4c5b8242 0x108262ec74b14aa 0xd8c4cc4c5f8392) (w 0x213642684b498c3 0xd5c092812714c9 0x266451e824d06b6 0x288c477873114aa))) (q (q (w 0x31743e8874b13e6 0x31761cd8c5e94cb 0x1f443a58c6114c9 0x2996092835a8fa3) (w 0x318e32a8b390a69 0x197a632c69514b1 0x8e41a44c678d0e 0x8cc1b6834298d3)) (q (w 0x31b63d58a5898d7 0x1ea45414c6f939a 0x2a3e54787489507 0x9341ab4c71839a) (w 0x474166841298e7 0x1cc4122835b06ae 0xa4263ac7510e96 0x91c52a42c98592)))))) (q (q (q (q (q (w 0x1f3441b8c5c98ef 0x1b9461f4c798fea 0x31f65be8a5898f7 0x24442a88930fbd) (w 0xd5c4cc45038a06 0x152a3efc73107d2 0x164463fc63709ae 0x154a640c72f0e4a)) (q (w 0x1cbc392854b0292 0x1cbc3928c7e8293 0x2734625877e98ff 0x27cc0e581d11272) (w 0x1b6432e4c4b9446 0x1a043418a59149e 0x288c5bf872d0e4a 0x28f2641c74b13e6))) (q (q (w 0x321e5238c858b06 0x152c0a489151896 0x2a245bf872f0e4a 0x1d344f987d11462) (w 0x2662644c74b1446 0x312c48a8c8b86d6 0x2a242a28637148e 0x27cc51184d70386)) (q (w 0x322e3a58c8a9897 0x3741088219177d 0x205c411831f063a 0x27340e88a469047) (w 0x266451e83670b06 0x312c2a78c8b122a 0x1c943a68a890e5e 0x2dfc3e88a311912)))) (q (q (q (w 0x2efe3a589f31446 0x6dc0d080c502dd 0xf6421b84e9033a 0x74449c89cd0efe) (w 0x70c51189f30396 0x70c6428c7e89d3 0x2a245df84e9148e 0x288c5bf87d11462)) (q (w 0x1d343a7875113e6 0x293a274c74b0e4a 0x2dfc3418c8308ca 0x1f4451889f31446) (w 0x161c51e477f8e96 0x1c9407d8c4b8a9e 0x2a2427489150e5e 0x288c3e88a310e9a))) (q (q (w 0x3122641c74b13e6 0x312652a8a590d1e 0x288c544872f1895 0x2454392874d13e6) (w 0x1d2c3e88a3109d2 0x138426b8c489913 0x1cc40a18b6e9893 0x27cc07f80ef003a)) (q (w 0x31242a54c8b91de 0x273439789991916 0x1c946418939039a 0x32045238bbf1912) (w 0x2a240e184e9122a 0x2dfc3e88a310e9a 0x13a63a589f31446 0x1f44518859317ad))))) (q (q (q (q (w 0x4041a24bbf8e96 0x2a240808c4a9893 0x1cbc511874d13e6 0x1d2c3e88a310e4a) (w 0xd6463b8c469897 0xfa44cc836b06ae 0x222c3e688370842 0x154c2b684670e92)) (q (w 0x1cc439787250a9e 0x1f7a623c8ef13e6 0x51c55f84210486 0x291c3e58c81106a) (w 0xc7c00e857b102e 0x35407f80ef184e 0x288c47789f3188e 0x1f445188a890efe))) (q (q (w 0xe7c5df8a0509d2 0x288c5bf8c4b12f6 0x1d343a889b313e6 0x152a0a3c7250e96) (w 0x195451e844d0b0e 0xc7440d87cf10e6 0x2d7a121c72f0e4a 0x322c2a94b5f8dca)) (q (w 0x311e39787250a96 0x25ec1cf82190485 0x1dfc3a889b31896 0x2efc502874d1512) (w 0x51c4e68b5f12b6 0x288c5bf87d11462 0x51e3a5872513e6 0x11940a48c471331)))) (q (q (q (w 0x2a245bf8147149e 0x1d344f987d11462 0x19720a3c74b1446 0x1c9436f846518ca) (w 0x1f445188b7f0e5a 0x5263a58a2313e6 0x288c5bf839f184d 0x26cc392874d13e6)) (q (w 0x51c48a857f0ea2 0xc041f142438e96 0x13ac5ac8723031e 0x281436c8b7d0a12) (w 0x90c340868314b2 0x1cbc392855301aa 0x28c45448b7f0ea2 0x288c3a689f30fa2))) (q (q (w 0xc6c3a58149149e 0x1f2c4448bc2831f 0x1dfc12180d51046 0x63c22c84e1140a) (w 0x1d444d98725073e 0x1f445188a8916fe 0x15fc511874d13e6 0x5245278147122a)) (q (w 0xb643ef418f8e96 0x1a3c63084210e12 0x1f34391871f106e 0x2f0c16f888b14b2) (w 0xf7c4e6893918e2 0x281458e839507a6 0x1c9422c84e109ae 0x27cc5118b7f0e9a)))))))) (q (q (q (q (q (q (q (w 0x15fc27487d11462 0x25ec0a48147122a 0x1082121c74b031e 0x1f3463b88370fbe) (w 0xccc4e687491116 0x15fc274839507a6 0x3d400e8147122a 0x1c9412185530212)) (q (w 0x1cbc511874d1512 0x1f44518818f12f6 0x31f43a588ef13e6 0x1f445188a890e4a) (w 0x1d2c511874d13e6 0x1c8c181807e8487 0xf742a984eb188a 0x2df422c850907be))) (q (q (w 0x1a0c52c8a050db2 0x63c4bd82430d02 0x1cbc3928149149e 0x1f445188a8916fe) (w 0x1d2c511874d13e6 0x63e3f0809080ff 0x321a121c7d30ff1 0x1d2c3e88a3100fe)) (q (w 0x83c335870889d3 0x7414887230e3e 0x3d419c80970166 0x153c63f8b5708ce) (w 0xf7c1ee84e90a96 0x1b642868a8307a6 0x1cbc396872514b2 0x2dfc47787510e62)))) (q (q (q (w 0x27cc3e88a311512 0x291c0a38a230e9a 0x2d6219cc74b00fe 0x86452c895b0d1e) (w 0x206c3e788730caa 0x26cc1cf877f063e 0x1134502897b0ea2 0x6cc307856708fa)) (q (w 0x30c3a784d70c5a 0xce42a584670216 0x1fc5238c7f030e 0x2c745bf874d1512) (w 0x1cbc0a38725189a 0x13a45eb8a2313e6 0x23bc3e88a3101aa 0x32142a741478e96))) (q (q (w 0x2a243978725028e 0x1d344f987d11462 0x1d2c03f8a471446 0x293c6428c08828f) (w 0x1c9403f8a47028e 0x27cc3e88a311512 0x1fe3a58a230e9a 0x3cc49c83a1184d)) (q (w 0x30f451e414781aa 0x2dfc613877f140a 0x27cc3e88a311512 0xce63a58a230e9a) (w 0x27cc544854b0ada 0x28c43978a230e9a 0xe7e392874b0fa2 0x1fc1cf839718dd))))) (q (q (q (q (w 0x1d2c3a889b301aa 0x31d4160895a873f 0x26641b582110432 0x291c3d689cd167a) (w 0x741d083390af6 0x23bc07d80ef1272 0x35403f876f0ed6 0x52452787511366)) (q (w 0x1dfc2718467089a 0x2dfc1cf8459140a 0x1f4451889f31446 0x2fa419043398e96) (w 0xe5c3e589cd102e 0x51c61388890216 0xce448a85811856 0x35403f876f0ed6))) (q (q (w 0x52452787511366 0x1164502877f08ce 0x288c5bf897b073e 0x1d2c3e88a3113e6) (w 0x1fc3b78ad8828f 0x1f445188731028e 0x1d2c4f988ef0e4a 0x1fd20a3c14718c2)) (q (w 0x2cd43fb4339911a 0x19444418872873f 0x183e1228af489d3 0xc7a335cbb90a65) (w 0x1d0c635477f8746 0x1f362e185328f97 0xd0a3e7c0690951 0x3ac00e47d3878a)))) (q (q (q (w 0x9aa3f0c0f70fbf 0x21ac340881d18a2 0x44c09c87f7186e 0x9a23fac249166e) (w 0x1ca42aa47f78422 0x39409f454d8a9a 0x1fe61e883408aab 0x1d8a40bc3e906bd)) (q (w 0xe8c3b24823873a 0x220e3ac8c1c90e7 0x1d92541cbb90ec9 0x1845024a89873a) (w 0xd6416b8b3095b3 0x14042474af586b6 0x2c762ea85b8891f 0x2cc629085850a9d))) (q (q (w 0x1df259ac397063d 0x2b2418f4b578d6a 0xf0c1a44ac9827e 0x1a843904b5f8612) (w 0x15cc0728ac896fb 0x214e42984b496ff 0x27325dcc0dd1591 0xdb41a04bbf875a)) (q (w 0x2fa62e4876497af 0x154c2a685210b35 0x311656185329813 0x5140354c47863e) (w 0x10d20a2c0ad005a 0xd9c59b4c4b85e6 0x31363208738966f 0x4c2630c6fb0ced)))))) (q (q (q (q (q (w 0x4c60a981550186 0x39c3b48aab0645 0x22144204c658772 0x224c3db80089083) (w 0x1d40f081a08f6f 0x2f963938be498d7 0x9c2637c3a30645 0x784031814b06a6)) (q (w 0x103c206809d0606 0x31de033827098eb 0x1bf433c4c7d8606 0x83a63fc7270496) (w 0xa0c15b4c818506 0x8d432f4c83843e 0x1ab41474c858e76 0x44c2fc8564990f))) (q (q (w 0x322e5e487649913 0x323e18f8c8d9032 0x15e42dd80e51889 0x32461db80e5063e) (w 0x3182649c8bd0139 0x1442b54c958c72 0x1846094c97809a 0x2b4c090847b1827)) (q (w 0x18e41ab835d0cf6 0x290a64cc68b049a 0x169c3054c9b8f4a 0x1cc4090811d0f2a) (w 0x52a64ec35706ba 0xc3c12e83e70326 0x76c1ac843b086e 0x3274124809d023a)))) (q (q (q (w 0x32761b983fd17b6 0x17c62fb84bb0be1 0xa5418d8c9d131d 0x1d7c64d8a0f11b6) (w 0x283e349865c8bef 0x1c7c34984d90a39 0x326e04e86ff0e36 0x32444e185f71215)) (q (w 0x3236646831c8bef 0x2dcc08d82350039 0xbfc031814b04e6 0x92c3818678993f) (w 0x328e26385ee9943 0x17ba652c4e50dda 0x292a653c4b90986 0xedc6464ca98d7e))) (q (q (w 0x314c44c4cab8b76 0x32b610c8a4a98a7 0x199e33387270cc1 0x1d92445cc8b1115) (w 0x97c2194c8b98a6 0x26bc18783c106ae 0x97e3408c5310e6 0x1c1416782d904d5)) (q (w 0x169c3cd88e71932 0x17bc26384bf0eaa 0xff412f866709be 0x844656899506d2) (w 0x15c42f881e31956 0x329465385bb0bee 0x24443af852f052a 0x323212fc9c91922))))) (q (q (q (q (w 0xedc4e282cf8432 0x32961db82ce8bef 0x237c5098c9d1321 0x16ec14a831b194a) (w 0x243264ec75f0f4a 0xedc2fb8c9d059e 0xb3e12f85bb1922 0x17bc53685a70f2d)) (q (w 0x326c1ff86ff0daa 0x22a44828301013a 0x17c40f381d703c6 0x23da2fbc7a5194e) (w 0x23da3cbc43b06ce 0x1e94180879707fa 0x13ec27a87208f2f 0x2e424d847a9937))) (q (q (w 0x18c31c8c6102aa 0xffc04e8a7b193e 0xdcc21d840107fa 0x1e9418086951936) (w 0x134025814a94f7 0x64c0ca8a7b193b 0x1e941b98301087a 0x17c42fb879714f7)) (q (w 0x17de3af852f194e 0x97456980f70295 0x103c08e835d06b2 0xdac18182ef013a) (w 0x26f464c89c68f2f 0x7264cc36b1182 0x3dc075806316e6 0x10342078c75013a)))) (q (q (q (w 0x1a5446089bd1932 0x2943cb4c7586d6 0x26f463a830305de 0x17dc47d897f1182) (w 0x17c4653825f059e 0x296648852f0ebe 0x327212fc4bd14f9 0x10041f3809d0326)) (q (w 0x10ec21e83f707fe 0x2dd43ca42cf86e6 0x23fc45485f794da 0x18a4286861f059e) (w 0x1d7c18d84f50a32 0x2e23cbc3010f46 0x29ec3774a7d80c6 0x13ec26089d30e3e))) (q (q (w 0x178c0ca8a7d059e 0x10ec21e83f707ce 0x1e5c47b81f106e6 0xc6c3d1897f0602) (w 0x29464882950ebe 0x29f450d82ce8983 0x10f41fb83e7032a 0xc6c0f883730876)) (q (w 0x12c0a947978ebe 0x181404e89d3809a 0x1e5253dc63509f2 0x132263ac3e70eae) (w 0x1e643808c9993d6 0x1c143558794993b 0x31d42f185d3193a 0xc6c5ba84370f32))))))) (q (q (q (q (q (q (w 0x239c50d82950ebe 0xbfc1768a7b0c3a 0x27240f883730f2e 0x244426080a5052a) (w 0x2723cbc4c11922 0x1a4581804d023e 0x13d4167851f05da 0xb3e1b984d90c52)) (q (w 0x5541fb819307cd 0xbfc0318bdb087a 0x18943148373059e 0x5540c98c74859f) (w 0x147c5ba8069086e 0x147e1b984d909ea 0x147c04a80630261 0x27241b989d306e6))) (q (q (w 0xb3c14a875f0636 0x18a414a875f0636 0x24444e4861f0c4a 0x13040528c910f2e) (w 0xb3e3d389c88263 0x4c605284c10262 0x18d2167c7a3059d 0x103c04e44c18a2a)) (q (w 0x1cdc1ad451f881a 0x48412686258aca 0x27044e3858b0c02 0x934382462986d6) (w 0x13ec39886ab06ae 0x29ea3cbc7990f2a 0xbb43cb861f0c3a 0xff45ed843b0602)))) (q (q (q (w 0x18761b5862903e2 0x10ec314c2ff1659 0x10da4e9c6230c0a 0x178c12483e7155e) (w 0x1cc43ab8a6d06ae 0xff41b389d30f2a 0x23fc47d88a9120a 0xc6c09882cf0c3a)) (q (w 0x29464882950ebe 0x111422384a4814b 0x18145ee871e8263 0x3012167c7a70c3e) (w 0x111c27b8c010a1a 0x18e433c8c61009e 0x187637d87a70d0e 0x18d426c85150bed))) (q (q (w 0x2722fbc7a70c02 0x12924e9c3fb07f2 0x158a536c4df09b2 0xd6a53dc5a90b4e) (w 0x29452c4b0395a6 0x78c0f885f0965b 0xf9e1f883e69803 0x1c8c27286a10991)) (q (w 0x1745814c758e42 0x28f41268a630242 0x2c0e47789f314aa 0xd641ab811d16d9) (w 0xda41808b0296db 0x2cb44e689151332 0x1982052cc91014a 0x1592330c22f0c72))))) (q (q (q (q (w 0x2d8c1c84b038236 0x1322596c0790306 0x11e42b14c918eb2 0x16245c88794993b) (w 0x14c2554b918c02 0x32961b9843c993f 0x2abc5ba86ff0f31 0x17da655c62303e6)) (q (w 0x1b2c38f45f78b12 0x19c05c4cad8dee 0xbec34c8c9a995f 0x32ac2fb898c9963) (w 0x1ebc65889831172 0x32ce37d87208bef 0x2b3c48e4cb58d1a 0xfdc21c499d933a))) (q (q (w 0x24f265cc3bf196f 0x32ee4ad85f78bee 0x105c3388b630e71 0x9b426185a90b56) (w 0xacc03885f50872 0x1c2405c8075056a 0x25c04a81f300ce 0x12b265ec4e50126)) (q (w 0x267265fc13108e6 0x8446478c650746 0x19d439c826d16c6 0x11fc2d485ab0cde) (w 0x16ec223805118ea 0x330639186b50e42 0x23c2239c44508e5 0x330456780e701ca)))) (q (q (q (w 0x165423984a7088e 0xc6c3a38cbf0b12 0x1c8c272852f0ebe 0x70265fc5130d32) (w 0x162418c812d1676 0x27433886350e72 0xb641b98709155e 0x16a42d585ad0b4e)) (q (w 0x8b463a826d04e6 0x34005800f0022 0x1d1c3658cbd197e 0x1a6439187211636) (w 0x144c17d831b1962 0x4b63af852f0f5e 0xe8c21c8b3b1339 0x189c64783950772))) (q (q (w 0xe3c4ce42d98b76 0x323c1ca83b90746 0x18d455782db05aa 0x31d42d585ad0b4e) (w 0x1c842dd82d90262 0x23c216cc5130f5e 0x39c07288ff159e 0x4b4025806905b2)) (q (w 0x1c843a386cb197a 0x144c34c8b1b0e46 0x14bc3d78cb105f6 0x17d2096c31b0ebe) (w 0xb6605c84e700ea 0x1c7a098c13118e9 0x4b465d45a98dba 0x1d40cb412d8bee)))))) (q (q (q (q (q (w 0x189e28b8ab48bef 0x19c625b84bf0bdd 0x1c262d585ad0719 0x1c240cb807916c5) (w 0x2e5415e47478b5a 0x17bc2738197133b 0x19c465385f10e8e 0x2ad65e4887289cf)) (q (w 0x17ba58dc5711465 0x1d1c2738bc989ca 0x242a273cca70be2 0x26623a3c5710af2) (w 0x79c3134c7596ea 0x22e463a462785f6 0xb0435a87609963 0xe3c39883889977))) (q (q (w 0x75c04e827f071f 0xf5433884e702f6 0x2f7c63044e78be2 0x1e9423c8bdf8df6) (w 0x32f64c689991326 0x1ad41604cbf8d32 0x189c6588cbe9983 0x1d7c29786710be2)) (q (w 0x24f40338627825a 0x1d7c297867118ea 0x4b449e86270096 0x1a44558412d997e) (w 0x87c5b98bb5056e 0x22043f2462786e6 0x2ac61b984328fcb 0xa0c15387e1032d)))) (q (q (q (w 0x1f8604e815d071e 0x2944bf812d1329 0x12dc25f85f4825b 0x12fe23c8568896f) (w 0x207c5e980e70efd 0x228c44d883d1112 0x323a2fac8731132 0x32c61dc8b7381ce)) (q (w 0x43a65fc7010f25 0x2b3c0cb80190022 0x5741c78287054e 0xf540f5809d1676) (w 0x27ea153c2f905d2 0x65a661c5750ae2 0x9cc537822d0fbe 0x29f464187170e2a))) (q (q (w 0x2cec3d8807500c6 0xbcc219843d07ee 0x329c600837307aa 0x22e429785f10ce2) (w 0x1e9437d871a8e2f 0x1ad44ca8b110fbf 0x22843a487610d02 0x217444d886b1112)) (q (w 0x1b5c4ca485790ae 0x314c3408cc58cce 0xe8c4398c8d0422 0x23dc4c8871712fa) (w 0x14c4072844d089e 0x16ec3af88570f9a 0x26644bf8cc3014a 0x264c4c7812d130a))))) (q (q (q (q (w 0x79c0c484e68e2f 0xc54643879289cf 0x2f740ae838f071a 0xfdc1e082f10f4a) (w 0x1c5c49e48578eae 0xf245964717814a 0x2b3c1438759057a 0xbe459d87e0965b)) (q (w 0x1b2c4ca42e985d2 0x260c56788b9165a 0xefc17447e19312 0x262445c89830fc2) (w 0x32c448d42e9877e 0x14bc60085bb05d2 0x18fc60242e98ebe 0x1a044c987a7132a))) (q (q (w 0x22e44c187491332 0x2b3c4c285751312 0x30164c489830bc6 0x11343408cc51321) (w 0x14e41088c530c9a 0x301448d80e70646 0x2234444881f10b2 0x228c44e889b107a)) (q (w 0x25f41d188731132 0x25fc4c2857505d2 0x4b638b812d0b76 0x246c4be82a70fc1) (w 0x323c1ca83b90746 0x22e44c488f701ca 0x14bc18d812d12fe 0x32b2096c7170b76)))) (q (q (q (w 0x5ac1c642a78a32 0xee41d1891c85d3 0xf0442b8cb68647 0xc1428c871e8c9b) (w 0xb3e167879916ea 0x4b6052812d1279 0x7426c802f05b1 0x5ec0af85ef0582)) (q (w 0xbf403a82831832 0x2ecc1c5838d0e12 0xc3c1e48757080e 0x199a16cc671194e) (w 0x271422686d78dae 0x8443408ac50a62 0xe8c2b88c8d0e92 0x216444c889b1112))) (q (q (w 0x1c5e439889d111a 0x4b42dd82d91336 0x270c460875f0a5e 0x7216cc9cd1392) (w 0x311419047e18506 0x21661b3843290af 0x14bc1ea83f109ce 0x215a273c2f30ebe)) (q (w 0x22a4108889981ca 0x15c417d8369187e 0x13c46d88e706aa 0x17bc27284e7009a) (w 0x1d7c18783f10e12 0x139e1ea85bb0a5e 0xb0415b85ad1831 0x323406a8211032e))))))))) (q (q (q (q (q (q (q (q (w 0x1d44d983a3191e 0x16ec1fe89d303ce 0x1d7c2978671194e 0x3943fa470987aa) (w 0x70c1b389150feb 0xd9c3fa8910958b 0x1fd43d28ac48feb 0x30040f381d7013a)) (q (w 0xd9c21984350386 0x1fd61ea852f0ebe 0x136626c84e50e3d 0x14bc33887090fe9) (w 0x274a384c4e70ebe 0xda4219815300ca 0x1d1c66181211776 0x1c242b685711636))) (q (q (w 0xf543af852f0ce2 0x19f2338c12d05b2 0x238c34087098df6 0x15c443988ef18a6) (w 0x14446d88bd11ce 0xbcc33847f5809e 0x4b42dd84e70fea 0xa9c28f42d985b2)) (q (w 0x23044e682a78f46 0x27244de89b7159e 0x1c7a273c2d9025a 0x4740e086210c3e) (w 0x60c14086ad013a 0xb0415c81e500ea 0xc74072821111f6 0x2cb44cd83a30efe)))) (q (q (q (w 0x26dc56786cb1182 0x1bdc3c94183937a 0x266c55a88188383 0x23042dd8b2d0306) (w 0x26f44db8acf0d96 0x19c63d187928307 0xaec35686b1139a 0x20f440f831d0422)) (q (w 0x6544cd88731146 0x1b2c0c183950792 0x26dc567812d0b76 0x60e27382d9137a) (w 0x139e3ac82870715 0xf2427347f5861e 0x60c4e448bd861e 0x60c0528b108307))) (q (q (w 0x2ad63d78a588307 0xf541fe8367087a 0xf540f5885903d6 0x2b3e4d18c92958b) (w 0xc3c026804f06a9 0x15a2567cacf013a 0xbcc5624b1b8242 0x60e09682d90306)) (q (w 0x1d9216cc4071399 0x32c448f4ac58cd6 0x26ca596c1830b76 0xff42dd8c058bea) (w 0x1cc41ac4c1987e2 0x30146558795009a 0x10d421d83bf0c46 0x12dc2f885bb0f5e))))) (q (q (q (q (w 0x12de60c875f0a5e 0x3116219862b0869 0x924629c73106ad 0x10ec31187970f2a) (w 0x31141df8c050f4e 0x17c42dd8367096e 0x12de60c875f0a5e 0x3016026804f06bd)) (q (w 0x1e5244cc5791131 0x1e5260cc5ab0b4e 0x49c1ac4c458e62 0x324e2bc8908991b) (w 0x60c59682f3096d 0xff44ad4183825a 0x9745698354896f 0x27408e814b00ba))) (q (q (w 0x30041b482ff05da 0x22c44a5875f0a5e 0x10ec21b8193128a 0x14bc3af8c0106d2) (w 0xe546474193896e 0xd9c21a425d8b76 0x64c47980e504ba 0x75c5674355896e)) (q (w 0xd9c17f82ed086e 0x9741aa8c8f0746 0x252c0c988f301ca 0x256a0c9c5bb096e) (w 0x64e0c989570f4a 0x10f212ec7af12ad 0x30041b4843b07ce 0x23cc2bc8c4686ab)))) (q (q (q (w 0x14bc3af831b06aa 0x245c07383b90b76 0x14bc2f8825d0326 0x250458881930ebe) (w 0x296052812d0306 0xf240ce8385056d 0x60e28a862e825b 0x3ac08b852b01a5)) (q (w 0x27400e84c902ba 0x9fc141828716c6 0xb0415c8c3f00f2 0x1d641c541178792) (w 0xb0403a81168327 0x2e941c741178792 0x1b7436584c902c6 0x2e5415b425d8792))) (q (q (w 0x32421aac3c9033a 0x2d8c1c7838b02c6 0xabe03c82af07cf 0xaf407580f70fc1) (w 0x17c61e4807518d6 0x1f861e4899d0339 0x1f403c82ab07cd 0xf2408b85f10fc2)) (q (w 0xf9e141838a822f 0x27208bc25d022d 0xe3212ec2fd05d6 0x13245b1815f0eb6) (w 0xa0c1438079003a 0xf2415c8c3f0582 0xb426d80b885d7 0x57c353810f0992)))))) (q (q (q (q (q (w 0x6840ce82b702c6 0xaba1aac3c906aa 0x18b2157c3c900fa 0x1f8630085130b12) (w 0x67436e86cb1715 0x101404e80750be2 0x45e1e481170806 0xee42f8c5cd16e5)) (q (w 0x45c567c91f133b 0x23044de89b7014a 0x273208bc9c912fe 0xf240f08bb30eae) (w 0x2b3c18788c1137a 0x272208bc11712fe 0x132238bc5c30e2e 0x2a642ff878f0b52))) (q (q (w 0x146420982a70f46 0x2732153c097012a 0x29415385a98a3e 0x25fc46089bd136e) (w 0x45c4cd87171386 0x2bc41af4acf9392 0x15942b487370e5e 0x271c090858b0c02)) (q (w 0x1b12569c9cd1382 0x12d4424889310f6 0x25fc5678ad28d8b 0x45c4cd87171386) (w 0x247c2e685f49093 0x266c42487171776 0xa9c28f4117822e 0xe40af810e854f)))) (q (q (q (w 0x4b4424c1a1033a 0xf2404e887b80ea 0x2722201c403080a 0x1c5c4e189cd054e) (w 0x14bc18d84031336 0x23044de89b7014a 0x323a153c11712fe 0x100e07283b90b9a)) (q (w 0xd5617582af06a9 0xaac26481630711 0x22f41aa884900fa 0xd62202c30f0792) (w 0x19844e24849824a 0x315c35a844d0c92 0x271c44e885d0ec6 0x2074340888d10d6))) (q (q (w 0xe8c3bf8c271032 0x247c15384051336 0x294297831b0806 0x25fc46089bd136e) (w 0x45c47d80e50af2 0xb6616c897e854f 0x1c5c4e181e90b51 0x23044de82d91336)) (q (w 0x100c48f82a712fe 0x2eca16cc11711f6 0x74270803f015a 0x58c0af81750992) (w 0xa0c4e68757071a 0x84417582af056e 0x23044de89b71132 0x22f41e4830f054e))))) (q (q (q (q (w 0x23ec201891f05b2 0x2722157c97f022e 0x13240bb82bd0dba 0x2ecc13f875b0712) (w 0x170c4e181e914d6 0xc3c1e488bd055e 0x25fc46089bd136e 0x23ec201891f054e)) (q (w 0x19e20bbc2d9022e 0x1c0c3cd82af8e5a 0x27044e3860104a2 0x270c3408a6b139a) (w 0x266c1d18717184e 0x100c48f82d902ee 0x15e44bf88c1137a 0xa9c08b88fb01ca))) (q (q (w 0x5de17a8b86822f 0x45a153c0b31665 0x1b9a08bc2951622 0x1c5426d801d098a) (w 0x29f4641822f087a 0x15c442b42d986e6 0xb6453742eb8b86 0x4b40ce80eb01ee)) (q (w 0x1d7c59d807518d6 0x1e9c28d412d87aa 0x18c313843d0e2a 0xb6604b837314fa) (w 0x20541c4c8a51041 0xb6400e440386fa 0x12ec26384c3154e 0x67407580f702de)))) (q (q (q (w 0x25403a8c6b082e 0x31d409683d5012e 0xdf441e8826825b 0xb6643981571146) (w 0x4b608b80a50259 0x1e6a202c21105d5 0x4b455844c58bf2 0x29f2096c11707aa)) (q (w 0x10f43af87b10e2a 0x5bc2638aa707fa 0x6741fd8c6b01d6 0x1d41fc83f1014a) (w 0xf541b4843313a6 0x2ed228dc117025a 0x89c15b820900c6 0x7428d87af0dce))) (q (q (w 0x12ec26384c3154e 0x67407580f702de 0xfec4e9807518d6 0x10f421983f107f2) (w 0x2943af812d06d2 0x288a096c11707aa 0x26241b4843307fa 0x4b608b83d5025a)) (q (w 0x9d4113c6b50571 0xf5443d8b3a8a37 0xd5407284048b53 0xc6c4c188f7131e) (w 0x14bc18d85a90a5e 0x101602c826886ab 0x311a313c293056d 0x39438ac5c30746))))))) (q (q (q (q (q (q (w 0x1d1c47b898f12fa 0x4b408b80a506aa 0x10e43d3899886ab 0x294297831b0b52) (w 0xd54096811707aa 0x1c5e1d189ae8b53 0x131c007822d0c4d 0x684062816f021e)) (q (w 0x22313c075033a 0x55c0ce47b18f76 0xfa45ba837d00ea 0x1e9c45284391042) (w 0xe8c3bf8999102a 0x16a447b897d01ca 0x45c1ea80a506aa 0x21621aac989025a))) (q (q (w 0x45c1ea85a987e2 0x189c4e947bb86aa 0x21641ea83f907f6 0x294297831b0f76) (w 0xd54096811707aa 0x20663ab879a8c4f 0x1e6c50b872d0ced 0x309c511868107fa)) (q (w 0x3943dd89a30746 0x13e427b89050af2 0x45c1aa862709f6 0x1e9465c412d825a) (w 0x189e4ce891a86ab 0x1f3a3ddc7e50121 0x4b431347cf88f2 0x1f9623c86768c4f)))) (q (q (q (w 0x45c1df85a90c4d 0x3941b488f0877f 0xff43bf87a70876 0x246c49c881f125e) (w 0x22442fa883d0b86 0xc8c2f88bd3123a 0x16a630086308647 0x1e9421d45f18f4e)) (q (w 0xefc19145f587fa 0x51208bc117025a 0x1d2c0a3412d8096 0x51e16a8c86828b) (w 0x11ea191c44708f9 0x111c23f43bf888e 0x11f627c860a88f7 0x2a4a23fc44b0c89))) (q (q (w 0x13ec383460b8896 0x11c622284708c4f 0x11aa237c44508dd 0x1124296446b888a) (w 0x183627c860c8a5b 0x1c12129c04f04a5 0x134097464589f6 0x4a60268128825f)) (q (w 0x1472095c04d0255 0x12c03544f589ea 0x11b6222846c80d7 0x303a28ec74515b9) (w 0x1d0460547058e7a 0x207e27d8bd48e0f 0x31fa40cc4071031 0x11408a48218d1e))))) (q (q (q (q (w 0x14162768504822b 0x15a024c04908ed 0x110422a40578086 0x11de27885fa88ab) (w 0x90222bc44108ad 0x1a0c5334047808e 0x13ce27986f28483 0x2cba2fdc06915fd)) (q (w 0xc3c5d346f386ce 0x215e2238bcc904f 0x2faa42cc6d11865 0x148c58e485d8b26) (w 0x1986345866090f7 0xd52449c69918f9 0x15e42aa435585f6 0x1f5602187d48aab))) (q (q (w 0x227a482cb3f163d 0xc3c5d9489f9246 0x29f60088c3094cf 0x2db2098cc9b0261) (w 0xd543264a9386d6 0x19363e0800886ab 0x242004c7c50011 0x1fa406040918fc6)) (q (w 0x1f0640181fe8183 0x12d20ffc80103fd 0x217c2d244b590a2 0x1a7e43c869e8b4b) (w 0x1a7a0ffc8a503fd 0x21ac423469f914a 0x169643585a48f8b 0x1f02060c89b0181)))) (q (q (q (w 0x20f440647c1911a 0x1f6e44a87da8fc7 0x1ec23f4c895107d 0x225442547b1912a) (w 0x200e44288429003 0x21d23f6c8850fd9 0x2204326480d910a 0x2643180088c9b)) (q (w 0x1f7225ac8630969 0x20c43fe47dd9062 0x202641888088ffb 0x204a405c8311015) (w 0x20c441748139062 0x112e225801c905f 0x72222c4450039 0x112400e44b98972))) (q (q (w 0x10fe21f801c8893 0x72223c4470039 0x231400e44c38986 0x20f64e8801c9063) (w 0x7241fc9cf0039 0x27cc00e4843928a 0x212e4f1801c908f 0x72428c9230039)) (q (w 0x276c00e485f93ce 0x21ae4b2801c90c7 0x7243ac9b70039 0x23fc00e48799306) (w 0x22164f7801c9103 0x72446c9df0039 0x64264401d93d6 0x4600884c88033)))))) (q (q (q (q (q (w 0x132200dc01b0991 0x110c02444c99192 0x13dc191404989de 0xefe27b83be8647) (w 0x10fa221c4f708f5 0x144223443f918e 0x1060208830888f 0x132223dc8cd1079)) (q (w 0x13dc42b44c9919e 0x20f63a7887a9063 0x210a41fc8cb107d 0x23bc42348439162) (w 0x212e46f884a908f 0x217a428c8ad10a1 0x235c431485791c6 0x218e46989d690bf))) (q (q (w 0x21d2435c8b510d5 0x22e443c48759182 0x21ee454888090f3 0x2232440c8eb1109) (w 0x239c00e488591b6 0x2236494889e803b 0x2ff244ac3c914cd 0x1e941aa489b8d16)) (q (w 0x213435e821c86ab 0x8763db87bd100a 0xc5435ec4450aa5 0x218a3dbc72b0e6e) (w 0xa1c00888058032 0x130a44fca090506 0xc5c1c848a582ce 0x22a63ad84c3114a)))) (q (q (q (w 0x22b639587370aa5 0x22c6392872f0aa1 0x22a4460c3150721 0xe3a454c5ad0eb6) (w 0x231659d809d02ba 0x2c9a463c7410cc9 0x16405c48c98eae 0x101c3ab838a9197)) (q (w 0x22941c648cd861e 0x13842a948a58eb6 0x1d0452e48cf89ca 0xc5c18a84c291a7) (w 0xc3c203839291b7 0x1d0431d87388727 0x15fc2bd890091bf 0x242c2c089fa91ff))) (q (q (w 0x160448448ff91fe 0x1604502492393f2 0x160447b4945922a 0x1d6c2dc4965930a) (w 0x22142bf887a9307 0x24542bf8a46936f 0x263c2bf88f6939f 0xc5c273801893a3)) (q (w 0xa0c0c9801a89cf 0x276e1798ab093af 0x1efa4efc7271701 0x1aca4f1c43f08f6) (w 0x1f9a4f3c7010c7e 0x9840a749eb8792 0x1e8c31b414d829a 0x1cbc2a749ef8a32))))) (q (q (q (q (w 0x1d415b49f38e4a 0x2b444c64a5d8792 0x2ac6380867694cf 0x2b3e1cd83af127d) (w 0x198c32f84e108d9 0x245c1cc891c95a3 0x6c4024acf959e 0x6c00c8850900b)) (q (w 0x6c00c8b0495a7 0x2bc6399856295bb 0x2bfe00c801b1085 0x6840ce80f102dd) (w 0xc340788344963b 0x2c9e08181a0963f 0x2202596c7330ced 0x8941a14b2f8616))) (q (q (w 0x1e0c5964b338616 0xc7a3c1c5690ace 0x4443a4b2d81ca 0x21aa59fc01b0032) (w 0x2d8e00d80190022 0x1de436486d90e9e 0x212a5b6c96b0ef6 0x4457f4b738032)) (q (w 0x252c4ab86d915ff 0x2e1e36d877a9703 0x6fc2dc4b8b87ae 0x4456e4b95836e) (w 0x81e103873895bb 0x14ca5d2c8690c35 0x2e9e2b980df0b8a 0x2ece093860d0ac5)))) (q (q (q (w 0x21e25daca85174d 0x262400d80110032 0x7440e4892e979b 0x25ae4b58b6297ab) (w 0x2d8e36c874f1799 0x159a422c86f1089 0x445694bb39766 0x2c3e587841e95a7)) (q (w 0xd7a4dec9bd167d 0xf7c3bc4b3f8226 0x2016008880497d7 0x2ff63a686cd0ef9) (w 0x283a600c2db0c4d 0x314087445b88b6 0x2cd60728b34941f 0x302e370873b0ef9))) (q (q (w 0x2722607c7a118d9 0x303e60789cd0f3a 0x30c60e283ed0841 0x290a220c4410a69) (w 0x14d23d6c7ad0f56 0x26ea267c533099e 0x1862619ca210f42 0x1ce2635c4ed09e2)) (q (w 0x1862636c4490896 0x210422b4c7d88ee 0x1e7c3ce8a4288af 0xd12427c84f1083) (w 0x247a63fc30706c2 0x4f2643c3d307be 0x21ea021c0450086 0x6a648c0f10206)))))))) (q (q (q (q (q (q (q (w 0x108264dc225187e 0x2c12653c39b039a 0x32b60788cab8206 0x32c618383610685) (w 0x32de3a6874f12d5 0x32e649a86d31261 0x2dca5dacbb51069 0x284c36c801b0022)) (q (w 0x286c64c4a139496 0x326636986df16e7 0x330e36d86e516e5 0x2722662c50d0c65) (w 0x284a663c9bd0db2 0x1b4c3ba4a139932 0x28244024cc98e76 0x28260e88420900b))) (q (q (w 0x6c00880191101 0x1cfc6064a1f943e 0x332e2938738981b 0x2bda666c5890c61) (w 0x237650889e111ba 0x2524457894315ed 0x252618688789287 0x333e27684f10c25)) (q (w 0x24bc07881031109 0x334e1fe835899a3 0x293a66ac58113ed 0x335e5258a3f0f46) (w 0x336649783db12a1 0x336e49a83db12ad 0x258266ec1cf084d 0x32aa66fc39d0746)))) (q (q (q (w 0xd0c1a0830d0616 0x190412786789957 0x33363008ccc99c3 0x338e455892115ed) (w 0x339637b87530f21 0x218a673c3a71581 0x2dd2674c10301e2 0x33ae21b843d05f2)) (q (w 0x215a17cc2f90fcd 0x31823f3c93301e2 0x11e45194ced88f2 0x2edc2984cef93f6) (w 0x1c62679c89d19e3 0xc3439c4cf58926 0x170c551452b8a56 0x1f362b987cc9547))) (q (q (w 0x33de1ed80f10691 0x33e609285291691 0x246c67dc10310f1 0x24cc08187e699fb) (w 0x33ae1e78cea8fcf 0x33ce2df8cf30ec9 0x1a740ac87fd10a5 0x1e623fec37b06fa)) (q (w 0x8e436b4cff8ab2 0x3406555831c8daf 0xf5421c4d038ec6 0xc341a24d0585f6) (w 0x8dc1128b05195a 0x257c49f891d1956 0xe541d683b10766 0x32ae1e8891c844b))))) (q (q (q (q (w 0x1542575caeb0ed1 0x2b2a683c7270e66 0x341c3314d098c02 0x1112683c74108be) (w 0x83a685c3110626 0xd941ad4d0d8516 0x137c4f94d0f860e 0x17fc3184d119162)) (q (w 0x143431b4d138b9e 0xec2374d158bb6 0x346628984ac9a2f 0x185a68dc1af0251) (w 0x30d443481391912 0x34765b583209913 0xd0a5b8c30f16e1 0x347e11583090786))) (q (q (w 0xa3a5f8c30317e1 0x57c1c64d218412 0xc541f34d23862e 0x3496691888107cf) (w 0x8e01180251a39 0x2a14190802918ad 0x8c09f87f314e6 0xb44690402381c2)) (q (w 0x17343358ce68053 0x7445bf466b81be 0x5440f0811096ff 0xe74112411182a6) (w 0xeb41ce895e844b 0x348634a8b5a9a3b 0x31c2693c23317ad 0x1fc6644c718af6)))) (q (q (q (w 0x34ae39b854e9a53 0x183a696c6390cf5 0x1f2a697c30b06c6 0x2ce42984d3187a6) (w 0xb6c3224b398ca2 0x79c17f843c9a67 0x34de54285329a6b 0x2fb269cc03d08d9)) (q (w 0xc40a84d3b88c2 0x1ce269ec0ff0aa2 0xb7c1344d3f8c7e 0x14842a54d4180a6) (w 0x2b8657085309a87 0x2d3a69ccd390cb9 0x2b9c30c4b4f8456 0x6f406181289a8b))) (q (q (w 0x26aa6a3c5670ac6 0x31141ac4d49889e 0x1d845718612988b 0x1cdc3c383589a97) (w 0x316e0908c5b0ad2 0x104a69bcd3710c9 0xa4a6a6c78505b6 0x1e416082b70d4e)) (q (w 0xe41374d4f845a 0x2b943b24d51805a 0x354e226855295cb 0x35563ca855b06b1) (w 0x31126abc0e5191d 0x153a622c1af0366 0x21326acc0d50b76 0x1d943b184d50b7a)))))) (q (q (q (q (q (w 0x35762de87649ab7 0x122a6afc21104d5 0x1ec2422c651108a 0x185a6b0c0d901c6) (w 0x7446b1c5730b86 0x1e0e23c87829acb 0x14a409481bb0f29 0x18042b185690e5e)) (q (w 0x35a610886629acf 0x356618f8d590ec9 0x35ae2de85c71001 0x109a6b6ca850f99) (w 0x1aec3b14d6f83a2 0x35ce34c87209ae3 0x1bec3c881bf0f25 0x2ebe3a08bae9aeb))) (q (q (w 0x35de30087a30f21 0x30da64ac6871929 0x311440f4d798386 0x31161fe8437086a) (w 0x32926bdc5ed15b9 0x35d45ec4ca583c6 0x75c04e4bd9996a 0x35fe17b8c3e9afb)) (q (w 0x35ee4d185d91af5 0x267a5f0c68117c1 0x18e44d5868317ce 0x26cc4d786fb17c2) (w 0x1a044d689a712fa 0x1bd431f867897c3 0xc041b6826a97cf 0x1bd431f87e49b03)))) (q (q (q (w 0x35f60f38d7c9b07 0xb0415b86cb0525 0x17b436c877c9b0b 0x18e439d865c9b0f) (w 0xb926c5c6871b13 0x85c3de4d8d8432 0x36463ce8b4a9b1f 0x205a6c9c68f18c1)) (q (w 0xc7a6cac4210226 0x18042b14d978756 0x28c0d580909b33 0x246163861b0c2e) (w 0x195432984d108a9 0x5540d7815088ab 0xdac08e815289a3 0x20d4539831e82a7))) (q (q (w 0x2d461b58b509b37 0x367638183ff0f25 0x2d2c5ee83ff17b1 0x1d925a5c74b1aea) (w 0x37464745c18b82 0x2b7a6cfc5c90772 0xd726d0c1210b0e 0xbb44e9809d023a)) (q (w 0x306a6d1c37305fe 0x29d610c874914ea 0x99c0f38c3f09e9 0x1d8a133c4350872) (w 0x1a6413346b78d6e 0x35f437f871b0e3e 0x2ae2133c2fb0872 0x31b261fc74507b6))))) (q (q (q (q (w 0x6400884c90632 0x64008810a9b4b 0x369600d8da49b4f 0x15ac2b1858b0251) (w 0x1124223885f0c02 0x36a626480190036 0x2c963a182291649 0x83a665c7551995)) (q (w 0x19f26d5c2d305ae 0x30426d6c69108f2 0x100c60d4c11835a 0x2fae39f8bea8807) (w 0x184a60dc7ab15f9 0x16ec6234ae195c2 0x24a45694daf872a 0x2b4e1848ba89253))) (q (q (w 0xefa5d4c40707c9 0x111c33d449d893a 0x36c631c82350446 0x272a532c31314c9) (w 0x2b926d9c3b90756 0x2bc1374db58b92 0xc442234db784d6 0x36ee01884729b73)) (q (w 0x1e526dec5c30ec9 0x2bb26dfc5ff0eaa 0x6d40954aed8b06 0x7f416287be9b83) (w 0x74e0e9841d06f6 0x1e520fec06704e5 0x2745ba843b0366 0x13ec27c87908f7f)))) (q (q (q (w 0x370e1ed834089f3 0x339a6e2c30d10e9 0x34dc30b4dc7953a 0xffc37f87929a6f) (w 0x12c02782709b93 0x3736169828e9b97 0x153c2a580f50889 0x374623c84a89b9f)) (q (w 0x374e1e08d7d0865 0x2d6a6eac3d118fd 0x88467e4b5b8466 0x246c58f8343068a) (w 0xc241e3838c9baf 0x3c44984dd98ea2 0x51c3cd4ddb9096 0x2ca61858b289bbb))) (q (q (w 0x377e1108231108d 0x171469b4de18a3a 0x8d41394d37839a 0x6d4441828e9bc7) (w 0xbcc17f809d118a 0xd5c12482451ba6 0xc3c1f883c106b2 0x9c403389d29107)) (q (w 0x37026e9cdcb06ae 0x9341ad4dc18192 0x149406185529bcb 0x41439985529bcf) (w 0xc446204de9980e 0x16411682729883 0xc443074deb85ea 0x37b635487388c1f))))))) (q (q (q (q (q (q (w 0x37be135802f04e1 0x37c6124840d06ad 0x2b8e30d8ae30ed1 0xd1a6f9c1cb0b92) (w 0xd6a6fac30d01e2 0x11ba6fbc04d009e 0x37e62a8854f09be 0x37ee2f485d70021)) (q (w 0x301c2348de90c76 0x17240e68ae29bd3 0x884118844895c7 0x37f439b83469bfb) (w 0x174c2dc4dff8a4a 0x246c1ea893c9c03 0x381627487669c07 0x1ce2703c3130255))) (q (q (w 0xc41344e098a5a 0x10d41ff8d7c9c17 0x40c6ed4e0d887a 0x2d427a4e0f9262) (w 0x384638d872109b6 0xd5a709c03b08d9 0x124270ac35b0376 0x1adc6ad44918a02)) (q (w 0xf240af819e8a03 0x14a4092856a9c2f 0x386e22686629c33 0x19e2307c0170c1d) (w 0x94a70ec641048e 0x9cc33182cb0c72 0x3c0168d510076 0xac435086ec84a7)))) (q (q (q (w 0x10dc1768d7c9c3f 0x1641394e21886a 0xf5c6254e2385fe 0xf642f6877a87af) (w 0xec061844a9897 0x9ba712c54b0a9e 0x272713cdb700d6 0x1bca714c9d3191a)) (q (w 0xefa715c09700d6 0xbc13543bf80a2 0x1bcc12482ed1c56 0x38ae39a8e288de7) (w 0x274a696c68b1a59 0x374a69ace211a6a 0x374e39a824d0d22 0x3886188831310d5))) (q (q (w 0x1fea609c6971825 0x374e12686911ba6 0x19ec17f82ed1c55 0x1a4412684791ba6) (w 0x1016116840485db 0x374e1f8830f06ad 0xa3a715c24d1a59 0xe42716c39107e6)) (q (w 0x3426388a51b9a 0x59e0b38317002e 0x2e4275817b02d5 0xaa415182ad071a) (w 0x1c4006803d005e 0x18b40f4825e805f 0x191419185150c6a 0x170c1d68d5684bf))))) (q (q (q (q (w 0x6c00c88468547 0x86c32a42a99446 0x176c00d421b88a6 0x2aac3b444538b9e) (w 0x229614383908a2b 0x3f4555c231068d 0x114622887c69b9b 0xaa651180110551)) (q (w 0x66c03c815f108d 0xc8a3e3c3c90342 0x144221432380a2 0x20c602888308887) (w 0x2b7224ec0510939 0x252c57f49a39346 0x288e31f8ab09297 0x279a558c7ab1715))) (q (q (w 0x1b3464c49e78ea6 0x2bfe3688cc295bb 0x33a25c5c0f91921 0x1cec5fe4c91820e) (w 0x32663698d8a97fb 0x2e02661c68d1b05 0xf5417c4b8195fe 0x116e36a845a85f3)) (q (w 0x3432674c30d19ed 0x1cec6904cf7862a 0x319e31c8c669a1b 0x2bb2690c7a51b91) (w 0x1c3c70f4aed8e7a 0x101617a84048e1f 0x226a0b3c75b02cd 0xc5c3db489b8f42)))) (q (q (q (w 0x35fe36e8d7e8f6f 0x1bca6c1c3a717d1 0x1d046f446f386ce 0x183e00a860e9b17) (w 0x2f426d8c68b1b61 0x304c53e4bd18b1a 0x2bd66fb8af494fb 0x23124ebc31513ad)) (q (w 0x249c67148c58782 0x338e1e48d249827 0x2d2a692c0171a5d 0x3c6a74b4b8f3a) (w 0x34d61b38d349a5f 0x220a571c3b315c5 0x1d146e7488386ce 0x37263998e249a9f))) (q (q (w 0x278a176c36705d9 0xf6c64d49e38082 0x24663580909937 0x97a27cc4f90f7d) (w 0x12f4378425f80a2 0x13ec33e46e98dd2 0x14433e44f789ee 0x1d544d144fb809e)) (q (w 0x33da378c7570ea6 0x148457647bf8c86 0x59e009816695db 0x372267bc0151a49) (w 0x25c12f4d258e4e 0x372610c895a84bf 0x373e35a86db0ca6 0x1fc39e85d50ee9)))))) (q (q (q (q (q (w 0x260e0b189829bd3 0xa1c36586f50d65 0x1b743658a1e9c3f 0x153c6fd8df89c4b) (w 0x190410f8c809bf7 0xda41ac4c81862a 0x1b543638a1e9c5f 0x2984261875c9c63)) (q (w 0xb4c209475d98da 0x38ce70a8357041e 0xc7271ac0750579 0x45271bc3ad14e6) (w 0x2c0a3f7c7bb0fde 0xa1c5e64b038a52 0x1e462585d9057a 0x1eac36d82fb1562))) (q (q (w 0x1cac36487769c73 0x574462838d051e 0x1eac5ee830507ea 0x38ee3648bcc918b) (w 0x1ddc6c38e3d8bb2 0x1eac39f8c0d1c7f 0x1cac716838c9c83 0x2f342ec81630ef2)) (q (w 0x1d443d586d90d92 0x226465288f69c5b 0x24f44c882191316 0xbc44624e4392ba) (w 0x1cf439d85bb1c86 0x390471687770ef6 0x22e44c487511c72 0x5ba462c7ab001e)))) (q (q (q (w 0x35f40cb8d05036e 0xaf416082810072 0x25745ce82fb00f2 0x17645e6874d1c82) (w 0x22e44c4877b1896 0xe5446287ab001a 0x1d3c2ec8c0c801b 0x1b245ce8bcd12ba)) (q (w 0x231400686db0db2 0x64a006c3950f56 0x58c1c641938d4e 0x2944cb42818eb6) (w 0x262c16086db118b 0x40c082803912ba 0x303617d81910832 0x23dc10885bb1131))) (q (q (w 0x3c4079898b12ba 0xb04101887901d6 0x303417d8191057a 0x303620c80a48323) (w 0x1d8444e8bb70f99 0x30344ae80f911ee 0x265c35a80d50b76 0x263c2eb898b0db6)) (q (w 0x13943658bcd0ba6 0x145628a8c6e981b 0x38f20c8cc0d0321 0x81411f4c0d89ca) (w 0x2f343ac86c70722 0xedc28a897d1152 0x1ad42728c0d132e 0x257449e85bb1172))))) (q (q (q (w 0xc5c43c4c4b8422 0x31be3ac8391040a 0x3cc052c0a51315 0xe44ae841910f2) (w 0x145435f89910446 0x8442dd8c6f12fa 0xedc06a817f0072 0x31be4ae8191127a)) (q (w 0x2f32716c5470cb9 0x29471cc5e90bae 0x257420c8c6f1c7b 0xdcc00b810e98df) (w 0x1d343bb873b047e 0x17642f6843d179a 0x31bc4cb87ab0bd6 0x5fc06a80391896))) (q (q (w 0x264a625c1910312 0x1ddc39386b30dea 0x17b46068bcd0e9a 0x197a637c7ab0bb2) (w 0x31bc4624e438d8e 0x1d6446048c58832 0x1afc10c85149183 0x1b1c4634515876e)) (q (w 0x23044be85151322 0x38e44cb88790c86 0x17ac08280f30a8e 0x16ec62588c51316) (w 0x64449e817f01aa 0x462c30112ba 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(6,76473450290563617481859133),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,131952268165252),(17,3247009792080413401093),(20,128654404575399),(21,574464631271698234794514161798),(23,22838394147670992534588661047346903572227323732101),(32,89070240825351),(33,1261056276323049479),(35,19730382887),(36,2670663),(43,1188989885118226436),(53,900803498022609028),(63,17181942011),(72,8032705742153564118512365650313222),(82,8154415743764571619381),(96,1878015339741216787),(136,35893456212645044486814573693890527364),(138,152834129715218),(139,435807185773713844138603446325),(148,819742003801809042),(149,963857191877664914),(150,109961968525449),(151,963870386419859607),(152,5192893615759615162255549444726960),(162,16980598933),(163,131403183644834),(164,16980599013),(166,7969745628951496278164),(169,7969817686545936883848),(179,986391685037916307),(187,927838841628508294),(193,68010268698602296885641361),(199,14462598659850004201478),(200,596753899208376990012282216597),(201,8744815141316982169778),(224,9445881521099398537406),(233,234971556453909827041467599720072984241217294135508996),(254,8560194574893215678609),(255,1860009738398629923),(259,9224471030624521855139),(269,13134550210372683866117),(270,1393944955634238029669111417706056277599240196),(274,9002848878664410996797),(275,6936768500368374268013),(288,900820541996081253),(289,3547417),(297,604184865318240770799881592965),(302,8892258482369632387206),(303,348491019277278321173208044043497173999761),(307,2854842513473959695695761447305326222686527622),(320,8080529691580627828893),(337,4612122914324849532953),(339,927846538478362758),(340,139653681987788),(343,1130534363924848806),(356,1053944579265757355),(359,42540468476325277838576929632249454726),(364,46850487610450562513330229),(372,5071142200200959281524266887250066),(373,4612122914324044087316),(374,69823399110548567056900230),(380,8707732492637753811089),(401,15436677319),(412,3449113),(416,846777897163456660),(421,8523427187535362965668),(426,631422265417103577517823074438),(452,3383611),(455,855787295844155546),(457,1148520721598988442),(463,3121433),(479,14362935495),(491,9445872482560639434925),(499,9224227824150619988131),(513,309503750385424125840228384794),(514,828757450333233285),(543,89070240825411),(544,1531272257522393108),(545,15436792007),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(552,1012660644502643295159494787078),(553,8634089657922559262883),(554,881511234799957217769599303684),(555,14647165196274395291652),(557,9003096601389707141321),(561,73753035317191153861034117),(565,1026937276964864197),(566,954875284611965060),(567,1026932878649892996),(568,1026937276696404100),(569,1026937276964839556),(571,192420910940190),(573,89070240825423),(574,1008928926708973726),(575,1053968771944571042),(583,812120101421584147896101642248),(584,812120101421584147895967424520),(590,119311374540937),(602,14942340130748496445506),(603,869299743725289516),(604,923326993851793540),(607,8523395679932774949014),(608,77379554490087314501664913),(609,986377388634980484),(610,1148555359906414687),(612,128657491853447),(615,1531272257522475028),(616,7969822189595405746312),(620,9445818464106203160752),(627,539804124335263322627856769171),(628,1715930838636208196),(633,24562753582),(634,1008921229187940496),(635,127558852665510),(636,5192928283519848170356570326171782),(637,130857454854279),(640,980563363679025502813004775484),(641,200569863221943473470368251910),(642,1513262256791060496),(650,37782658519623655907237908),(653,6936768500367971164203),(654,959370087072440467),(655,9408767324130752200838),(661,9224471039423366471827),(662,981902380739747986),(678,990910679573102740),(682,10330559516384881221640),(722,1932095923363209242),(724,77380661308244735987212448),(736,1711436583984922653),(760,77077323026176458893041824),(762,77077913200372033326022816),(763,56825896815999337094086801),(765,1031434827734499481),(773,1053968771944571045),(774,1144037465621479582),(775,963871487609299096),(782,77077913371533560996495553),(786,67103352950426848959185046),(787,1144046262788374702),(788,927847637989965958),(802,1080995317913796782),(806,14794586003383372529668),(816,1062976521021980845),(819,1062977070777794724),(821,4612082381927800348697),(824,9408965510005838848190),(847,1860047126492176426),(859,1711436585059000380),(862,4949452701291341407418559786696836),(866,269902968788186869195566759980),(875,8892375604548790034605),(884,1135039063399366828),(888,140204578537530),(889,8560190076241860485272),(898,1139531116543770772),(899,1040457422299799716),(900,9408924972660920205478),(903,9298235503766375211185),(906,37782510927670961775222804),(907,1080966173539409973),(931,123155503587413),(942,5152356034858662106358754508324996),(957,1153060608667254972),(959,1387177408666705940),(961,636378257774015594384877756566),(971,633902377990552192322054316206),(982,141304224292960),(984,14499438098204019703812),(987,66498779234051551420006532),(988,14352044320389790793794),(989,14794640053176776130566),(990,14647012050793696116740),(991,1058448727910678691),(992,1896038535417593891),(993,14794766178158820032578),(994,3514697),(995,628940037776913479627451900052),(996,15089787958356128956422),(997,1031430430157873330),(998,12544348973407934816276),(999,70126220906306276448305305),(1000,16980598869),(1001,73751374907537796214587549),(1002,23576710020813959689478148),(1005,3219725),(1006,3350797),(1007,77077913394053208803385520),(1008,77380661380305079072645321),(1009,3547437),(1010,8781695141208057897161),(1011,1035927430970384412),(1012,3219781),(1013,2318615),(1014,3252503),(1015,23575750718060684598444038),(1018,8670825501939333521581),(1019,828759099600601125),(1020,7121271974300132548756),(1021,8560329705974398525606),(1022,3501365374236682531107401735663487042415984658),(1023,3547421),(1024,14499618272979467206722),(1025,3252551),(1026,1053962173800874068),(1028,3350823),(1029,3350827),(1030,3252585),(1031,23575861470594266571079686),(1033,3350833),(1035,824256599484973119),(1036,1148548761762881719),(1039,1076457628526428294),(1040,134706349531311),(1041,1711436585125814331),(1043,9224218816401341014189),(1047,3350847),(1048,15638118599),(1053,3547457),(1054,1139532766214004890),(1055,900808995714924616),(1056,141304359002208),(1057,774708206148550700),(1058,267426484283590783378655854660),(1059,139648849559684),(1060,7932955736791659724947),(1061,1026909785281298532),(1062,14610298737421724516418),(1063,17249050720),(1064,729668911339962396),(1065,15053020595190753755202),(1067,126454710026372),(1068,9335110950025413558412),(1070,8560248627436069265541),(1071,117658617004164),(1073,954852191243370580),(1076,3514721),(1077,810737003167514676),(1079,3416421),(1080,3449189),(1081,1711436584052023349),(1082,864780198695960640),(1084,100066430959748),(1085,729666712316706840),(1088,1134996176338190460),(1089,7600927855913037176966),(1090,1008895386771816544),(1093,207266331197500),(1094,64382236572880436378042396),(1097,1085478023464272017),(1098,619032286222306828269533659270),(1100,414377898519330841),(1101,9408979017505716347073),(1103,65894279507321682803384404),(1106,75566534542408513138040986),(1108,66801232054392092378579076),(1110,990909029164671124),(1112,1130522268021588116),(1118,8670825501389309190301),(1120,8670816494189181952154),(1122,4888607942315024302184465081540757),(1123,8707894651364685938852),(1124,9408708775686597656730),(1125,7674638256168252833925),(1126,1148521271623344298),(1127,9003078578194030895252),(1129,8449599696438547857609),(1133,986391134744920196),(1134,564532698138107373520033136656),(1135,9224430508675585163442),(1151,123158725328985),(1154,574473094970082794893887996036),(1169,117661167190105),(1172,1053962173263609884),(1185,425883413369146834369548369936),(1186,139651399745625),(1188,819754649997557892),(1189,1053962173263740972),(1202,109963377836121),(1205,1053962173263806516),(1217,8191345281055680061597),(1230,68725181423645),(1233,1053962173263855674),(1243,8264871011734195830873),(1246,1053962173263904832),(1255,139653010358361),(1256,123157517369433),(1257,7600927858112060326022),(1259,539804124335263322627856769187),(1261,7121298999746791473305),(1263,1022438076189417620),(1265,3286111874179291240596150509764612),(1267,1148547663124029610),(1269,71333523232275341860118673),(1271,77077913344507014825640081),(1273,1130524467246309524),(1284,11806353092076257116185),(1287,7822230220408129495172),(1289,1139541013557887076),(1295,1135035763589218428),(1297,1148547113166889158),(1326,56523776100114064710279313),(1327,119859250946199),(1328,1058434982672908420),(1329,8892371076209278582920),(1330,968375087236694163),(1331,999917878827729046),(1332,77379554359468629979144349),(1333,8301962670360853979270),(1334,8560284664479895593158),(1335,584365431650461100515561529484),(1336,9445818464107210014893),(1337,3416373),(1338,4612154448319877652525),(1339,9445818464106941522065),(1340,3449141),(1341,995415928669397190),(1342,73753035317191152720199813),(1343,2150158270771006118228631549427716),(1344,864796144299327633),(1345,187475121897532),(1346,3416405),(1347,77076068507949713904205980),(1348,1711436584052072507),(1349,3481957),(1350,2924853),(1351,3837319119836950167584),(1352,1697892797807820832),(1353,62266690297158010739490950),(1354,77380144848955213675405457),(1355,9445602264933595521200),(1356,77380144799411771899379857),(1357,9003042533452146950292),(1358,3416445),(1359,3121473),(1360,176480005619772),(1361,37782510914149167978217497),(1362,1715907196317302816),(1363,584378427639960483573290868876),(1364,3514709),(1365,9002839869819446263941),(1366,73753367372096930460311716),(1367,8301962680807086891142),(1368,1139543211641413805),(1369,1387177411485278253),(1370,141304291664065),(1371,106390084249006641569333277),(1372,73752334156244027620753565),(1373,75564874335441879278280861),(1374,10330793722806957973526),(1375,8301962670360853946502),(1376,1711436583582269469),(1377,2793781),(1378,4612100397977322356756),(1379,208923115102268),(1380,26598581879519061104295944),(1381,999917878962200774),(1382,3547445),(1383,837764099160416317),(1384,604184865318429938479321612420),(1385,9224227823600461521050),(1386,130857387729062),(1387,3449209),(1388,139647171731528),(1389,106389051217824416216391709),(1390,139104127590618),(1391,972895731307823254),(1392,29319919527920164816945220),(1393,37782916796574630708518941),(1394,37782510954696409776357408),(1395,2892097),(1396,11843246596168608317472),(1397,37782916774043986845630496),(1398,1139534415213011092),(1399,77380587633871625771253917),(1400,1022439175701061830),(1401,73752777004220180549836948),(1402,62266468936229126761791632),(1403,2150158270771006118235229424582662),(1404,1004422574141300882),(1405,9224471044370564792483),(1406,9445818464106941382849),(1407,139104127500461),(1408,134702322122836),(1409,999917878961709203),(1410,837758600931737658),(1411,7859114700806403817619),(1412,954858789118541908),(1413,3088725),(1414,64382716314343088936083592),(1415,1391648023146627120),(1416,11878793260),(1417,869294245496012936),(1418,9002857885867424555155),(1419,7859128224799693914259),(1420,1697892797807722528),(1421,8191327264457341984921),(1422,4462669911486872444990746554245260),(1423,9002857885867424587923),(1424,9003002020299303198868),(1425,77380587633871627650302125),(1426,1031427681110368419),(1427,66497856869815823421767813),(1428,1098981675520925859),(1429,574473093789347045242760659076),(1430,1387155418501259289),(1431,9297974263098257735804),(1432,9003002018100078518420),(1433,9002857885867424719011),(1434,11363577191111498047513),(1435,106115154436246),(1436,32644834507276465109377092),(1437,7600927858112328761478),(1438,31435797858563760620740644),(1439,855784546461073431),(1440,574469467638996418572978274436),(1441,9445881521099196866743),(1442,101167352012950),(1443,8560320698775009566884),(1444,8523368657784919367830),(1445,631425893486005653798968107142),(1446,9445881522748867313884),(1447,1139511872942653613),(1448,8560329682331475583112),(1449,9445872513900344877253),(1450,8892375579808771711112),(1451,9335178535359059820653),(1452,9445872508951737270445),(1453,76473561187228334476247221),(1454,9003074085041173471428),(1455,9002853380617992962196),(1456,5071112489035516588560464538108038),(1457,9335183037310560977078),(1458,1135001668459929653),(1459,8892375579808369000584),(1460,9297843596031196307480),(1461,1391660669073915924),(1462,633901773675301922483006242868),(1463,828762948696826006),(1464,869297544769233046),(1465,131957100593356),(1466,9408767325230800699526),(1467,837764093053476917),(1468,77380587633871626241056925),(1469,77380587633871625771294877),(1470,77380144853462115059105968),(1471,29319587364914252795289608),(1472,1139541013557887020),(1473,9408681751889541742742),(1474,77380587633871626241007773),(1475,9445872508950931800237),(1476,16845856892),(1477,815240603533221912),(1478,9335025397028340605076),(1479,75564800543957036674867354),(1480,77380661308241986201305238),(1481,6789194547778429411464),(1482,9224362949183414984863),(1483,9445881521098324631742),(1484,9408979025751650787518),(1485,9408767324131020636294),(1486,837769597792264245),(1487,217903139096943700241056792596),(1488,9298167914030587977789),(1489,9297996750854388424749),(1490,15827743314990091337760),(1491,1531277205324406809),(1492,631425589446589677585986584732),(1493,9003074085041038721187),(1494,8523395679382683590806),(1495,8707908163813708046537),(1496,75564800543959785789448349),(1497,628941247846624910751009652919),(1498,1445708812404367385),(1499,3449173),(1500,26598581879519061372772360),(1501,725165861937872960),(1502,9445881516150992011439),(1503,1144019866857480245),(1504,3837377668281373466660),(1505,1693493113169576009),(1506,70126220906306276448059542),(1507,860289793879400594),(1508,9298226489421435977940),(1509,169882935984188),(1510,128657491853494),(1511,1387144423317872676),(1512,8523364151435908800665),(1513,25234210844),(1514,1008892082800304153),(1515,869298094323564692),(1516,42540468498609105055525465425169465478),(1517,1153027620230865041),(1518,8892258491165993844870),(1519,77380661380308928101400766),(1520,12483108922),(1521,9408924972660920434871),(1522,1103509467558363319),(1523,1085496718383702182),(1524,1711436584387575837),(1525,9445872513898734067869),(1526,73752444949314404688797829),(1527,9003096604688644874436),(1528,1085480771773513862),(1529,9003002020299303198916),(1530,169335864131637),(1531,999919528296767686),(1532,1013430327178879174),(1533,1085496718383702214),(1534,1139539913710731452),(1535,9445881514501254660255),(1536,1144046262788374719),(1537,8191327264458147094681),(1538,104465887019143),(1539,1044961022799683717),(1540,604182447134690762501706154132),(1541,9335178527112722612397),(1542,9335137999114189848733),(1543,17249050688),(1544,7600855791170697257094),(1545,386269332112014665571836854288),(1546,23576378033472625478598662),(1547,9002880405515030405284),(1548,1153061707172241598),(1549,9335137999664684073153),(1550,9224241334949502181530),(1551,207261968801828),(1552,702594530775695388),(1553,37782916796561984982482969),(1554,470474041341850409802881228946),(1555,468422743785119764),(1556,1040457422434017446),(1557,206715165941785),(1558,7932928714643804045465),(1559,206715166138441),(1560,11806208974139200626713),(1561,141304223359040),(1562,3514649),(1563,3837319101692659286036),(1564,84628386424216046014742548),(1565,128655344099495),(1566,9261256435132012273865),(1567,7859128224800969097373),(1568,104465954168995),(1569,8117414155483206656027),(1570,633902377953528098685929840774),(1571,3394597273063037247508),(1572,73752334156245677089636505),(1574,9224471042171541536931),(1575,9003074084491283415204),(1576,169335864074260),(1577,1130507972424163494),(1578,66498484090646673965162644),(1579,12544182333623511719961),(1580,7932955736791659724953),(1581,636378257183647716534449004697),(1582,11806208975238712238105),(1583,11806208975238779346969),(1584,9408924972660920434886),(1585,31435797948646748888268820),(1586,37782916774054981492047901),(1587,9003096605238333579428),(1588,73752924452054386326478996),(1589,1585320401054588960),(1590,75566866538752097593114756),(1592,31435650307129169148248093),(1593,1040435979876753586),(1594,7600927858111993217158),(1595,8560194574893215694993),(1596,10367362937489367212057),(1597,76472122102469014796402845),(1598,871615572245197716231767195678),(1599,9002880406064719110292),(1600,1040434329870975139),(1601,6936818041613744103564),(1602,9335115478367811158149),(1603,1139514621720789020),(1604,71284232806818191522604242298137157652),(1605,563007134200692796),(1606,7932955736791659724959),(1607,563000534983155732),(1608,815240603533221972),(1609,117657945448533),(1610,1148550411634647238),(1611,122060220809351),(1612,1139543212379906244),(1613,4787228088294237820824163638861981),(1614,8523395679932775022793),(1615,8560262142083443769353),(1616,1148545463832297647),(1617,9298217482222181187788),(1618,9445602263833278390425),(1619,11806353092076257107997),(1620,1080989263283986477),(1621,7121294495048188510236),(1622,6863004036023486423098),(1623,7674750854956036792460),(1624,9002880406064719110308),(1625,77380661380308928101482672),(1626,77380661380308376802107568),(1627,1139548708125704244),(1628,1139541008322428956),(1629,940891255864444023345192607836),(1630,8892375589155425992886),(1631,9445881521098995851454),(1632,6936768500367971418221),(1633,1085496718316462281),(1634,77380144799411771899748512),(1635,9335119983066211680320),(1636,9445872513900143747292),(1637,9408938480160462266546),(1638,77380661308244735919988896),(1639,1585320401323098191),(1640,8264956585624875040796),(1641,9408708773487305965718),(1642,954873078138699801),(1643,141302545809504),(1644,8264992624863697272860),(1645,1080967826564808732),(1646,11806208974138462380049),(1647,864790092890742843),(1648,1071984270166646947),(1649,623997344674162589130818617468),(1650,1153061708514549982),(1651,1711436583582261277),(1652,9002826354621578190995),(1653,5192928270221664154598398116495494),(1654,77077913376038260202725577),(1655,1040454672580345928),(1656,1896066026564132932),(1657,4612095894377695051836),(1658,633898146676459638310772990149),(1659,963870937719267480),(1660,8523368657784315240595),(1661,6715430083433810010258),(1662,6715430083433273114652),(1663,77380661366789881808347326),(1664,209460992057380),(1665,563009331076177956),(1666,77380144655278988483362973),(1667,70126147119328882098208916),(1668,9408852906269715636422),(1669,887309743919513732),(1670,1139543212245663908),(1671,824258248752439446),(1672,1130522268021661844),(1673,77380661308244186231382176),(1674,77380144799408472895103136),(1675,1026932878649893013),(1676,72846340934460285912645768),(1677,819743653069250706),(1678,837768495126552637),(1679,1098981125765111981),(1680,1148555360107765935),(1681,9224227824150619857043),(1682,68614657803417266240544902),(1683,1031430430157873300),(1684,1153060609002873052),(1685,9003002018649834152084),(1686,127008962560166),(1687,56826376503412194704334981),(1688,1139536612759609522),(1689,1080995317913796799),(1690,77378853383192729974186118),(1691,29319919509904115697426452),(1692,4949492321115697447297210518143141),(1693,73752444949314405024342149),(1694,604180029024783596613562187909),(1695,9224471044371974340786),(1696,828753601907531785),(1697,9003002018649968648388),(1698,11843246596168339816480),(1699,65289927305006456155340949),(1700,8412553013876390142010),(1701,37782916796577930048897104),(1702,9482702919763586662558),(1703,544758907139085341769740632196),(1704,1044936279761002629),(1705,9003002017000365129797),(1706,5192928283520733753691394085937330),(1707,4612100396326377136153),(1708,7708078294204279504663693272514613),(1709,980563363679048020811141627964),(1710,1711436584387829820),(1711,1044936280432230437),(1712,118780098020886115820675078),(1713,106390084249006641368006681),(1714,106390084249006641368277017),(1715,633902377437122862257838407832),(1716,9003056068993060732965),(1717,118781573940590636859768898),(1718,15385147560759205765140),(1719,11806353092076122800153),(1720,1711436585058664493),(1721,9445818464105330712752),(1722,9445881521099398504607),(1723,9408965510005838848215),(1724,5940320014475911675924),(1725,9335106465118356217914),(1726,7600927848764735201414),(1727,8892253984817319018653),(1728,8892375584756573978788),(1729,1711436584387567645),(1730,4888526236156368524870305942093964),(1731,76473782561672964064379037),(1732,9335115478367945400516),(1733,8560320691627713863813),(1734,91882088771732427979923472),(1735,982954919004746136508650536964),(1736,1148557009375518910),(1737,1148550411634622662),(1738,792336940066679268737080885271),(1739,1387144422915022868),(1740,9408852906269715611846),(1741,176475643224084),(1742,9445881521098727104687),(1743,563003283292266521),(1744,968391031162069145),(1745,62266800977621904113475718),(1746,5071206586382293027286593587036340),(1747,579421832443704357601647198357),(1748,5172593872879682577667915949260932),(1749,8338788606713825362083),(1750,1071983719337238694),(1751,8154312109293411147796),(1752,1040457419145388178),(1753,1135012663307706397),(1754,37782510954694208873824285),(1755,1044936279761125521),(1756,896316943174353028),(1757,1026937276964839561),(1758,1711436584387780668),(1759,1153061707440677054),(1760,117658147291287),(1761,6789217065776431997076),(1762,7084364974254185283648),(1763,1878069769794969629),(1764,1144008870130524197),(1765,127555698294919),(1766,9002839869819446304901),(1767,881490084095874283787107737653),(1768,70126220906306276448305288),(1769,869297544769233062),(1770,9002880403315805626516),(1771,73751411801026493590945820),(1772,1139515171880214682),(1773,68915450169053607925415964),(1774,77078245372373047088341154),(1775,139650124783762),(1776,9371905359531524661413),(1777,8560320675682781823109),(1778,1040432681274720406),(1779,9003002016999425630355),(1780,1153060608667246805),(1781,1044936280230731909),(1782,9224471046571266031794),(1783,1044936280432230533),(1784,1148519072331612335),(1785,309517654397539374763851620377),(1786,9002839869818506813587),(1787,101167352135815),(1788,604183655912936430039030988932),(1789,40546200519853136382096758909923729556),(1790,950359038251647110),(1791,73752334259828468518912134),(1792,75566165760667020611002522),(1793,869298644145504284),(1794,37782916828106975731023932),(1795,7896030720696392024215),(1796,619043772456596853526675996818),(1797,7268845924141164167301),(1798,5192928270221664172614446094721158),(1799,8412530538214551486492),(1800,633898146676441619514149699745),(1801,954875284611965077),(1802,828762948696850591),(1803,66497819940297229112336524),(1804,999917328065290387),(1805,9003056068993060470853),(1806,130857454854307),(1807,75566756115030772616224941),(1808,824257699868868660),(1809,8560158546095391252613),(1810,9298244510966569345148),(1811,70125077064031577861980292),(1812,4361228154418754740303500282036358),(1813,127008962560183),(1814,604186074354943536047626821781),(1815,7121298996998347890838),(1816,9298244510967307911292),(1817,42207573166166701167635867785179201699),(1818,71333560125763489681875089),(1819,1878069768452743204),(1820,1053963823135244445),(1821,9335137999113988702390),(1822,70730314728077838575468597),(1823,5192923331761572853460907815518365),(1824,626473226634328275044770685085),(1825,73753367385609378811625636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2362460,get4 s2362460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2362460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3904625c74d1799 0x2662637c5d90bda 0x35dc4c64e458ea6 0x17bc72289990dee) (w 0x15cc5624e45898e 0x25f44c78e47874a 0x16ec45c88a90ba6 0x262c0c8893d01aa)) (q (w 0x40c07c88f7020e 0x22a64628c6f132e 0x375a722ce451799 0xe44392836d0616) (w 0x178c4c78e4712fa 0x31bc4cb88a91c8a 0x262c47b88790616 0x40c08380f901e2))) (q (q (w 0x3542dd8171118a 0x22a60c8893d02fe 0xa4416482d30871 0x1ab416785ee8593) (w 0xb2425e84c70d4e 0x2664167c7a506aa 0x22e44c4810718de 0x231645481910312)) (q (w 0x17b46068c4b0eed 0x2f32625c7ab0bb2 0x38f26ebc5d30bc6 0x16ec6474e3d8832) (w 0x15247164c8f81aa 0x145416789910d2a 0x24f406a85bb0ebe 0x1a9c462895d12fa)))) (q (q (q (w 0x22e41aa82c90d5e 0x6444cc87a51312 0x1c6a164c8a90312 0x15c462342cf8d02) (w 0x17942f5898f1316 0xd545ce82c9132e 0x644462895d1332 0x22e44c480d50312)) (q (w 0x2fd416041898b76 0x5c412828d14f2 0x65c0ab816f06f2 0x2f744be871f0156) (w 0xfa40df83f716ea 0x1acc3c98d7d04ea 0x262437b8d210f22 0x226447b41919172))) (q (q (w 0x6240c889988593 0x31bc4ae8c0d0f56 0x17b45e687250e4e 0x6464cb8c4b0bb2) (w 0x348c1c5828b10f1 0x2cec1828ca486f3 0x2f3445c898906f2 0x1c9439585d90bda)) (q (w 0xb243d58191001a 0x262c637895d1896 0x362dd89970bd6 0x345ce82fb1949) (w 0x17ac4c585bb0592 0x31bc4ae87ab0322 0x1a6427a400d932e 0x1ab40c8c71f0e36))))) (q (q (q (q (w 0x24f418082b905f2 0x264400682110432 0x31bc4ae8c4b0e76 0x17b460685d9179a) (w 0x364cb87ab0bca 0x32164ca9d0ec1 0xa241c742f99c7a 0x18ec5a342899676)) (q (w 0x86413189911c22 0x1be416e82b7127a 0x1a9c0c842dd8422 0x12f421a831d05ba) (w 0x228c5668c750df2 0xa244be88730746 0xbe425e84c70bde 0x62c0f3875f0b76))) (q (q (w 0x75c5ee81eb02f6 0x3445c89891afa 0x62e3d2899882f7 0x38d459d417b82f6) (w 0xbec68286cb050e 0xe8c1db897d127a 0x30ba144c8b91312 0x1a0444e898515ae)) (q (w 0x1c7c38d88730a2e 0x26641aa86f712fa 0x16ec45c8989060a 0x177c4c7800d1c72) (w 0x266216ec17b0316 0x62c0bd84390802 0x2b3455942f98602 0x1da449e89911146)))) (q (q (q (w 0xb7435a86cb0d8e 0x22e44c482f9013a 0x62c71c82890b76 0x702144c00d02f6) (w 0x113c70241c18ea6 0x106405242dd8d7e 0xffc4cc40a5801a 0x29414482f10872)) (q (w 0x10f2052c17b0316 0xd4040417b86da 0x10b40db8341032e 0x10dc1828b74806b) (w 0x26641b68081887a 0x2944ae88b91312 0xbc63a98d208513 0x266217cc23110f1))) (q (q (w 0x26241448d7d05e2 0xa260c58e391172 0xb02178c30b1291 0x75c5ee451580f2) (w 0x15263d28e0d0102 0x264c30486fb0f31 0x26245ee842d131a 0x1e42216c7a51172)) (q (w 0x13642f785a70b56 0x1bec4c944d98ebe 0x152421684d91153 0x22e44c489990f4a) (w 0x2572006c289001a 0x7ac3d780a502f6 0x1bdc5ff4289801a 0xbec18280351332)))))) (q (q (q (q (q (w 0x7ac6eb828917ba 0x257400687af0bc6 0x22e44c48189014a 0xd6364877a801b) (w 0x10e2052c3010871 0x2920c4c18b18ea 0x15244cc40a58316 0x10b64c488b90513)) (q (w 0x29226cc36d12b9 0x29645c898918ea 0x261422785750a69 0x207455489931696) (w 0x26641aa8b9d064a 0x257439e82191316 0x2f343a78e410ef2 0xd436986d91322))) (q (q (w 0x22e44c487ab0ef6 0xc9606a893d001a 0x194a462c8a90e3d 0x1bbc35087210d02) (w 0x24f432386bf118a 0x1a1c65948c5932e 0x263c2e1898a9293 0x2fd62dc86330a46)) (q (w 0x2ffe36386f70e3d 0x1c7c3c78bf50ec9 0x2f343aa87630d6a 0x8644624bf597fe) (w 0x1dc0558bf51322 0x22741be8157033a 0x206c53c83891516 0x25f41f4877f102a)))) (q (q (q (w 0x26243d283550872 0x294182800d1172 0x265c49e83b701aa 0xa2c4604325864a) (w 0x88c130820e918b 0xc944cc42618c7a 0x2624144836d12ba 0x1d641bc43259172)) (q (w 0x1e421bcc163179a 0x1fc5e685b31152 0x26643d2800d006a 0x26444a489929153) (w 0xe943d284030432 0x15240ab84d9127a 0x265c182843907d2 0xd544be80771152))) (q (q (w 0x2ac0cd89891172 0x29400683250342 0xa22052c9990f4a 0xa2645c898906da) (w 0xdfc13a8ac70579 0xe2417d819d02ae 0xaf653c889d102a 0x1dfc15e80750311)) (q (w 0xbec45c898901aa 0x265c144895d0746 0x25f400680a51562 0x1d8c10882268313) (w 0xb4c53c8897063a 0xdf404e88250712 0x55c1d183e9036e 0x89c0c58d04844f))))) (q (q (q (q (w 0x257417d88b91312 0x25f455889970512 0x66c05281a100ea 0x2f320c4c00d0312) (w 0x29bc0b186dd0d96 0x262459d8075033a 0x29417d800d1172 0x320c43c418b8312)) (q (w 0x89e0d0810501e6 0x5f443c8283071d 0xde20bec07901e6 0x1e40be819b0f6e) (w 0x45c4c5822700fa 0x62c21984d91172 0xbec55889970312 0x2960068419014a))) (q (q (w 0x34820bec6fd1325 0xc8c2b541898eae 0x35f40c489988317 0x62605288b91312) (w 0x89e39084db0e35 0x1a0453a86951321 0x84c3de8d5a857b 0x11a445642139ae2)) (q (w 0xd45b18e4085f7 0x3482192c00d0ef6 0x1b2c5e689990eaa 0xae416a819086f3) (w 0x79c6be8d7f06f2 0x262445c81d717ba 0x294216843103d6 0xaf40be871a8323)))) (q (q (q (w 0x2ef20bec77b132e 0x266465e86d509ea 0x228c5668ab31322 0x1ad44e882bd0ec6) (w 0x1de44108992857b 0xd436c8bcd0e9e 0x27440be82bd132e 0x24f45ce817d92ba)) (q (w 0x34144895d0322 0x75c5ee81e71afa 0x7ac0f189891172 0x29421684310312) (w 0x10c41b6817c8323 0x79c0eb8bdd085a 0x7ac45c89891afa 0x5f600680a503c6))) (q (q (w 0xe944ae8325132d 0x25f414a817d173a 0x29421684310312 0x25f41d184d882fb) (w 0x26620ebcab1132e 0x22743b186b504ce 0x2574108831d14f2 0x6440c481d706da)) (q (w 0x22e44c4842d0862 0x2ac44cb80a503d6 0x36006817d127a 0x320bec4d70a99) (w 0x2940f388b918ea 0xc2c67e400d9312 0x1de2052c3410686 0x26520c4c5e50fa2))))))) (q (q (q (q (q (q (w 0x1b7c5e64191801a 0x75e3a88bfd0efa 0x14ca133c0d90a65 0x236c5c7428981ca) (w 0xaf61e481630eb6 0x14940798e390aa5 0xde625e8ca2864b 0x1de43ba86e107c5)) (q (w 0x13943bc43e38e76 0x1b4400d44038eee 0x17ac3be842d8dca 0x3c15e83c90ea2) (w 0xacc3594431802a 0x225420a8dab05b6 0x190c4608759036e 0x1d400d8b3b1736))) (q (q (w 0xaf41e4831500fa 0xace1418015001e 0x10c220ac5df0c5d 0x5dc64144318e7a) (w 0x10e60ae8177802a 0x275a26cc2471901 0xaf41e4807d0566 0x25fa159c015001e)) (q (w 0x87c15f4533875a 0x15261e482830566 0x15242168e2514ad 0x10b600a800f057a) (w 0x318a2a4c4e50339 0x10e446047b7889e 0xaf414182b30036 0xaf61e48015001e)))) (q (q (q (w 0xa0c1598439071d 0x5742a444398792 0xa9c10f8177057e 0xa0c15984391906) (w 0x5de15e83c9002a 0x25dc48882a31485 0x6a409c42b3945a 0xdb439f8b28857b)) (q (w 0x10e6399856a857f 0x2624347824d09ed 0xd0a27bca1b142e 0xb8c57b454986c6) (w 0x22a654e8762904b 0x10443cd48c19112 0x41c3a28dd49293 0x275e1158bd69313))) (q (q (w 0x222a28ac22d0a29 0x12842374a178b86 0x154c2a7865b007a 0x286e0e186328cb7) (w 0xd62537c3c70689 0x2d7a558c35f04c6 0xf343bd4ac78456 0xd941a24b638bca)) (q (w 0x8cc6864b8f860e 0x2fd60e58bb8973b 0xd025fec5bb1435 0x14942244bff81fa) (w 0x1cfc07c8b8e981b 0x2ae63a28ab89897 0x2222634c74318d1 0x9f41bf4c6f9b8e))))) (q (q (q (q (w 0x40c03c819e84fb 0x2ffe1188bfe98eb 0x312a0f1c1e313b5 0x1a3c3d949db87be) (w 0x32062278c569897 0x315c190844d1ad1 0x2a144488acd01ca 0x169c69243219112)) (q (w 0x2d245658bb3009a 0x190439984790b0a 0x17542f389289907 0x175c50f4ca38bd6) (w 0x329651789370bd2 0x246a659c7ed0229 0x32f64cb898b0bd6 0x34162a7803b1a15))) (q (q (w 0x4525dcc1c91771 0x56605f81590fd6 0x260a3f5cac31659 0x234a690c5d30a4e) (w 0x1d6470f48d38b0a 0x175c2f489bd0c7e 0xee41db891f1282 0x36c453e8e269ab7)) (q (w 0x2d4c68b4d698c72 0xd7268bc54b0a9e 0x13dc314842f024e 0x152c01d854e885f) (w 0x2b0e5618c808a97 0x2f926b4c68b1ad1 0x15326d5c69108f2 0x9b40188dc7805a)))) (q (q (q (w 0x39461c4dd5845a 0x1adc10b821c9873 0xd2e6d8834a9baf 0x2b0e2bb8ac31659) (w 0x1fd4273801118d9 0x2efc52d4e0589ee 0x24dc1d6891e977f 0x142c2564db39b66)) (q (w 0x250202dc05b08ba 0x142e5b289cb076e 0x65c0d085ad02dd 0x1d5c18a8c4c82df) (w 0x14ce29989969c1b 0x3746030845d1ba1 0x387e52983ad138d 0x272535c4f714d5))) (q (q (w 0x13dc59d409d89ee 0x225627b88949677 0x2aba5b0c4f716c1 0x13dc55f4aaf89ee) (w 0x2f7627b8bdc957f 0x97257ac4f715e9 0x13dc549425d89ee 0xd5627b83549527)) (q (w 0x2e6a5bac4f716e9 0x13dc28f4b9b89ee 0xa9e27b82a68a3f 0x6a4e9c4f713a5) (w 0x13dc273401b89ee 0x6627b801889cf 0x326a008c4f70021 0x13dc5f84c9b89ee)))))) (q (q (q (q (q (w 0x33ae27b8cea97e3 0x35f25a5c4f71695 0x13dc5ec4d7d89ee 0x34d627b8d3497b3) (w 0x38a26c5c4f71b15 0x13dc4414e2989ee 0x369627b8da49107 0x369a6d4c4f71b51)) (q (w 0x13dc6d14da789ee 0x304627b8c109b47 0x114a216c4f70859 0x13dc040445389ee) (w 0x10c627b84308103 0xbb2314c4f70c51 0x13dc6fd42ed89ee 0x5de27b81769bf7))) (q (q (w 0x13de2ef852111a5 0x28c2716c15f18d9 0x1f440a2876d13e6 0x8bc31c8aac9c6b) (w 0x28c406a89f2955b 0x16ac5668b2d063e 0x1a943b182a91146 0x8bc32f86b50dc6)) (q (w 0x1ad432f4e3d8e5a 0x7446a284209c83 0x29cc54e8d589a8b 0x1c8427e8d449ab3) (w 0x39163a98a1e9a8b 0x2e5c3c8825f0a3d 0x320212fc0510c02 0xb1c3ea45778aee)))) (q (q (q (w 0x1bec33c4c818352 0x39260b085b89c8f 0x3902725cdc10719 0x8bc3314e418422) (w 0xbd444a422f8c72 0x291c2f289389c9b 0x289c2bb8a3e9c9f 0x256a3f5ca270fd6)) (q (w 0x24e415483b50da2 0x394e027835c9ca3 0x395607285c3188d 0x26fa729c04d1ca5) (w 0x2d0a72ac9cb1caa 0x15dc5004c45988a 0xc8c2b14e579496 0x396e37f809c9cb3))) (q (q (w 0x147c3ca87930c12 0x13402885669cbb 0x1c943958d549cbf 0x24cc40e8d969aab) (w 0x16ec2f580d51912 0x1cf422f88d30aa2 0x32260e885850a42 0x2d5a6cbc79d1991)) (q (w 0x1b246634b5787c2 0x1ad46814cc79392 0x18e43838baf0422 0x323c2a84d038d12) (w 0x1ce2730c8d3191f 0x26c45c48e63861e 0x39961d683970a66 0x398a733c01b107d))))) (q (q (q (q (w 0x1a346304e638eae 0x38dc6c785009cd3 0x38406b8d8f953a 0x1c62735cc271112) (w 0x295a736c6fb0d1a 0x42a737c79f0f46 0x1de431880c3030e 0x177457685650a96)) (q (w 0x1d2c30085210b06 0x36bc3bb41878e7a 0x1d2c39d86d31a52 0x32762c48c9c9b5f) (w 0x61a738c5131cd9 0xc3c5c14e738f3e 0x39d637d8d769707 0x39de23286e30ccd))) (q (q (w 0x211a73cc63d0e71 0x2ecc18885d50a96 0x161423c873919f2 0x2ece39e85211906) (w 0x100c3bb85d51ca1 0x1cf41ca8aef0ef2 0x2dee3d08b7a95df 0x2d32728c7011685)) (q (w 0x1d042f38e7b8dbe 0x39fe00888569cfb 0x2d0a740c0190036 0x1112741c7a50df6) (w 0x1324742c0190036 0x28e2743c46908ca 0x24ca744c98d1d06 0x3a2e5298a411b3e)))) (q (q (q (w 0x64008801b1109 0x1f345858bd29d1b 0x350a747c0e51b3e 0x14842c187391a0a) (w 0x17945bc4d058bba 0x6400d885e96f3 0x178473d4e918022 0x1c047484e7b8e76)) (q (w 0x28dc1fe8b431b7e 0x5a25a1c7a7131a 0x332c2dc80cf819e 0x1c045e685d10a4e) (w 0x10041fb89930c72 0x18045cb879107fa 0x1cec5bc8e7b1686 0x11e46b34b438f4e))) (q (q (w 0x359e2c4863496f3 0xe8c2348c8f0a95 0xc4c18889b3108e 0x14842c18739061e) (w 0x295431c89990e82 0x176c6d24c8f947a 0x32c2f88d1311be 0xfdc1ff8129155e)) (q (w 0x1e9c5cb83fd0802 0x18042b28e5f0e82 0x3a1c6a14d138b06 0x6400e4e938b06) (w 0x3a1c6d385509d2b 0x3a5e2ed85df0b06 0x2b2a728c7531ca1 0x114c0088019088e)))))))) (q (q (q (q (q (q (q (w 0x36e274cc5db0b06 0x1d6c1484db98626 0x83c33182d51d0e 0x49471e84471b62) (w 0x296c33c86ab0aba 0x301c6dc87390292 0x26641268d2d0d16 0x148452a86390e82)) (q (w 0x84c18e4e3d947a 0x2a7407080d712b6 0x20d46cd8aad14e6 0xfa416d84210c4e) (w 0x296c5df8e3d06be 0x36e439c81490d56 0x23b42908741180e 0x74451e8a2113e2))) (q (q (w 0x1a2c33c8d2d139a 0x295431c8999049a 0x366e29487388427 0x34346428d0b1b62) (w 0x1cec52c86d31932 0x28c41518a5b0292 0x23bc34586390426 0x28f452a8999049a)) (q (w 0xf844ad4213939a 0xc7406e82191272 0xaa2642c395184e 0x2f9c3be85e70baa) (w 0x9343d98c4b1b9e 0x2ecc50286830e7a 0x343652a8a3d1332 0x34343bb8dcf14b1)))) (q (q (q (w 0x2224566886f190a 0x28145e186831122 0x28f452a89991766 0x4cc4e78213149e) (w 0x2cf25d9c73d148e 0x1bf43418aa71b92 0x138c502844d0e22 0xaa461e8c090cf2)) (q (w 0x5143d98c4b1366 0x1d3c3b5876d0ede 0x1cb403f8b890e9a 0x93452d873d1766) (w 0x273451e8a551332 0x291c0998213149e 0x2f0c3418e6a8ed7 0x293c51089f111da))) (q (q (w 0x1db64e683ad0426 0x1db45028c830ff5 0x9343b58a590d1e 0x273c51e8a551332) (w 0x9b23b5ca470266 0x1fcc0308a7318a2 0x44c0928c3918da 0x17643be406181ca)) (q (w 0x35343068939079a 0xd7c2fc81bf1a6e 0x1c443858061175a 0x36ac6d680e511de) (w 0x19ec32087350e66 0x26641268a3d08f2 0x296c3e88a590d1e 0x291c3b58a310546))))) (q (q (q (q (w 0x295409989cf139a 0x49c5f880608edb 0xf342ec87788edf 0x34dc209860d1272) (w 0x2eb41af85f9037e 0x1cd4320876d0ede 0x36ac33d86fd0e66 0x93447784791b5a)) (q (w 0x1a3c0728a3d1332 0xa8c52d87d114b2 0x2734523876b1462 0x183652a8133139e) (w 0x2f0c3b6cb0b0aed 0x1dac518860d140a 0x273c5238213149e 0xf6449c42138266))) (q (q (w 0x1ac0568bf5087a 0x9c46f78aef00a6 0x296434787ab0602 0x93409989cf148e) (w 0x266410982ed06ce 0x183651e88ef14aa 0xfe42ae86270cfd 0xd5c1ad8e350f56)) (q (w 0x1cb4398807f0e9a 0x28f452a824d0c1a 0xfe64cc821306ce 0xc72306c7411ad1) (w 0x2c44566868f1abe 0x1a0c4488a7514b2 0xe8c3068a4f1786 0x4cc4e783f914b6)))) (q (q (q (w 0xbb45028a650832 0x374c4d98a3d11de 0x84c52a824d06ce 0x1a0c3db43f99332) (w 0x9ac1a58211149e 0x39452c868f0602 0x299450283f91462 0x28f4109836705da)) (q (w 0x266452a89cf049a 0xd7a109c13311de 0xf341c6434b9b82 0x189e303898287f3) (w 0x30d441b8d950271 0x1dae18f881d14f2 0x1dbe3aa8e870cc5 0x4540ac800704f9))) (q (q (w 0x21405083ef026a 0x202c409882f05ca 0x1afc2de87ed10a6 0x140435b82c709aa) (w 0x10843b1876517d2 0x30d441b889d1ade 0x205440e8a790712 0x1e1d681d1063e)) (q (w 0xd7c0ad82490139 0xb9409280d3013e 0x204c3958461088a 0x214c2a7854d03f6) (w 0x1afc2dd85bd0f7a 0x1adc1f482c709aa 0x10843b187650a02 0x74441b889d1ade)))))) (q (q (q (q (q (w 0x1e6a08ac5850a42 0xdfa13ec7530dee 0x305457b81590d3a 0x6a416384d50b7a) (w 0x10843b1876517d2 0x20dc44e81391ade 0x29e402a8389186a 0xc7c5648815103a)) (q (w 0x5662be83ad03a2 0x101c187834b07f1 0xeac1cb892d134e 0x6c70242e58e96) (w 0x36ac203830f1296 0x13f4252899508b2 0xce45c488670c32 0x181c61b813917c2))) (q (q (w 0x158c51181130bf2 0xe5423c86911692 0x14842c28e5f0afe 0x1fd423f8e628697) (w 0x322439e84070862 0x264c4998955135a 0xeac1ca852114a6 0x14062bf83970752)) (q (w 0x1ece2978ca31949 0x153c22c873d143d 0x35430387b30a9a 0x1a441a585631446) (w 0x14842c2850108f2 0x7441cb83a90756 0x9346dc8d2c8697 0x32f446d81d68a03)))) (q (q (q (w 0x1ce428088b912fa 0x1d047328c070e96 0xe54297868b0c72 0x30da0ebc3970756) (w 0x1a0c203830f167e 0x1ede52589af1402 0x1fb6203830f06bd 0x7442bf824d0f6d)) (q (w 0x1b443138bcc8f6f 0x1d2c39e877d0dca 0x25f448d8cbd127a 0x189e290852f132e) (w 0x1df42ad898315fd 0x1cf42f58b8d0fda 0x24d44ab89af0e96 0x9343db80d514ae))) (q (q (w 0xe5c313852103ae 0xd2c1ca83ab0752 0x11fa0ebc2131472 0x101c7318c0b117a) (w 0x1d2c39e85eb0862 0x294c4998955135a 0x1b940b18e8c8697 0xc3c3be83f9117a)) (q (w 0x1d2c39e85eb080e 0x291444689511352 0xe5c313834b03ae 0x84c1ca83ab0752) (w 0x30220ebca390a42 0x35406e8e870f66 0x1404380876b1996 0x30a43a08c070cf2))))) (q (q (q (q (w 0x84c099868b0c72 0x3743d943f9849a 0x1cd43208d250ed6 0x397c5a4867b1446) (w 0x14842c284790d22 0x1a0c5004431849a 0x2d5c4ab46d19496 0x292c49a82190ca2)) (q (w 0x21bc0998c09089a 0x15fc36887491112 0x24d23bec2130e96 0x295c39e877d0bd6) (w 0x3744488acd063a 0x1b44613874901aa 0x15fc10983f90862 0x3a321fcc99503a2))) (q (q (w 0xfe452144318bce 0x75e51c81d714a2 0x28dc51d824d05c9 0x1e743bc42e5931a) (w 0x1fb42b0881887f3 0x1c9c39683f91362 0x2f9c33c867d0f66 0xd2c126868f0df6)) (q (w 0xe5c17285210c4e 0xd2e1ca83ab0752 0x10341df8bf117b1 0x1e746c8867d1aea) (w 0x263451d824d0e96 0x189e34786fb09f6 0x1b6c008823f04d9 0x1c8438d82270162)))) (q (q (q (w 0x39743c883030c0e 0x15643cd477d8f3a 0x1ecc210854f07d2 0x224406a80dd1076) (w 0x7443418c2b0ed6 0x1df45228a4d1406 0x1c9c39687350c72 0x36b433c867d11fe)) (q (w 0xc6c1268ce117ce 0x1bec27d81330696 0x84c31385210d1e 0x17e45f88d448f6f) (w 0x36443c88d7507d2 0x263c4cb874b0f3a 0x1bec27d87b713a2 0x4cc109834b0d1e))) (q (q (w 0xc7454686568f6f 0x255422686b50432 0x145c5ac84ad0e46 0x292472e830300ce) (w 0x161434c8c891cbe 0x1fee290879d0e96 0xc7c2448ba51039 0x24cc06e8bb9184e)) (q (w 0x7442bf85bb0bd6 0x1d2410c8c1e9017 0x292436d868312aa 0x27fc4058d29169a) (w 0x1cf43ce857f0ff6 0x294c4c98a41146e 0x4cc0eb834b0f6e 0x140439c41d78426))))))) (q (q (q (q (q (q (w 0xd2e3458639180e 0x13ec3dbcce10ef9 0x272434786fb17ce 0x9343a5873d0696) (w 0x27044bf89cb0a42 0x84c18d81d7138e 0x340c1df8d2c83af 0x153c24a85528ff7)) (q (w 0x175c2f48e909017 0xefc39387331016 0x3545f3867d0cf2 0x28e4003868f0df6) (w 0x367c49687fb146a 0x282c4ec8a33049a 0x75c1d68213131a 0x31b46e880108ff7))) (q (q (w 0x181c3c487350c82 0x397c2b1867b1446 0x33e423c86911b5a 0x93429085851b56) (w 0x3542ae88b08f13 0x1e2c3b58e8706be 0x19e439887530eaa 0x1a2c31c8d2d0696)) (q (w 0x375a409c24d0a42 0x16f4446ca4b13d2 0x1d8c3b28c6b0536 0x2a74434831d0086) (w 0x22244478acd0486 0x2a3c07080d71122 0x204c3688c270e92 0x290c3c483ad03a2)))) (q (q (q (w 0x1fec3c488ff03ae 0x2232409c1330426 0x7442de804318d6 0x1d945218ca9075a) (w 0x2a74434831d0ec6 0x22244478acd0486 0x1d2407080d71122 0x204c3a086d1184e)) (q (w 0x84c099878911fe 0x26540eb87fb075a 0x1a7426a86c49027 0x1d8c3b285a10532) (w 0x2a741be837b063a 0x20cc41a838914e6 0xd7c4d583e90842 0x24c46fd855d0fda))) (q (q (w 0x14841d68a1113c2 0x38dc32587628533 0xfa42108835153a 0x24946fd855d06be) (w 0x74429083ad0d06 0x157440b45a19b3e 0x222441d8d590842 0xa642d087491122)) (q (w 0x7446cf876b01aa 0x123214cc521075a 0x193c246c26d00a6 0xbdc18e87630422) (w 0x25445668a9d0f8a 0x29d44488889111e 0x27ec51f86830e92 0x1cd431c84750532))))) (q (q (q (q (w 0x2f9c33e88ff0e4e 0x4cc12687890cf2 0x1a3c3fd81d7075a 0xa6610988130df6) (w 0x1f946a38e3913bd 0x14842c28cc308f2 0x279c18b828c8b43 0x1a763a988df0d8e)) (q (w 0x3a1c2ac87551c91 0x1a7471c83250a9e 0x328433c824710f2 0x18e464a8aad1b16) (w 0xc9637d868f0a42 0x1a0c3a48d8f1111 0x1d0419246c5875a 0x38406b86c51322))) (q (q (w 0x16844c2815901aa 0x26044c38d9f1236 0xa644e8898f116e 0x1fec409868f0df6) (w 0xa660eb82130266 0x14842c2845f1cc1 0x28c63e43258e82 0x2446c685bd010a)) (q (w 0x20ec4348421058e 0x204443088a31142 0x19343de87631846 0x1d2410b864b0012) (w 0x45453c8ad7063a 0x1c06a80e101ae 0x16141928e5f1492 0x27944708993075a)))) (q (q (q (w 0x74451b8521142a 0x1d4c46f40078afe 0x16ec2a98e870013 0x38642fc860715ca) (w 0x2463a085210626 0x1ce466586b11d0d 0x18f4111820f0cc6 0x24442b82450622)) (q (w 0x29243a086951b16 0x35407080d70d8a 0x1c19189ff02b2 0x15fc0e8852114a2) (w 0x279450a8e8b146e 0xa644c988e11482 0x75c3af8213075a 0x24637d89c8800f))) (q (q (w 0x45634586390cf2 0x15746924299849a 0xe8c4cd8d5b0fda 0x85c2de821c8c97) (w 0x1d8c3b286b701ae 0x19e43258c27063a 0x1bec27d8ce10cfa 0x2a7410d89c90d1e)) (q (w 0x22444448acd10de 0x2714341874914ea 0x9343c489b90532 0x271c4e0897f0afe) (w 0x26ec4da88bf1386 0x1e10981d7000e 0x75e1ab87311d11 0x263412683fd06ce)))))) (q (q (q (q (q (w 0x33a10bc0070426 0xd5a067c795036e 0x9341fe83670a02 0x20f446d80ce843b) (w 0x39f439c8bcd0c0e 0x1e843a58b7b1136 0x301c10e89971172 0x148434586390e82)) (q (w 0x19ec6f78db8819f 0x8fa10ec735049a 0x345c13485e70022 0x7dc303855b015a) (w 0xf5c72887950876 0x1e2429087a116f6 0xd5c398872b1882 0xd7402681270c52))) (q (q (w 0x295c1b3824d07fa 0xd9c1ab87311d06 0x4cc18d824d07fa 0x84c0038217019e) (w 0x8fe3038da4819f 0x89c364879107ee 0x1a3c37d8d910fbe 0x1d2c39e89950602)) (q (w 0xc6c06789970f42 0x33e10b80070426 0x9a445680311a15 0x1d9406a82110b76) (w 0x2a7438b8c27063a 0x1d244488889159a 0x1cc43148e830da2 0xd5c02681270c1a)))) (q (q (q (w 0xd9c1ae8a651ba6 0x4cc12683fd0f12 0x136469188788533 0x25f449e875707ee) (w 0x156e1ca83a3076e 0x2a7418e8e410ec5 0x16f64488889159a 0x2f3211fc23f0f21)) (q (w 0xd54363823f0eaa 0xc0437d87df044e 0x32846be89950f4a 0xc6c34586390e82) (w 0x1a0c53a423f9172 0x342d08e03130a 0x26444ca868f0df6 0x367c14c891b047e))) (q (q (w 0x84c099857f019e 0x290a006c217000e 0xd9c1ab87311d06 0x344c7824d07fa) (w 0x1992006c0070426 0x11a411a80110d9a 0xd6439a831310ae 0x207461a81390226)) (q (w 0x3740e583b5063e 0x1e5449989550c0e 0x1d2c5bd83d71cfa 0xff46208a370f42) (w 0x374a067c74106ce 0x85e1b38883009e 0x1a546e586f31af9 0xc9452883010bea))))) (q (q (q (q (w 0x3a2c10b89ad0746 0x84c09980cf14a6 0x1c4c98367146e 0x33e0068a410afe) (w 0x1f5c34087e908a9 0x16142308057095a 0x7c029852f0902 0x18542dd8b4c803f)) (q (w 0x195432984850d6a 0x2d400f89ff0482 0x13e442b843b013e 0xd6402783130c52) (w 0x4e40898b3706ba 0x206c61a88691516 0x86418f8ac9103a 0x182406e81cb076a))) (q (q (w 0x1e5449989550bf2 0x1d2c39e8b7b07ae 0x31042bf8a370f42 0x7e4c9836707fa) (w 0x255455986bf1795 0x1e94180843507aa 0x85c4d683a314a2 0x292400f8a531d16)) (q (w 0x29041fe8367019e 0x84c003800d1326 0x2eb43c3877a800f 0x57c1c880c3055a) (w 0x3629483171c2e 0x7e17a86e513d5 0x58c44a822d113e 0x348c1c68c0510c6)))) (q (q (q (w 0x269418788cd09b2 0xea41cb892b129a 0x33e1ca89bf0756 0x272211fc2e51381) (w 0xec0b7406180c2 0x2dc14784a7119a 0x1bc03082f50166 0x49c225809d00b2)) (q (w 0x1cd4320835f024a 0x36b4511867b0e06 0x84c3488dab08f2 0x157c731416f849a) (w 0xc843a48be10fda 0x1a2c31c873b1a5a 0x267a14cc24d0426 0x2a143f68c571a92))) (q (q (w 0x1d2461b88890226 0x7441cb82990da2 0x394126857f0426 0x84c3af823f1392) (w 0xe8448f42998266 0x23345bb82ad9336 0x27403082f5051e 0x288c6d5839502de)) (q (w 0x19041098dad0e06 0x19ec39a835f024e 0x3014126869108f2 0x1a4423c867b0e6a) (w 0x1c12680cf0532 0x3644099875f047e 0x17b45e640cf8426 0x33c4ca416f8bb2))))))))) (q (q (q (q (q (q (q (q (w 0x2692067c2131b22 0x182172c9bf072e 0x1ddc2b586eb05ea 0x1ccc39a86410806) (w 0x19ec37d87850f1e 0x11e46148dad1446 0x147c12686911b56 0x2f9c3db43218426)) (q (w 0x1a3c37d879d1b5e 0x15fc18d83210532 0x4cc3af823f072a 0x101c17280e5049a) (w 0xa660038213019e 0x5443a83971609 0x101c14c80130016 0x21e214cc0cf0426))) (q (q (w 0x37ac139816f001a 0x1a4423c80671446 0x2e6c03a82f509b2 0x844631400d9172) (w 0x4b4341844f04e6 0x302c70b819d1322 0x57c1c8828702de 0xbd46f58879062e)) (q (w 0x2642096c98500ea 0x1a0434587490eda 0x2e6c0068985025a 0x246c49e897d09b2) (w 0xeac1d4839701ca 0xdd44bf88b91316 0x1d7c11f80cf0532 0x1c10981330636)))) (q (q (q (w 0x28ba006c3950afe 0x30da067c9bf075a 0x44c136812d8d02 0x1fb417a822d00b2) (w 0x2d944d8889519c6 0x15fc0e882a3072e 0x1d4660416f81ca 0x227444a876105ea)) (q (w 0x8445db899b1282 0x170c3e68cdf076e 0xc6c0b789cb05d6 0x14cc6d983950426) (w 0x5be00380cf01ca 0x5447582a310e9 0x26c214cc0130016 0xc961518321872e))) (q (q (w 0xd564e58cdf1335 0xa640b78407064a 0x34299824d019e 0x3600382130636) (w 0x1d2c3ab8e6506a9 0xc6c39687250e5e 0xbd463d801082df 0x215c44a8163045a)) (q (w 0x1fd46918c05071a 0x26b42168407061e 0xea41cb893312aa 0x264c70f82a30756) (w 0x5bc0068a2b138e 0x360038213072a 0x28b214cc1ab1829 0xc961098d91000e))))) (q (q (q (q (w 0x108424380a11901 0x309c213802318d6 0x3940e88b7f1872 0x29e441b8869186a) (w 0x2cb440e8aa918ae 0xc944e480238afe 0xc961098d91001a 0x1c4bf80231315)) (q (w 0x18e43be4355801a 0x1bec5f38ce10cf2 0x2b5c3a48681145a 0x7440498421106e) (w 0xc6c4df8a251612 0x934006857f000e 0x103420783e90e96 0x24e1098355064a))) (q (q (w 0x190405b80610ad5 0x1bec3c787330e6a 0x36b4033867b094e 0x9343488dab08f2) (w 0x113401189c10e96 0x2cb440e8aa918ae 0x147c2bf8093001a 0x1861aa83250426)) (q (w 0x15dc4e28c991391 0xdd62bf8c57089a 0x19ec3c7804d0871 0x1a4423c8dad00c2) (w 0x270455483751372 0x24c5968023103a 0x9340068213064a 0x1bec516406186aa)))) (q (q (q (w 0x19e2192cdad0127 0x28a434586390126 0x56407080d70d8a 0x2754468832513ee) (w 0x8c5178a25140e 0x84c12680611caa 0xd54006857f000e 0x28ac01189c680c3)) (q (w 0x36003800d00c2 0x2254116801f0021 0x1fd4602888502c6 0xc3c69184d9071a) (w 0x29144a889a9080e 0xeb41d48397125e 0x270c1ca816f0756 0x18e43f5401f931e))) (q (q (w 0x1bec6d6867913f6 0x93400f8a430d1e 0x345208a33131e 0x2692006c0070426) (w 0x269a011ca2f0746 0x35e2030ca3b0746 0x10bc6b484330da2 0x8c072806105da)) (q (w 0xc4c7418c450f42 0x44c026872b0e62 0xd9c6e9835d06ae 0xe54099824d07fa) (w 0x1866c889948047 0x25f41d081911235 0x8c1ca806107ee 0x1c109800d0afe)))))) (q (q (q (q (q (w 0x22741798cba80c3 0x8445db893d00f2 0x170c3e683b70ab6 0x1844cb8e8f05d6) (w 0xe54011898b01ca 0x15fc00680070426 0x37461a813880c3 0x84418e8c21103a)) (q (w 0x10ec0e180ad04d2 0x6f41ec8629013a 0x1e846ce8795188a 0x13408980610afe) (w 0xd9c1ab873106ba 0x934109800d07fa 0x311c2e18a568127 0x3a0c0498a2d01ca))) (q (q (w 0xff41b383570e62 0x340038213049a 0x642049c0610afe 0x17144cb891b07b2) (w 0x262c0728c470b86 0x1c2bf80610126 0x35a43f54061801a 0x13439582ed13f6)) (q (w 0xd741ab8a650046 0x9341fe83670af2 0x184519898f144e 0x3400382130266) (w 0x4c00588568047 0x1e843a58c4480c3 0xe8c10b89ac8127 0xe540498a531d16)))) (q (q (q (w 0xff41b38c4100c2 0x24cc1ec809281af 0x311c2e185c514a6 0xd9c620806101ae) (w 0x2904072857907fa 0x340118a2b1326 0xaa2003c213000e 0x8b446588590a1e)) (q (w 0x6740b1815f108e 0x22540f482f500ea 0x256c4d98b8909b2 0xea41cb89391c9e) (w 0x184447789cd0756 0x283a006c75f072a 0x1bac0d0819d1a5e 0x18cc28780b70156))) (q (q (w 0x624535877b0e76 0xe5c48e40238bca 0x147a049c2ad0756 0x1034203879f0046) (w 0x24c0c48729192e 0x101c38086fb05ca 0x18047398b970f22 0x340b7879f047e)) (q (w 0x1c099831b0ebe 0xeb411f400d872a 0x87c13640d79382 0x10546ea80b1088e) (w 0x19a404e8a6b05ea 0x2e4a070c5df0e06 0x101420a84470162 0x147c1a68a6b05ea))))) (q (q (q (q (w 0x49c070879b081a 0x14841268565024a 0x397c30085831596 0x287a0acc5830a42) (w 0xbd40b180b90a1e 0x22541c6807900b2 0xe5c4d8830f19c6 0x142c6d983951396)) (q (w 0x45c726899a8427 0x29ac1098cdf075a 0xc6c3cd87010e06 0x142c0ac80cf0c02) (w 0xc844e540cf9b66 0x337c1d6899a8427 0x33a109c31b0426 0x84c203830f180a))) (q (q (w 0x345df816f01ae 0x2f32006c0070266 0x2d8c39486e51306 0x25f438085e50312) (w 0x1e444c5891b127a 0x39cc1d583a9072e 0x1e7c06b897f0c02 0x1c099831b0e96)) (q (w 0x14cc0068999072a 0x101c5cb400d801a 0xe5c3cf89ad019f 0x1c0b789c71c3e) (w 0x264c0068a55146e 0x1904692400d801a 0x1cf42c185210e72 0x184442740d78bba)))) (q (q (q (w 0x293c2bb8a0482df 0x1de410bc73b1b56 0x72449c83cd02de 0x16ec61a8aa90272) (w 0x15e45968c47103a 0x44c06b8a3101ca 0x934003830f06be 0xd7a11fca3d11de)) (q (w 0x1cf4682873501ae 0x1a8428382a881af 0x11e46d684a517f2 0xf8a156c5890d22) (w 0x17f429385b902c2 0x1b3433182a91b62 0x293c34586390dbe 0x1dd41568a050aee))) (q (q (w 0x2aa462b844d042e 0x311c0b7881d0b76 0x28c40728579165a 0x1c18d823f01ae) (w 0x2734477824d001a 0x5bc68b40d7947a 0xd2c320844519f2 0x14846828d430a96)) (q (w 0x1c2ee873d0b06 0x19e20b0ca3d11de 0x18e469486cd1802 0x28142bb8a4f0d16) (w 0x85c2268775055a 0x20742dd8aa918ae 0x15e45968c4702de 0x35c0b08a3101ca))))))) (q (q (q (q (q (q (w 0x28f4126800d000e 0x5145768a3081af 0x1c51e80d70fa2 0x1bac26d863281af) (w 0x28e20b0c3e114d6 0x1e7c3a58d91172e 0x189c51c416f800e 0x4cc18d8e73042f)) (q (w 0x85a11fc0070ebe 0x2bc433d42ad8ebe 0xb962c4869108f2 0x222437086d10e91) (w 0xbae2bc8b2d14e6 0x8d46d885011b35 0x93434586390cc6 0x2c00a801c8643))) (q (q (w 0x2a1c19081610026 0xc6c3ba877905d6 0x1e4437d8701081a 0x1804172874b0f3e) (w 0x311c2dd8007049a 0x2aa462b844d01ca 0x5862bc8b2d103a 0x1bec0b0873b1cad)) (q (w 0xb943a5879f0f22 0x2aa4003824d0c02 0x1bec5168b2d103a 0x8fc15686010f22) (w 0x35c3a5879f02de 0x349206bc00d000e 0x18fc32082a90bb6 0x11e45e2867b17f2)))) (q (q (q (w 0x5862c188ef0d22 0x84432784750919 0xbdc18e876317ca 0x35643e2895b0d1e) (w 0x29d452c8acd153a 0x1a0c4488889111e 0x14841268a4f1786 0x3a5c749416f947a)) (q (w 0x1aac2b285fd047f 0x323c3a08e3d0cf2 0x25140b7868b0c72 0x160c2908161140a) (w 0x93400381330636 0x32cc4264161947a 0x2ec6b8813b038a 0x36c44ad84870ed6))) (q (q (w 0x199c3308a050e56 0x293c31c8c290cba 0x1d8c22686b50c92 0x30d4554889d18ae) (w 0x29e42e585bf0d02 0x2cb46ab8c27103a 0x58451880e50af2 0x28844e68a5b147a)) (q (w 0x35c126800d13e2 0x29dc5de809c82c3 0x3a4a0b7c5131aea 0x35da156c75508a6) (w 0x1e8c0b742af855e 0x13ec33c872d1472 0x1bec51c416f8d22 0x1c220b7c16f05d7))))) (q (q (q (q (w 0xefc51c83218d1e 0x3a620b7c16f064b 0x18fc69283558b9e 0x148472f867919c2) (w 0x2bcc49b43758b06 0x14842c180d501ba 0x177c7378630876b 0x4e40e181c9126e)) (q (w 0xed418f881d186a 0x15940898a030b02 0x1c30085830a42 0xf5e6158a00876b) (w 0x9341ba86810d1e 0x160c2908d591112 0xab422343d9800e 0x4945658c070696))) (q (q (w 0x14842c186010aca 0xab436883d6855b 0x1c0437d86690cde 0xed46ac888907b2) (w 0x1e2429085651596 0x1c0b786010b06 0x1a3c4e4416f849a 0x2444e0824d06ea)) (q (w 0x18042c185210aca 0x34003816f1382 0x19e2048c16101ae 0xbac0b7c67f1062) (w 0x3740ac8934855b 0x160453a8c2712ae 0x295c5008a4b02b3 0x1c9433c8d770d02)))) (q (q (q (w 0x1d041568789000e 0x93406b80910e4e 0x295a1bac161001a 0x32a44a943b58df6) (w 0x2a74498876301c2 0x30ac613888901ba 0x1b4400389fd0b02 0x56450040e18df6)) (q (w 0x1bec36883b501c2 0x397c092812706ea 0x160c3c485651596 0x3400382ad0c02) (w 0x1c9c0b080d7049a 0x2443a087290e4a 0x28d41758ad48123 0x227462b87630c92))) (q (q (w 0x309c40e8a791552 0x289464980e5165a 0x1b42070c1331476 0xaba0acc681055e) (w 0x39451642ad8d1e 0x15e466a42af984e 0xab40ac82ae85d7 0x180417282eb15aa)) (q (w 0x1ff20acc00701c2 0xd7c05d89af07d2 0x44c3958db10fda 0x4ec32e8667038a) (w 0x113424386b50aaa 0x2aa444e8c570ec6 0x172c2df8389186a 0x309c40a881d14f2)))))) (q (q (q (q (q (w 0x3945968c47133a 0x28b450c89e91402 0xbac126868b0c72 0x2ec36882ae8177) (w 0xbac0ac86fb14ae 0x1c070860105ca 0x4544e240bb849a 0xb9455489b90aee)) (q (w 0x27045968601103a 0x58404880bb137e 0x34003824d01ae 0x34443a98bcc8123) (w 0x32c06187391996 0x14843a08c0710f2 0x35dc3928d588177 0x1a0c3a489951112))) (q (q (w 0x19b433980bb1322 0x299c29082470cea 0x160c5658479130a 0xab2065c98d0c02) (w 0x32c4ca80d78df6 0x265c565847912ca 0x26343008e730b06 0xc6c099800d000e)) (q (w 0x1e42065c0911332 0x2652070c74b0f3e 0x2aa462b844d1932 0x342bc8b2d103a) (w 0x45604880cb1316 0x1c940acce751329 0x265c3b186b50cba 0x1c3458639022a)))) (q (q (q (w 0x29e444e898d1332 0x20745548c57089a 0x262c2bc800d165a 0x2f3208ac0910196) (w 0x2fe451184a50a0e 0x26142c4869108f2 0x113408a89910aee 0x2cb440e8aa918ae)) (q (w 0x32c4c6898b0af2 0x3400380911332 0x346413287228123 0x1d9c22686b50cce) (w 0x144c31685bb0a6e 0x1dd2065c6950b12 0x36bc2dd86450d9a 0x10340728579188e))) (q (q (w 0x1cec0708b971456 0xc6c3a5879f1ce6 0x28dc300800d0266 0x2444c9800714aa) (w 0x369c31d8c06822b 0x15442ed85cf0216 0x117c27b869711a6 0x2b2c2b28323024a)) (q (w 0x5862c185210e82 0x294419187a30195 0x8d411188571c32 0x1d8c22686b50cce) (w 0x1a04554889d18ae 0x2cb4613881d14f2 0x58451580e50af2 0x4cc18d811514a6))))) (q (q (q (q (w 0x295451b8601001a 0x32e0488993000e 0x4c208ac09114a1 0x144c5f8862d0b9e) (w 0x49c08a87a30d32 0x2b2c72f85650646 0x28dc30085830a42 0x2444c9800714aa)) (q (w 0x18b42898a50822b 0x4c62c486010f3e 0x294c61386490ec5 0x15dc62b89ff0262) (w 0x29e42dd8aa9113a 0x15e45968c47103a 0x292408a8a2b01ca 0x24451b8a550196))) (q (q (w 0x8fa006c007001a 0x344c3a087530eaa 0xd9c62987948123 0x4a2065c24d07fa) (w 0x15342f880c303be 0x19443b3844d0b76 0x206c53c8a8b113a 0x18042c185210aca)) (q (w 0x7ac2ef85f081cb 0x181470341158b06 0xd9c065835d06ae 0x2de2098c24d07fa) (w 0xbfc2fa41618b12 0x37c47148645155e 0x36dc3958e2883bf 0x1a2c6b48db10de6)))) (q (q (q (w 0xd9c1268a6505da 0xe8469a8938847f 0x2812132c8ef072a 0x99411f8a4f1586) (w 0x28f447782ed156a 0x374c4d980070266 0x26641b38a55049a 0x2c431a423f801a)) (q (w 0x18a45318def00d6 0xd9c1268565024e 0xbb434786f3155e 0x34542fe82a880d7) (w 0x2f9c3798aaf00d6 0x160c2908a590d1e 0xbb455a823f1462 0x266452a8a3d049a))) (q (q (w 0x34003813311de 0x1e9c098898c80d7 0x265c1dc891a8263 0x1e9c18d8187022a) (w 0x8c1d0891a830f 0x1bec1fb8b7512fa 0x3845cb8d9d0e02 0xe5445c831b0e96)) (q (w 0x180406581871316 0xbcc53440238f4e 0x25f449e891b07ee 0x265c1d183b70772) (w 0x1e9c30080cb0046 0x262c56189908047 0xc6c3a58e731686 0x18040658161130a)))))))) (q (q (q (q (w 0x1ac09880230f4e 0x61e0998007001a 0xc0434786b50fbd 0x1a0c18f899501ca) (w 0x24448d899101ba 0x261418d8521022a 0x61c4cb802302c2 0x4cc09886010196)) (q (w 0x3403580070f4e 0x264430e89948123 0x2cb440e8aa90aee 0x261401180911316) (w 0x4c430080cb02c2 0x1c03587a70266 0x1840ef4023801a 0x1e6462087310ea6))) (q (q (w 0x18041fe83670f2a 0x1e9c0118a371326 0x1e003800d00d6 0x29f2006cb6911f5) (w 0xa9c0a540238d16 0xd741ad821d1aa2 0x18602e836b049a 0x1ae227856f0a61)) (q (w 0x74a048c1e102a9 0x19404840cb838e 0x2461918c5a80cb 0x37611a806f007d) (w 0x3966fb851f1525 0xeb42e18a8300d5 0x27428f8c8c822b 0x586127867a8263)))) (q (q (q (w 0x1c6a0c3c7551d0d 0x71e38c80b7816e 0x18d20e9cabf0981 0x97c72e851303de) (w 0xc8c2b285210e5e 0x4842c586010ad2 0x1cd4381816e83bf 0x9341b580e5013a)) (q (w 0x8fe5f88a6282df 0x1cbc1ac878d0ac9 0x446d4425f8e62 0xab62eb8e8684cb) (w 0x4400c801b1095 0xb960f0809c855f 0x27217fcb6b063d 0x53c0aa811f00c6))) (q (q (w 0xdd600c887a863f 0x9b44f586751291 0xfa421043a185ea 0xede125809c876b) (w 0x7841d085610299 0x5f20a6c09500c6 0x3ec0a684f50bd2 0x5f60df8410829b)) (w 0xe863aa86070f21 0x19da1dcc68f14e1 0x1ebc7910ab2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,434201),(4,9408897949412680679602),(6,9298023787845046935576),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,131952268165252),(15,77077544405106539790573621),(17,73752998423703005301096581),(20,128654404575399),(21,574464631271698234794514161798),(23,22838394147670992534588661047346903572227323732101),(26,9445872508951938695356),(32,89070240825351),(33,1261056276323049479),(35,19730382887),(36,2670663),(43,1188989885118226436),(45,8560262140434175893637),(48,70126220757653400461557893),(50,65289410679056260041703569),(53,12544240887017348177993),(63,17181942011),(64,633902378027315074980767858822),(72,5213210687079719432559545602728089),(73,864793393506000949),(78,95668115996806),(82,604171565474009035496089600028),(91,77380144857966264442298513),(93,42373848451717090907821429133518586007),(96,1878015339741216787),(101,28683051324940164433772900356454221709132165070852),(103,77380661420837475383206071),(107,9408924972110761877670),(110,69218235003760929485684869),(112,1148557009174143198),(114,9408668240540568068240),(136,35893456212645044486814573693890527364),(138,37782658542155949037592629),(139,435807185773713844138603446325),(148,819742003801809042),(149,963857191877664914),(150,8596579072709723602964),(151,963870386419859607),(152,631414406587574302241830600838),(162,16980598933),(163,131403183644834),(164,16980599013),(166,57676790736127132628112053722465337912079364667785068029782882296440330363033),(169,7969817686545936883848),(172,9408965504507408212150),(176,8560329705973257527459),(179,986391685037916307),(183,631419243397657394184576958598),(187,102815948365981),(189,9445602263833614090400),(190,8228112653018759348398),(193,68010268698602296885641361),(195,9408970009756571443397),(196,77380587606839580968591445),(197,8486502191235264479382),(199,14462598659850004201478),(200,106115490037917),(201,8744815141316982169778),(224,1153061708514549950),(227,9445818464107210014865),(233,5192853998655858937025155539542150),(235,631419243397702447775117402278),(239,5192928284125676323894365223329926),(241,7121298999746791448729),(254,8560194574893215678609),(255,1860009738398629923),(259,9224471030624521855139),(265,1135012671696379957),(267,140203236442236),(269,13134550210372683866117),(270,8560329682882506678448),(274,9002848878664410996797),(275,9445818464106941358256),(279,9003056070092773687469),(287,72846303856306408943321222),(288,900820541996081253),(289,3547417),(297,604184865318240770799881592965),(302,1085464828586475654),(303,77078282238853341443973270),(304,8449442049557982896265),(306,77077655090088882575163550),(307,12544200349672429264915),(318,1148550411903025342),(320,8080529691580627828893),(324,12544200349672429494297),(332,28714866191681607038009350),(337,4612122914324849532953),(339,105015240040582),(340,139653681987788),(342,8634107672321068671133),(343,1053967671761666148),(345,72543814273084859612110913),(350,84628054283725385901482004),(351,1139516821214765219),(356,229256563884124),(359,9445818464107209556073),(364,46850487610450562513330229),(366,309516445619311729872514547757),(370,6420192104062886551686),(372,5071142200200959281524266887250066),(373,116561655046169),(374,8523364146487569604742),(376,100067706298500),(380,819754649058033810),(381,8449599694786998206597),(383,3247009800328629886996),(399,534855083523274098506038673542),(400,1148550411634393254),(401,15436677319),(402,1148544912935420070),(412,3449113),(416,846777897163456660),(421,75566866777479715980198071),(426,8634089658472852021461),(442,70730204146695338711875608),(444,1135036313747824852),(452,3383611),(455,855787295844155546),(457,1148520721598988442),(463,3121433),(464,1153061708313092311),(474,1441256888481579040),(475,1040423333747884166),(476,9445818464107210006701),(479,14362935495),(491,5192928283521508593526226359623895),(499,9224227824150619988131),(508,77078356178967970356887740),(513,9445872513900344877244),(514,828757450333233285),(536,76473192175779618567659616),(543,89070240825411),(544,1531272257522393108),(545,15436792007),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(552,1012660644502643295159494787078),(555,14647165196274395291652),(557,9003096601389707141321),(561,73753035317191153861034117),(565,1026937276964864197),(566,954875284611965060),(567,1026932878649892996),(568,1026937276696404100),(569,1026937276964839556),(571,192420910940190),(573,89070240825423),(574,1008928926708973726),(575,1053968771944571042),(583,812120101421584147896101642248),(584,812120101421584147895967424520),(590,119311374540937),(602,14942340130748496445506),(603,869299743725289516),(604,923326993851793540),(607,8523395679932774949014),(609,986377388634980484),(610,1148555359906414687),(612,128657491853447),(615,1531272257522475028),(616,7969822189595405746312),(620,127006143783075),(627,65893984296366659362726035),(628,1715930838636208196),(633,24562753582),(634,1008921229187940496),(637,130857454854279),(640,1040457420286353540),(641,200569863221943473470368251910),(642,1513262256791060496),(650,8707709976289488380037),(653,6936768500367971164203),(654,959370087072440467),(655,1148522920622030982),(661,9224471039423366471827),(662,981902380739747986),(665,1135012671427944501),(676,9002857885317668946084),(677,9003002018649834406021),(678,990910679573102740),(722,1932095923363209242),(724,77380661308244735987212448),(734,933480542656493918422699573301),(736,1711436583984922653),(763,56825896815999337094086801),(765,1031434827734499481),(773,1053968771944571045),(775,963871487609299096),(786,67103352950426848959185046),(788,106114751643782),(802,1080995317913796782),(813,604185167217784900915444359316),(821,4612082381927800348697),(824,9408965510005838848190),(846,347128062019668507698468153847213293060243),(847,1860047126492176426),(859,1711436585059000380),(862,4949452701291341407418559786696836),(872,131956697792617),(875,8892375604548790034605),(884,1135039063399366828),(888,140204578537530),(898,1139531116543770772),(899,1040457422299799716),(903,9298235503766375211185),(906,37782510927670961775222804),(931,123155503587413),(942,5152356034858662106358754508324996),(951,5172635968584006336684446965211300),(957,1153060608667254972),(959,1387177408666705940),(961,636378257774015594384877756566),(964,9408879927317589729463),(971,633902377990552192322054316206),(982,141304224292960),(984,14499438098204019703812),(985,1053963823134769180),(988,14352044320389790793794),(989,14794640053176776130566),(990,14647012050793696116740),(991,1058448727910678691),(992,1896038535417593891),(993,14794766178158820032578),(994,3514697),(995,628940037776913479627451900052),(996,15089787958356128956422),(997,1031430430157873330),(999,70126220906306276448305305),(1000,16980598869),(1001,73751374907537796214587549),(1002,23576710020813959689478148),(1005,3219725),(1006,3350797),(1007,77077913394053208803385520),(1008,77380661380305079072645321),(1009,3547437),(1010,8781695141208057897161),(1011,1035927430970384412),(1015,23575750718060684598444038),(1018,8670825501939333521581),(1019,828759099600601125),(1020,7121271974300132548756),(1023,3547421),(1024,14499618272979467206722),(1025,3252551),(1026,1053962173800874068),(1028,3350823),(1029,73752592523266994701131924),(1030,3252585),(1031,23575861470594266571079686),(1036,1148548761762881719),(1039,1076457628526428294),(1040,134706349531311),(1041,1711436585125814331),(1042,144294678971646624732516993322805295824902),(1043,9224218816401341014189),(1047,3350847),(1053,3547457),(1054,1139532766214004890),(1055,900808995714924616),(1056,141304359002208),(1057,774708206148550700),(1058,267426484283590783378655854660),(1059,139648849559684),(1060,7932955736791659724947),(1061,1026909785281298532),(1062,14610298737421724516418),(1063,17249050720),(1064,729668911339962396),(1065,15053020595190753755202),(1067,126454710026372),(1070,8560248627436069265541),(1071,117658617004164),(1073,954852191243370580),(1076,3514721),(1077,810737003167514676),(1079,3416421),(1080,3449189),(1081,1711436584052023349),(1082,864780198695960640),(1084,100066430959748),(1085,729666712316706840),(1088,1134996176338190460),(1090,1008895386771816544),(1093,207266331197500),(1097,1085478023464272017),(1098,75564763632451740893315206),(1100,414377898519330841),(1106,75566534542408513138040986),(1108,229256563884092),(1110,990909029164671124),(1112,1130522268021588116),(1120,207266331328572),(1122,1058449279075770522),(1123,8707894651364685938852),(1124,9408708775686597656730),(1125,7674638256168252833925),(1126,1148521271623344298),(1127,9003078578194030895252),(1134,564532698138107373520033136656),(1151,123158725328985),(1154,574473094970082794893887996036),(1169,117661167190105),(1172,1053962173263609884),(1185,425883413369146834369548369936),(1186,139651399745625),(1189,1053962173263740972),(1202,109963377836121),(1205,1053962173263806516),(1220,959372835784401053),(1230,68725181423645),(1233,1053962173263855674),(1243,8264871011734195830873),(1246,1053962173263904832),(1256,123157517369433),(1257,869299743725060230),(1259,869298094323638420),(1261,1139511323186667673),(1263,1022438076189417620),(1265,3286111874179291240596150509764612),(1267,1148547663124029610),(1269,71333523232275341860118673),(1271,77077913344507014825640081),(1273,1130524467246309524),(1284,11806353092076257116185),(1289,1139541013557887076),(1291,1697925785505669180),(1293,9445746397716005126177),(1295,1135035763589218428),(1297,1148547113166889158),(1326,56523776100114064710279313),(1327,119859250946199),(1328,1058434982672908420),(1329,8892371076209278582920),(1330,968375087236694163),(1331,999917878827729046),(1333,1013405584475791494),(1334,8560284664479895593158),(1335,76473560944007563097555092),(1337,3416373),(1338,4612154448319877652525),(1339,9445818464106941522065),(1340,3449141),(1341,995415928669397190),(1342,73753035317191152720199813),(1343,2150158270771006118228631549427716),(1344,864796144299327633),(1345,187475121897532),(1346,3416405),(1347,77076068507949713904205980),(1348,1711436584052072507),(1349,3481957),(1351,3837319119836950167584),(1352,1697892797807820832),(1354,77380144848955213675405457),(1355,9445602264933595521200),(1356,77380144799411771899379857),(1357,9003042533452146950292),(1358,3416445),(1359,3121473),(1360,176480005619772),(1361,37782510914149167978217497),(1362,1715907196317302816),(1363,584378427639960483573290868876),(1364,3514709),(1365,9002839869819446263941),(1366,9003096603039310323885),(1368,1049443179064344726),(1371,106390084249006641569333277),(1372,7859159751647963676829),(1373,75564874335441879278280861),(1374,10330793722806957973526),(1376,1711436583582269469),(1378,4612100397977322356756),(1379,1098981125563719828),(1381,999917878962200774),(1382,3547445),(1383,837764099160416317),(1384,604184865318429938479321612420),(1385,9224227823600461521050),(1386,130857387729062),(1387,3449209),(1388,139647171731528),(1389,106389051217824416216391709),(1390,139104127590618),(1391,972895731307823254),(1392,29319919527920164816945220),(1393,37782916796574630708518941),(1394,37782510954696409776357408),(1395,2892097),(1396,11843246596168608317472),(1397,37782916774043986845630496),(1402,6789226075724264423568),(1403,2150158270771006118235229424582662),(1404,1004422574141300882),(1405,9224471044370564792483),(1406,9445818464106941382849),(1407,139104127500461),(1408,134702322122836),(1409,999917878961709203),(1410,837758600931737658),(1411,7859114700806403817619),(1414,64382716314343088936083592),(1415,1391648023146627120),(1417,869294245496012936),(1418,9002857885867424555155),(1419,7859128224799693914259),(1420,1697892797807722528),(1421,8191327264457341984921),(1422,4462669911486872444990746554245260),(1423,9002857885867424587923),(1424,9003002020299303198868),(1425,77380587633871627650302125),(1426,1031427681110368419),(1427,66497856869815823421767813),(1428,1098981675520925859),(1429,574473093789347045242760659076),(1431,9297974263098257735804),(1432,9003002018100078518420),(1433,9002857885867424719011),(1434,11363577191111498047513),(1435,106115154436246),(1436,32644834507276465109377092),(1437,869299743993495686),(1440,574469467638996418572978274436),(1442,101167352012950),(1443,8560320698775009566884),(1444,8523368657784919367830),(1445,77078356138428424200396934),(1446,9445881522748867313884),(1447,1139511872942653613),(1448,8560329682331475583112),(1449,9445872513900344877253),(1450,8892375579808771711112),(1453,76473561187228334476247221),(1454,9003074085041173471428),(1455,9002853380617992962196),(1456,619026846056096037842839535750),(1458,1135001668459929653),(1459,8892375579808369000584),(1462,633901773675301922483006242868),(1463,828762948696826006),(1464,869297544769233046),(1465,131957100593356),(1466,1148524020670529670),(1467,837764093053476917),(1470,77380144853462115059105968),(1472,1139541013557887020),(1473,1148520721666203798),(1474,77380587633871626241007773),(1475,9445872508950931800237),(1477,815240603533221912),(1479,9002857885317668741268),(1480,77380661308241986201305238),(1482,9224362949183414984863),(1483,9445881521098324631742),(1484,9408979025751650787518),(1485,1148522920890466438),(1486,1139543212245663925),(1487,217903139096943700241056792596),(1488,9298167914030587977789),(1489,9297996750854388424749),(1491,1531277205324406809),(1492,631425589446589677585986584732),(1493,9003074085041038721187),(1495,8707908163813708046537),(1496,75564800543959785789448349),(1498,1445708812404367385),(1499,3449173),(1501,725165861937872960),(1504,3837377668281373466660),(1507,860289793879400594),(1508,9298226489421435977940),(1510,128657491853494),(1511,1387144423317872676),(1512,8523364151435908800665),(1513,25234210844),(1514,1008892082800304153),(1515,869298094323564692),(1516,5192928283521619269470572959350918),(1517,1153027620230865041),(1518,1085473624947933318),(1519,77380661380308928101400766),(1520,12483108922),(1521,9408924972660920434871),(1523,1085496718383702182),(1524,1711436584387575837),(1525,9445872513898734067869),(1526,73752444949314404688797829),(1527,9003096604688644874436),(1528,132503030710406),(1529,9003002020299303198916),(1531,999919528296767686),(1533,1085496718383702214),(1534,9445746397715198877729),(1535,846777897163366533),(1537,8191327264458147094681),(1538,104465887019143),(1539,1044961022799683717),(1542,959382729979379844),(1543,17249050688),(1544,797232802361991302),(1545,386269332112014665571836854288),(1546,23576378033472625478598662),(1547,9002880405515030405284),(1548,1153061707172241598),(1549,9335137999664684073153),(1550,9224241334949502181530),(1554,470474041341850409802881228946),(1555,468422743785119764),(1556,1040457422434017446),(1557,206715165941785),(1558,7932928714643804045465),(1559,206715166138441),(1560,11806208974139200626713),(1561,141304223359040),(1562,3514649),(1563,3837319101692659286036),(1565,128655344099495),(1567,7859128224800969097373),(1568,104465954168995),(1569,8117414155483206656027),(1570,633902378359356468307539976326),(1571,3394597273063037247508),(1572,73752334156245677089636505),(1574,9224471042171541536931),(1575,9003074084491283415204),(1578,66498484090646673965162644),(1580,7932955736791659724953),(1582,11806208975238712238105),(1583,11806208975238779346969),(1584,9408924972660920434886),(1585,31435797948646748888268820),(1586,37782916774054981492047901),(1587,9003096605238333579428),(1588,8449455562006669402260),(1589,1585320401054588960),(1590,75566866538752097593114756),(1591,1697925784700149789),(1592,31435650307129169148248093),(1593,1040435979876753586),(1594,66497856869822970247463045),(1595,8560194574893215694993),(1596,10367362937489367212057),(1599,9002880406064719110292),(1603,1139514621720789020),(1605,563007134200692796),(1606,7932955736791659724959),(1608,815240603533221972),(1610,1148550411634647238),(1612,1139543212379906244),(1613,584378428746742609997659922589),(1614,8523409194030192017609),(1615,8560262142083443769353),(1616,1148545463832297647),(1618,9298212976966775767068),(1619,11806353092076257107997),(1620,1080989263283986477),(1621,7121294495048188510236),(1622,6863004036023486423098),(1623,7674750854956036792460),(1624,9002880406064719110308),(1626,77380661380308376802107568),(1627,1139548708125704244),(1628,1139541008322428956),(1631,9445881521098995851454),(1633,1085496718316462281),(1634,77380144799411771899748512),(1635,1139541012483932224),(1636,9445872513900143747292),(1637,9408938480160462266546),(1638,77380661308244735919988896),(1639,1585320401323098191),(1640,8264956585624875040796),(1641,9408708773487305965718),(1643,141302545809504),(1644,8264992624863697272860),(1645,1080967826564808732),(1646,11806208974138462380049),(1648,1071984270166646947),(1650,1153061708514549982),(1651,1711436583582261277),(1652,9002826354621578190995),(1653,633902376256387107658975674502),(1654,77077913376038260202725577),(1655,1040454672580345928),(1656,1896066026564132932),(1657,4612095894377695051836),(1658,633898146676459638310772990149),(1659,963870937719267480),(1660,8523368657784315240595),(1661,6715430083433810010258),(1662,6715430083433273114652),(1663,77380661366789881808347326),(1664,209460992057380),(1667,70126147119328882098208916),(1668,9408852906269715636422),(1671,824258248752439446),(1675,42540427933790804335931922703894331592),(1677,819743653069250706),(1678,837768495126552637),(1679,1098981125765111981),(1680,8302034752697527656605),(1681,9224227824150619857043),(1683,1031430430157873300),(1684,1153060609002873052),(1685,9003002018649834152084),(1686,127008962560166),(1687,56826376503412194704334981),(1688,1139536612759609522),(1689,1080995317913796799),(1692,4949492321115697447297210518143141),(1693,73752444949314405024342149),(1694,604180029024783596613562187909),(1695,9224471044371974340786),(1696,828753601907531785),(1697,9003002018649968648388),(1699,65289927305006456155340949),(1701,37782916796577930048897104),(1703,544758907139085341769740632196),(1705,9003002017000365129797),(1706,633902378174997128805310988471),(1708,1032515745208956463665792909365),(1710,1711436584387829820),(1712,118780098020886115820675078),(1713,106390084249006641368006681),(1714,106390084249006641368277017),(1715,77379554490086765215948960),(1716,604184563086857925836271714450),(1717,118781573940590636859768898),(1718,15385147560759205765140),(1719,11806353092076122800153),(1720,1711436585058664493),(1721,9445818464105330712752),(1722,9445881521099398504607),(1723,9408965510005838848215),(1724,5940320014475911675924),(1725,9335106465118356217914),(1727,8892253984817319018653),(1728,8892375584756573978788),(1729,1711436584387567645),(1730,4888526236156368524870305942093964),(1731,76473782561672964064379037),(1732,9335115478367945400516),(1736,1148557009375518910),(1737,1148550411634622662),(1739,9408979025752724644060),(1740,9408852906269715611846),(1741,9224471039423098011795),(1742,9445881521098727104687),(1743,563003283292266521),(1744,968391031162069145),(1745,7121267468501616107654),(1749,1103508916728832183),(1750,1071983719337238694),(1751,5192928284428313625112217070772244),(1753,1135012669683114037),(1754,37782510954694208873824285),(1755,1044936279761125521),(1756,109413689352324),(1757,1026937276964839561),(1758,1711436584387780668),(1759,1153061707440677054),(1760,117658147291287),(1761,6789217065776431997076),(1762,7084364974254185283648),(1763,8117540287062857556101),(1766,9002839869819446304901),(1772,1139515171880214682),(1773,68915450169053607925415964),(1774,77078245372373047088341154),(1775,139650124783762),(1776,9371905359531524661413),(1777,8560320675682781823109),(1778,1040432681274720406),(1779,9003002016999425630355),(1780,1153060608667246805),(1782,9224471046571266031794),(1784,1148519072331612335),(1785,309517654397539374763851620377),(1786,9002839869818506813587),(1787,101167352135815),(1788,604183655912936430039030988932),(1790,950359038251647110),(1791,73752334259828468518912134),(1792,75566165760667020611002522),(1796,619043772456596853526675996818),(1797,7268845924141164167301),(1798,9408938482908637126819),(1799,8412530538214551486492),(1800,633898146676441619514149699745),(1801,954875284611965077),(1802,828762948696850591),(1803,66497819940297229112336524),(1804,999917328065290387),(1805,9003056068993060470853),(1806,130857454854307),(1808,824257699868868660),(1809,8560158546095391252613),(1810,9298244510966569345148),(1811,70125077064031577861980292),(1813,127008962560183),(1814,5071206572175938709104579811786884),(1815,7121298996998347890838),(1816,9298244510967307911292),(1817,42207573166166701167635867785179201699),(1821,9335137999113988702390),(1823,5192923331761572853460907815518365),(1825,73753367385609378811625636),(1826,9408974522701309378684),(1827,9408924972660920434854),(1829,619034704184649047666267979927),(1832,9445881512852389896375),(1833,104465954168967),(1836,8486502191785355919560),(1837,9408924976504311513222),(1838,633902378359572655932993306758),(1839,118761685926023),(1841,9408938480159858057399),(1843,70730204146716229030150216),(1844,9408924972110828871878),(1846,77380661380311127124738249),(1848,77380661380311127124877513),(1850,9408965510005369086167),(1851,8560320691627646886052),(1852,9224471041072029909155),(1853,9445881522747860590797),(1855,8634112174270824333458),(1856,128658297274572),(1857,9408965510005368823991),(1858,8634058123378244501636),(1859,1053968221517553861),(1862,1053965472738410592),(1864,128657491935436),(1866,8855491117553848434820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2362460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6621ecc12116e1 0x76c04e40a98152 0x8ec46341db83da 0x137c2f7423b88d2) (w 0xe8c680887287c7 0x10b63ab8d22882b 0x10be3aa86070f35 0x27221cce870aa1)) (q (w 0x1d4c65f44538c12 0x12161268da288ab 0xd72246c46917d9 0x211a256c36b049a) (w 0x184532835b0622 0x23bc1b5824d0d1e 0x24544cc8a590242 0x1232260ca3d000e))) (q (q (w 0x16c008448d8e82 0x93c3048449013a 0x288c293804f04a2 0x33e43448c29097e) (w 0x16e090847917a2 0x6a127c15d0139 0x2442128c7530eaa 0x6c1ba44bf8df6)) (q (w 0x3a0c48843758022 0x13e601d866289ef 0x1c2608d911221 0x86c05e80ca8a0f) (w 0xdf420f8421063a 0xe2441d8acd10de 0x309c44388911112 0x240448686830e92)))) (q (q (q (w 0x1cf43c4834b11fe 0x23f4481874b0a42 0xfa44858909114e 0x141c20388f9072e) (w 0x2b5205ec0070982 0x32c18e421b897e 0x20ec566841f0842 0x224407480db0712)) (q (w 0xe5c3a48c27110e 0x244437d8dac8697 0x24341a586831202 0x2f448387470436) (w 0x141c1f4840711f2 0x229c47e89030982 0x1c126890b1212 0x2f427b88fa817b))) (q (q (w 0x2f6260874b000e 0x84416f8b0f179d 0x1a43488b5104e2 0x12fe1cb824d06d6) (w 0x85e3af82170981 0x12b202dc58d00b5 0x141e05e82170242 0x14021a5c5710695)) (q (w 0x1cac39a824d0046 0x368469e84468047 0x1b42280c1210b0e 0x2542285c6811c8e) (w 0x147c5e084050432 0x221451f800b089e 0x130400f8a2713f6 0x17411f401f849a))))) (q (q (q (q (w 0xdac4318a2d0016 0x11ec1a58b04880b 0x26ba29bc43f0082 0x28644f488e50696) (w 0x14dc005805d047e 0x103c1f4801f080a 0x7e1b584c1080e 0x2c02e823f1391)) (q (w 0x1404285801f10ea 0x1cdc1888bd10046 0xd6c00fc7350e56 0x103c1b5824d14ca) (w 0x130410b81210a0e 0x121421d4217817a 0xda46ce8e5303b6 0x2f410b87a107fa))) (q (q (w 0x2fda05ec4c10e96 0x12ac26b8bcd0c0e 0x1a434887cf1446 0x1c6a10bc58d08f2) (w 0x2fc411383a11c76 0x1bec347879d1aea 0x1e52202c8b90e96 0x2652229cbdb08a6)) (q (w 0x130405e898d080a 0x5bc031823e817b 0x12b47298a39023a 0x1c484836b0982) (w 0x269c25f832482df 0x27040b783e9080e 0x93400389090982 0x5bc1fe81d682df)))) (q (q (q (w 0x1c484836b049a 0x32c210416f8982 0x20ec07480db083e 0x228c62384150712) (w 0x36f42b885c3112e 0x86c26040cb875a 0x1e2448340db800e 0xd7a074c8ff0e8e)) (q (w 0xaea0ebc79b0ac2 0xa4c10886b50056 0x1034181831d0ec6 0x23cc5668a9d080e) (w 0x224444481d70a3e 0x1cd43418c2f14ea 0x338433c89010e5a 0x2f9c6d6867d09f6))) (q (q (w 0x3a448886fb0d1e 0x244c00680db121a 0x2f426080071216 0x7a006c24d02de) (w 0x12b4532835b081e 0x1304006812106d6 0x13da006c24d02de 0xd741ab81210e62)) (q (w 0x93400683fd06ce 0x360b784c1000e 0x2a743a08dbd1315 0x10e200fc8890b7a) (w 0x21e455680ef0d3a 0x161c290848d0e82 0x91c31c868b1942 0x1312015c6fb15aa)))))) (q (q (q (q (q (w 0x120c33186130e4a 0xc742988211089a 0x22845668bb710d2 0x36f42e188a3113a) (w 0x1bec217802b1316 0x1a2c00f8c2f132a 0x26142bd89970c72 0x263400388f7042e)) (q (w 0x2f4299898f0982 0x53438e401f801a 0x246c35a8c610cf2 0x1c9c39288210422) (w 0x356418e8be90ec6 0x1a3c5668a9d05ee 0x24f42c385210df6 0x262c4ca88911112))) (q (q (w 0x1a0c08a874914ea 0x85c4c2857b132e 0x13044c6800711ee 0x25fc05e8533131e) (w 0x181c53340db801a 0x26342c380bb0056 0x2b54123868b0c72 0x57c069402b8df6)) (q (w 0x21e439587290236 0x84422680dd0cc6 0x2e6c18e853100c6 0x25f45668bb701aa) (w 0x228c44e8ac51236 0x36f42e1899d0196 0x2b54123802b1316 0x7c1f489950df6)))) (q (q (q (w 0x36c4c886390d16 0x260445b897f0a66 0x2f44cb88b9130e 0x23dc10b89850af6) (w 0x263c260898d000e 0x1b1c5e6401f801a 0xc043ef82270742 0x1a2c4ca87a50df6)) (q (w 0x7c006898d0982 0xf5c01c831e8057 0x1b2c1ff82731656 0x13d405887530c7e) (w 0x1c841d08bcd0876 0x1a3c3ef82271c22 0x26543d286fb0602 0x85c00f83730056))) (q (q (w 0x344c688f71172 0x3626080070636 0x93406b80071221 0x7e260800d02de) (w 0x4841b5858b0c49 0x9340b78601003e 0x27200fc00d0982 0x1e6439782d71806)) (q (w 0x1e8c73a80d714ee 0x162c30086fb0d1e 0x263447b88b9132a 0x1c260800d003e) (w 0x36e45b78856801b 0x1a4586815101fe 0x4842c38da10646 0x1e746d7401f86d6))))) (q (q (q (q (w 0xe5c62385c314a6 0x4841b58b83135a 0x28ac2b889c714aa 0x1c4878993003e) (w 0xae0068a51146e 0x18c03480911cb9 0x48412f81510096 0x18c72e409186d6)) (q (w 0x34a40c6814b0096 0x1cec369879d0eee 0x2ee1b581210e96 0x1cd43958e1b0a61) (w 0x22741088359176e 0x32c6de841507d2 0x24cc05d8a530b86 0x1a5401580d501ce))) (q (q (w 0x28544f288e114a2 0xdac5c189ad072e 0x15c44e38a550242 0x243c4c9801f1456) (w 0xae0068a37000e 0x24140888db901c9 0x27fc07580f700d2 0x171434086831266)) (q (w 0x24406a8c47184e 0x2e0c4d683970636 0x271c52a812106d6 0x264c00f8a2b0ae2) (w 0x292451b8007121e 0x2460068a510056 0x355436d83e10eed 0x1e741f4893312aa)))) (q (q (q (w 0xd2c07382190e96 0x1a0c17f8bc114a6 0x16344ff844f022a 0xac5248a510122) (w 0xe5c00f8a2b0ae2 0x271c1b58b83135a 0x28544f288e114aa 0x264c003890f0242)) (q (w 0x1c52015c00d146e 0x1e840a58a5301aa 0x2cdc229805d03b6 0x215c2808a2b0ae2) (w 0x1cc439b83130622 0x38bc72989ad0e56 0xac1fe836907b2 0x1c487812114aa))) (q (q (w 0xae0068a371326 0x2e5c16d81d30a3d 0x15a4028879f01c2 0x4842c585650e5e) (w 0x1e8c52840918c02 0x144191809103be 0x264c09086010ad2 0x1c4878a370b16)) (q (w 0x340158a4114aa 0x3d40848c6c800f 0xae3208160801b 0x38ca028c74d1a7d) (w 0x93418386410442 0x8c46fc409186c6 0x29ba05dc745068e 0xf463340bd8e7e))))))) (q (q (q (q (q (q (w 0x32e64c86d308da 0x36e68e821312f1 0x3762278a850a61 0x2ddc4af83991275) (w 0x25e41d8893a81cf 0x111c2b540e996ca 0x6c00c844a81df 0x14439c84c90022)) (q (w 0x1cf42ea85e70a76 0x32e26f80ca80a3 0x3fe07680fd18d9 0x4460e683b31b69) (w 0x1c9c3208aab0895 0x5361d58916822b 0xe2a0b0c09312bd 0x25aa0b7c35f0412))) (q (q (w 0x17dc04e41d38db2 0xb020ebc01302be 0x1d1462441df84ba 0x85e0ea82e48427) (w 0x86e03181e10295 0xd1a12fc4490d79 0x1a0c524429381fa 0x8c443142bb93fe)) (q (w 0x8c443a42e58442 0x3ac44242ff8442 0x8c444240eb81ee 0xbd404e40f78442) (w 0x9a418fc2e7063b 0x1cec3314325843e 0xda627e861a8697 0x5440a780ad15e9)))) (q (q (q (w 0xf1c1a1414f8242 0xe6c0b043738e7e 0xeb62da852c82c3 0xf5e34c85170955) (w 0xc0c08e8af502a5 0x54208ec36b17e2 0x83a0a9c0ed0232 0x310431e8e330702)) (q (w 0x11142a84381848a 0x373402682211bfa 0x4043a28151068e 0x8cc6068df882a3) (w 0x4043a283470442 0xf66034805d0096 0xdac1ec815302a1 0x35ac0c74405860e))) (q (q (w 0x154220acd710eca 0x251a217cdf9007a 0xf8a21cc953089e 0x6840cb803f0b5a) (w 0xdc23743e380f2 0x1d4407f80bc806f 0x175421840bd8612 0x10c611b834881ff)) (q (w 0x6221dc0a3101d 0x114e18b815f114a 0x5aa242c6c91009 0xf845c3448d836e) (w 0x13062ea8e86897f 0x13164ac839d127d 0x13de0e683b30841 0x12361c5848d0721))))) (q (q (q (q (w 0x246c1ef8b1f0149 0xebc21040a58e7e 0x88417c44fb839a 0x2941ef8b1f05f3) (w 0x186a052c73f1236 0x8cc1a1443b8876 0x28c30d450186e2 0x3762b880dc8a0f)) (q (w 0xd02285c63916b5 0x1a3c28545338456 0x14de5488bd28a17 0x2ee1a382330175) (w 0x4041ec81510a4a 0xf663a28dfe82a3 0x22121a5c68b0695 0x3b41a3453b962a))) (q (q (w 0x3dc1a04555861a 0x156e07c8dc28ab3 0x157e2bf8747120d 0x109609f8d410849) (w 0x15e3d887d700ad 0x32622b4c63b0cbd 0x27aa065ccc90196 0x20922b7c89505fa)) (q (w 0x1d445c245779ae2 0x17b42ec89bc8b43 0x16f657384208b5b 0x17be1838363169d) (w 0x17c618383630689 0x17d607881030039 0x17de70a8bf104d1 0x182611882210039)))) (q (q (q (w 0xd8c5948cd10689 0xda438f460d860e 0x184e081888086d3 0x185629481250ac9) (w 0x24c44a981771bb5 0x11602287ee8c3b 0x246c0bb8ce919f9 0xc241a48363127a)) (q (w 0xdce18483728c4b 0x24da313c363132d 0x8a45d546138c26 0x63e0e7818e8c97) (w 0x1936183811906b1 0x8ac11082311085 0x198611888508c9f 0xba6263875905d1))) (q (q (w 0x2b02333c5bf0ec9 0x8ac2ad46698766 0x19b649889530ab7 0x31b2339c2211101) (w 0x1c9c39686411b9a 0x1a762f087748ceb 0x272355c1030eb9 0x7f634c8bf103fa)) (q (w 0x48e091815b01a5 0x2fc40fe824904d5 0x2d4c239415b8d32 0x1ac62f181a088e7) (w 0x4e235eca9f0cd1 0x3c467e439f873e 0x33a467e8b5e8d8b 0x1d6400c46f39236)))))) (q (q (q (q (q (w 0x174c2f1845388a6 0x2d843ad84528e13 0x66c38ac07d00ea 0x4c0af87091c2e) (w 0x17d45af8237003a 0x57c384819a8e2f 0x57c03c801c8e8f 0x1c5a3a6c19b0342)) (q (w 0x1c5e18483c502ee 0x184e49b80f10c25 0x19a23b3c7e51405 0xe7e0e480df073e) (w 0x65a334c10310bd 0x1f4229476b870a 0xcd443c87091c2e 0x24f40bb86f3046e))) (q (q (w 0x2d82229c91b078a 0x58c2e9819b03d2 0x1bcc22983350eb6 0x22e41ed830902ee) (w 0x17942d04453927a 0x1bce2e889288b43 0xf862f283e10ef5 0x1db600c80111ccd)) (q (w 0x1c620c7c1c5031d 0x1a8c23f477d8d6a 0x1d360bb874c8f0f 0x156a3c4c5e318a9) (w 0x131448e855b86e2 0x1e8620c839d01b6 0xd043a18c411c1d 0xf0c11583631a3e)))) (q (q (q (w 0x2f3403c86b08f63 0x1f36532894e8f6f 0x4e23e7c2e70139 0x2723ebc1c901be) (w 0x9a23f4c04d024e 0xc1c17847eb80c6 0xde271803685e3 0x3892271c6d31c61)) (q (w 0xf3c4eb47ed8db6 0xafe1e982be8fdf 0x3fa3fdc79f1cf5 0x106406d40ff8bba) (w 0x192e3a1864a81b7 0x6422afc6110abd 0xf6c63a419187a2 0x8be345822e8ffb))) (q (q (w 0x2ab2408c7a31ce1 0xecc5f448138d0e 0xfe63a583f8902f 0x58240dc3711b99) (w 0xd940a9416182e2 0xf5e03383d682a7 0x2ec240ec5931a75 0x1cec2854821861e)) (q (w 0x14063a185008a17 0x19321a5c6390695 0xc4c091464d86ca 0x1c261e487088247) (w 0x392040c7a50101 0x5419240e586d6 0x19b61b8866c864b 0x94a3a3c3c90e8d))))) (q (q (q (q (w 0x5dc3e34235846a 0x1f1e3a2800c84a7 0x2f2030c00b00c1 0x1cd408a40bd8e7e) (w 0x75e1e481d6822b 0x5420b7c31102dd 0xf243a6415186e2 0x1e861d987a08e9b)) (q (w 0x2ea412c73d1a2d 0x37dc2fb40bb8e8a 0x20c61888e328bef 0xba1c0c3110701) (w 0xec42bb402f812a 0x58620c81608aef 0x1e820a8c74502a1 0xdc433a47a18762))) (q (q (w 0x88e11183808ceb 0xba1c0c4531235 0xb842bb402f8976 0xf341e5891688a7) (w 0x24e04989188797 0x2b422bbc64f0681 0x6c63644f989f2 0x3441d648598022)) (q (w 0xeb62c4832281a3 0x17bc1b1802906b9 0x220e1b1835890e7 0x394c01c80c514c1) (w 0x21cc1a183451652 0xe2c6ec873f06c6 0x21ce3a883c70612 0x2236357820d08fd)))) (q (q (q (w 0x394c092803918d9 0x220c1a183451652 0xd8c6f2489b86c6 0x229e1b18c72913f) (w 0x2fe0d280bf0089 0x19ca0d2c24d06bd 0x3d443d46738462 0x1746fc48bd8212)) (q (w 0x1b6c1f048bf80d2 0x23462f1801087c3 0x390a469c03d0889 0xc2c648463b8c76) (w 0x7246dc3410686 0x215a46fc10901ea 0x353a470c10901ea 0x41444248ed8a96))) (q (q (w 0x1b7439148fd81e6 0x24c61d8893c920b 0x24fe08480f51109 0x2ae24a4c6d50cb9) (w 0x1dac52e4983878a 0x16fc562476b80ea 0x1b0c35d8852933b 0x8cc1b187d2933f)) (q (w 0x260a3e9c30f0e86 0x1a9c1c849838612 0xf141e18916936b 0x24641e4893a939f) (w 0x190447649d5939e 0x18f400649d78e66 0x8cc3318d070e5a 0x3622f87410d2e)))))))) (q (q (q (q (q (q (q (w 0x2786183836518b1 0x27964d383c51259 0x28aa4fec06916a9 0xa0448b4a0f914e) (w 0xd43bd86db1702 0x1b2437940358796 0x1bce1d589788797 0x1dee4ba847912dd)) (q (w 0x1ea448c83e11275 0xdc434c89fc87c3 0x2006461880093fb 0x2e8a461cd390cbd) (w 0x13162628a158762 0x25da379c3b30de5 0xc7c28a43e187c2 0x5740af801d0016))) (q (q (w 0x1ea425f431f82ee 0x1e411b81de94cf 0xaac1a441df8016 0x385c38a87468557) (w 0x1c56184801301e2 0xaaa452c7591149 0xc24569838f0e4a 0x2740b289288557)) (q (w 0x1c6005807100f6 0xd2203dc7591369 0xd8c0ad41658442 0x299e2f28a66936b) (w 0x1de420185a10795 0xf2e3d487510eee 0x93a2d0c36306ad 0xaac13f891b1172)))) (q (q (q (w 0xd0416082b906c6 0xd8c2bb424f8456 0x15de1b1891a8557 0xbdc127834113d6) (w 0x39d4496424f8456 0x24e449789351266 0x12c027826c94d3 0x24f445389548097)) (q (w 0x9b63d18b96809f 0x25444ab894f0eae 0x1d5c5cb4a6f92b6 0x28d45278cd7147e) (w 0x29c61848a6f18d2 0xa046bf801110f1 0x246c4ca8287085a 0xd8c1c583e71332))) (q (q (w 0x8ac1a483410e4a 0x29d64e78309009e 0x1d92546c0d507d2 0x1ec467e4a91953a) (w 0x1adc02786b51936 0x1d8c14080f10d36 0x199c2e58bd30f86 0x2a74548888f0882)) (q (w 0x4fc3f98c35150a 0x273c18482df0142 0x154342404f8af2 0xce43b1813f0c92) (w 0x2a3c41a8837153a 0x15e40278427173e 0x40c0bb89e2809f 0x1445788ab01e2))))) (q (q (q (q (w 0x13c3dd80010006 0x20ac416880d14ea 0x2a341bb83e907de 0x17d436b8e0e8003) (w 0x19245378a7102ee 0x2f4c3b18535089a 0x2a1454e8d6d111e 0x30dc3f98c350d02)) (q (w 0x15e400081a90272 0x654689cf07d2 0xe4ce84cf15ed 0x1f9a002c5bf0b49) (w 0x18743a18b5d0c96 0x40c5cf844d0c92 0x1a0435a8a7501aa 0x15e45478bd30ec6))) (q (q (w 0x20dc56b8835153a 0xfa400082c7084e 0x4fc05087ba8003 0x20b454887f30086) (w 0x13e2e680df07de 0x17340278aa1084d 0x133e2bc839f0352 0xb1c2d2c6bd084d)) (q (w 0x61bb8001099e 0xfbc60a88011051 0x1d0c1b18990899f 0x84410a83490682) (w 0xc241c582750542 0x24d4136892e842b 0xddc1e289e51272 0x16fe03682148543)))) (q (q (q (w 0x21343dc87bd0fb2 0x276413689e88c3b 0x2652136c9dd13e2 0x192665489350fa6) (w 0x24bc4c787d3147d 0x1a6e35f86490ce2 0x24e436bc7d3149d 0x1d8c35f869b1332)) (q (w 0x21343de81fb028e 0xc24150838b04da 0x17c20fdcd71052a 0x1d5c4cc8939078a) (w 0x38c0fd469b8e4a 0x172c2e1866701b2 0x7fc228868483f7 0x14d402386bf0536))) (q (q (w 0x1fcc54287630182 0x7ec09c8c370fe2 0x214c13a880710ee 0xa84136838b096a) (w 0x35c433385790612 0x1b5a060c5cb0b86 0x1d8c4cc89390d7e 0x6a406041ff8eae)) (q (w 0x172c2678089034e 0x35c4333837707d2 0x16fa044c76503fe 0x21fc43e87bd0fb6) (w 0x9d430e869f09e6 0x306184869b0716 0x29fc3e08809008d 0x30435d829b133e)))))) (q (q (q (q (q (w 0xc2434d838b04ea 0x121c10a8056808f 0x172c361853109a6 0x36434d826d008e) (w 0x4e46b2802101aa 0x6a40d58005027a 0x1d2460a83c5034e 0x2b5c434804317a6)) (q (w 0x228412187e3176e 0x22444b88a3113a 0x41bb83e905c6 0x7ec09c40058af2) (w 0x267c41783ef0352 0xddc1f481ff04da 0x36f42bc80430cce 0x2a7419c87630eca))) (q (q (w 0x142138835106e 0x121c22b40058002 0x4fc29a884d004a 0x15e40ff81fb04da) (w 0x1b0c35f8d710cce 0xce43b187651b7a 0x20d441b8a85153a 0x22c1638427151e)) (q (w 0x41f48579000a 0x1636187688003 0x21a402182991ac5 0x15cc45188a10486) (w 0xe7c0d4804e8043 0x41bb82c70af2 0xa2000c0010b4a 0x51c3c940258d5a)))) (q (q (q (w 0xa74013806c8053 0x83439c4027853e 0x1e4c1c5852d028e 0x11e3ab82811a46) (w 0x13e2f1807d164d 0xa0469182a9108e 0x256c49c83e7050e 0x40c4234057948e)) (q (w 0x1f4129819d018a 0x24e415481770bc6 0x1d643ad8a4712b6 0x12036c9cf0eae) (w 0x235457b40058b96 0x1d0c568407d93b2 0x9a044c6810da2 0x35c442987dd0c92))) (q (q (w 0x2a1454e84410cce 0x1d2444888890fc6 0x18bc06a85890112 0x178c03b850f0342) (w 0x83400d809d0996 0x51c00780150406 0x1e6c3d182d50d5a 0x15e42978601172e)) (q (w 0xa041c58275052a 0x9e184838d02ba 0x263c045c8a71481 0x9e18483e9004e) (w 0x40c03786210341 0x217c04e88190f26 0x30540b782c3028e 0x23545198dc1180a))))) (q (q (q (q (w 0x348c0ae8027131a 0xe3414a83770266 0x9e18483e90716 0x3065cb87a31269) (w 0x9c06ccbd5125a 0x73c0e281c90386 0xfa4000841d03a2 0x5be4538a54804f)) (q (w 0xfa401381a79332 0x7241f482a10612 0x2e0a013c00103a2 0x1d5c0d341a986c6) (w 0x9e18483e9004e 0x263c1328cfd0f11 0x3a4408186b083f7 0x23443a641ff90be))) (q (q (w 0x31b2101c5f5003a 0x8360818e0f0e86 0x7fc5cb87a30405 0x7ec602889500ea) (w 0x5741f3838b050e 0x273c1408d23071a 0x27aa0ffc06d0612 0x8dc5e483e3015e)) (q (w 0x7fc66888850342 0x7ec602889500ea 0x57453783e7050e 0xe343af82811a46) (w 0xc2403689cf0716 0x1b429780d903f7 0x3660e181c903a2 0x263c67e87b710f1)))) (q (q (q (w 0x40c19b8c6c83ff 0x401380d88407 0x1b41c5805707d2 0x7240e88027139e) (w 0xc241f480010386 0x22e453581fe8003 0x301453581fa804f 0x37040d440578612)) (q (w 0x9fc02b802681b3 0x14bc53783e7050e 0xa041c583b10766 0x6a61ca8d230612) (w 0x221411b83630681 0x25444c783e719a2 0xec41d98d230352 0x30406c41a9872a))) (q (q (w 0x4cc0d4891b125e 0x41ca838d0766 0x13a060c30907d2 0x348c42382a914d6) (w 0xf9c143827f0502 0x23bc523895b1272 0xc241f4838b0182 0x41d883b3072a)) (q (w 0xd2411b84b8809f 0x9fc1c7817502be 0x24e41548a6b02ee 0x1b44778a4712b6) (w 0x1c943ab87590eb6 0xe5418483e9009e 0x13e00083b10766 0xc241c582d10b41))))))) (q (q (q (q (q (q (w 0x2b5c340874880db 0x2d4433871d0183 0x6846b287b51822 0x1bc0c983790bf2) (w 0xa3c40c87930206 0x14bc20c81471086 0xe2c2b986110ebe 0x3014036809d1a46)) (q (w 0x1b6184838d02ba 0x24f403682090b41 0xe541c5804f0762 0x1b618483e90002) (w 0x77a037c22b0691 0x26d42fa40d98dba 0xcfc0898c370482 0x8346368b8306ae))) (q (q (w 0x40c67e8c050406 0x21e20c9c30901aa 0x6a61f38d230556 0x3640efc3631329) (w 0x6a411b80110682 0x348c14085730326 0xa1c1f3838d02ba 0x1b40d4c3090716)) (q (w 0xecc20d839507d2 0x1b602780010762 0x1c611b80710581 0x1c442880c5049d) (w 0x1e543da870b0e22 0x21a46b185f91032 0x9fc48d8bd3111e 0x1b448b83e7050e)))) (q (q (q (w 0xecc20d875f0832 0xe3402786110762 0xfa400083950716 0x36452c404f8612) (w 0x348c0ae88470552 0x24e41f382870502 0xe341c5804f12b6 0xecc1ca830907d2)) (q (w 0x10c2027c0010762 0x8ac674406d8206 0x24e40bb806d108e 0x13c392875712b6) (w 0x41ca83b30762 0x16cc57c40018612 0x2e5c3d18a18809f 0x1c65108a0b0eae))) (q (q (w 0xec449381a91285 0x2a746de8817072a 0x28340e88c6b10ca 0x21c1f4857900e2) (w 0x12c4257808f011a 0x451087570966 0x1c609288828003 0x9ec13c8d610005)) (q (w 0x3165f88cae8007 0x2e5c06cc7a31329 0x337457b41a987d2 0x26320fdcd7108a6) (w 0x44be41a98352 0x1e6c37d87b483ff 0x2b944c985f90f2a 0xe744c781d10b86))))) (q (q (q (q (w 0xfa420c81a903fe 0x396a0d4c5790ebe 0x1e8c3ca87930c0a 0x2e5c3d189ae83ff) (w 0x83600083e9134e 0x20d443285071add 0x7442bc8c151522 0x2a746de42158b86)) (q (w 0x36f211bcd6f106a 0xb1c10a80850042 0x26b2010c1d1046e 0x1e543cd87b50df6) (w 0x223c4348d650bf2 0x8344d48be10e92 0x43af83e90832 0x1bec51b40858af2))) (q (q (w 0x8363d18b970f26 0x83418388a714a1 0x120c0518502841b 0x10c298861b099a) (w 0x90c5db886909e2 0x228c44e88a115ca 0x36f40e885c3046e 0xc1c2bc87490116)) (q (w 0x8ac6688340842b 0x3364120c3631882 0x339c46c81fb12a2 0x170c2e58a0d13ba) (w 0x20ec54e86670eca 0xe7410a88911112 0xfac1f6820d03f7 0x2161f481a9010a)))) (q (q (q (w 0x26640b7c30702dd 0x62a042c3e9010a 0x62e300872f1722 0x6a653585e31531) (w 0x1e6431986ff14d5 0x62a106c50d0bc6 0x1e6410686fb009a 0x62a127c7a30c02)) (q (w 0x94e37d839f0226 0x180412787991236 0x1d4c3aa8bcd0f46 0x2141f4898d04db) (w 0x247213cc9950af2 0x1804127879904a6 0x35e2129c6f10f46 0x9cc46580d50d02))) (q (q (w 0x19840398059068e 0x1c94398824f0972 0x1e6437d818b0226 0x39fc28c87a30c02) (w 0x1d541b18c4117e2 0x1fa409281270ea6 0x1e6437f86fb0316 0xe7c039c7a30c02)) (q (w 0x1e6437d818b0226 0x1cc460285790c02 0x229c51b418b8f46 0x19ac5e9427b8e62) (w 0x62c13d42998af2 0xd1a0c5c08507d2 0x12e430489350206 0x220c0898125073e)))))) (q (q (q (q (q (w 0x30142bc83631882 0xa6663782988537 0x1d5400882511d29 0xa6c51c429d8ea6) (w 0xfa413c818b053a 0x62e04287250e62 0x120c4c687e51309 0x2edc43485310c36)) (q (w 0x227445086810df6 0x285c6de87491326 0xe744c781d10b86 0x214396800112fa) (w 0xd8c11242798af2 0x22ec4d089a90042 0x9e404287250002 0xfb40fd42258316))) (q (q (w 0xfa413c822507d6 0x8544ca41fb8316 0xe741f583ed142e 0x62c0fd89af1486) (w 0x1cc40d3800107d2 0x1f2000c3e9010a 0xa8c4c7407d9416 0x1c4ae408592ba)) (q (w 0x25ba0d3c0010317 0x41f487a3172e 0x24620fdc00112ee 0x93c4b742158532) (w 0x25dc3aa875312d6 0x7ec3ab895f042a 0xaf20fdc00107d2 0x1c0fd41a38346)))) (q (q (q (w 0x1b7401789ea83f7 0x25ac17e886b0a22 0x22540bb816302be 0x23341c689190fea) (w 0xc3c1ca83b301d2 0x1d7c1f4895f0042 0x22cc4b488b5034e 0x8600081fb12e2)) (q (w 0x17e44ba86fb0f35 0xfa4010839d15ca 0x25c42e1857303a2 0x4cc159800103f6) (w 0x8600081fb0a5e 0xbe28882fd1209 0x4f2010c0070041 0x11407184830faa))) (q (q (w 0x1d240518ac50a62 0x2b5c4518243046e 0x186c44e8bb704ce 0x15cc3b288a110d2) (w 0xfac1f681d10b86 0x7ec4b4897112be 0x4010875701b6 0x25ea010c0070ebe)) (q (w 0x840008045800e 0x181c37b8e8c8003 0x863ca87930806 0x294a051cd9112e9) (w 0xfa418380e3914e 0x25e400081a7932e 0x36444c940018002 0x2e9c04541fb932a))))) (q (q (q (q (w 0x223c045cbd3060e 0x4e43f98c35150a 0xf7c118834701aa 0x226c089812518da) (w 0x2e6444183631882 0xc1c602873f0fa2 0x21040108a42842b 0x6442c40219732)) (q (w 0x1e4c60c86f7044b 0x8de3ce8d8707f2 0x22a133c06d18d9 0x21944338a8515ae) (w 0xfa410a81fa8117 0x2f541ef802083f7 0x1f445cc81fb03a2 0x25da010c73f07d2))) (q (q (w 0x401083e90146 0x1cfc1ef82368043 0x1b642f08b4c83f7 0x8563ce8dbf1d22) (w 0x854519808b15b5 0x17e437b81fb125a 0x1f443ce87950f26 0x28e41838c050e7e)) (q (w 0x4010896f131a 0x3822000c57907d2 0x622010c20b002e 0x892045c73f07be) (w 0x38ec3bb41898992 0x16bc39c41fb8806 0x8563ce89768417 0x89636c85ed1699)))) (q (q (q (w 0x294a11bc47f0e71 0x9e634086830ece 0x257214cc79d1329 0x35fc52b429b861e) (w 0x60038000853f 0xc3c57f831f0719 0x12fa150c99512ae 0x1b7c6c442a38f3a)) (q (w 0x1b945a642a996a6 0x44cc42ab8bc2 0x11400083e902de 0x1cfc02240018002) (w 0x96e12d80b882df 0xd8c0788ddf0685 0xf7c159c3070be2 0x44c19c87d6857b))) (q (q (w 0x1433384528587 0x7442de8d62800b 0x2e5c3ca898f0bf2 0x3644c742d18002) (w 0x265c4c68aa305a2 0x1bdc13242d18002 0x2a642e981a905fb 0x178c662431f94d6)) (q (w 0x1e4437b8189066f 0x1e4418f8994871f 0x263448d88b90c02 0xf8e551898e873f) (w 0x265c45c8b9b073e 0xe7e204840b0002 0x14da1f1c00107c5 0x3641f143e797aa))))))))) (q (q (q (q (q (q (q (q (w 0xb441cf899707db 0xe7e272863285a3 0x3484350818909b6 0xfbe53586010f22) (w 0x25f2168c2d112f9 0x3802168c2d10eae 0x5644c9441b8a4e 0x108220ec98d02b3)) (q (w 0xe2441d837d1886 0x2652218c8971146 0x246c5e68601041a 0x1d4c3aa898d1172) (w 0x286c2104441883a 0x228c218883b09ba 0xa9c38f44318bc6 0x2654228c3370a1a))) (q (q (w 0x2f3421887630d6a 0x1e2c3c688b91236 0x10743aa87530882 0x2a8c4c782d10002) (w 0x93c72242d18002 0x287a127cb971b7e 0x29ac0db83370836 0x1e4416d86f70822)) (q (w 0x93e127860111d6 0x265c1f682d1132d 0xfb634c8a7685a3 0x10762f180771639) (w 0x348c023828304cd 0x99e1838757119a 0x1bdc0f4841d1d21 0x99c13d879303fe)))) (q (q (q (w 0x301429786010c0a 0x3a42133cdbf060e 0x8343ca86f700e6 0x30146df82670f32) (w 0x19a2106c579060e 0xd8c2f88cf7163e 0x30453b42678c02 0xe3c3c58765113a)) (q (w 0x29ac54c85bb0ba6 0x37da060c40d0a3e 0xc1c060843186c6 0x4cc10682670183) (w 0x2ca42fa420d8af2 0x1072133c3630be2 0xc1c218441d8976 0x110611585488863))) (q (q (w 0x99a106c20d04cd 0x1102106c20d0f46 0x1448b8441860e 0x2a74210841f038a) (w 0x2f4c44888891076 0x83449088ab124e 0x4551420d8002 0x114c106860c88a7)) (q (w 0x19cc1a1420d85a2 0x2a6222bc627163e 0xe3e1c784838ba6 0xc1c1068457126d) (w 0x9b45cb420d85a2 0x106c5e6426d8af2 0x104453581b7066e 0x35dc37b86ff1172))))) (q (q (q (q (w 0x6de13686010832 0x70c168caa50ec5 0x2f3422883370d6a 0x1d543a9878b1172) (w 0x1804000826d036e 0x26544c681b78f46 0x265c48d83c507c6 0x1b54349871884db)) (q (w 0x304129879487c7 0x26a44f287a30c02 0x94e1e284530af2 0x1e8c2188073172d) (w 0x1ce4119860a80e7 0x181409580cd1bea 0x19c43ca83590dee 0x1cc13d8363114e))) (q (q (w 0x1e8c2bc83070266 0x29dc3478a3680e7 0x30428f86010f1e 0x10c42bc87a300e6) (w 0x63c001837a80e7 0x108420f8c3105c2 0x22741c4883b176e 0x15e400088971146)) (q (w 0xd1c3258cd08007 0x1afc51f82330d2a 0x277400187630d6a 0x336422988d9141a) (w 0xd8c6f88131013e 0xc1c12980731466 0xa42039c43108a6 0x1994107846d097a)))) (q (q (q (w 0x914325863d0d2e 0x8cc1a381030bea 0xc3b186b51952 0xd8c6f88131013e) (w 0x14bc4728a1913d2 0x28e44d78431060e 0xf6c1e2807319b6 0x203c162837a80e7)) (q (w 0x73c00289d5123a 0x2a74210841f038a 0x224444483891076 0x22ac4938bd3110e) (w 0xc6c00080731242 0xe3c2e98e44800b 0x18043d18a99066e 0x298a039c8eb14d6))) (q (q (w 0x294c13b80bf157a 0xe2419c837b06fa 0x28742108833106e 0x2fc40398a4503a2) (w 0x28ec0988095013e 0x256452b88eb1be2 0x15e41e289b107b6 0x143138001126e)) (q (w 0x16106826d060e 0x29aa039c40706ad 0x3c43a3842d0812 0x235c0bb806d10be) (w 0x29ac1c740bf8612 0x1e443ca86ff1736 0x1c52060c7570612 0x562066c15f0e12)))))) (q (q (q (q (q (w 0xbf20acc1b70eae 0x34845cb8d770816 0x63e30087a30eae 0x26544c681591235) (w 0x5660028085810a 0x25d20dbc6f70311 0x1c4bb41c5800e 0x144c3008d66841b)) (q (w 0x1e8c3f042538f46 0x25bc12680d684db 0x9de10681c5000e 0x9ee19b8ce51d01) (w 0x5660ac800504ed 0x114c13bc00712e1 0x56600281590523 0x564162c00712f1))) (q (q (w 0x1f445344005800a 0x143cf808b0c22 0x5660d884108117 0x2b7450986c91495) (w 0x3a343648a4285fb 0x1f440fd8994866f 0xf7c3e88beb0bb2 0x99a0fdc0050532)) (q (w 0x1ddc20181890d92 0x2fac2ec830707be 0xa660fd80050fa2 0xa643ce83df04cd) (w 0x22c1f3800503f6 0x29ac319408b8002 0x25720fdc6ff0e1a 0x7ec07042998116)))) (q (q (q (w 0x894364896b0bfe 0x25dc2f28b4d116a 0x7ee0458919000a 0xe844b5824d17cd) (w 0x25bc34089750df6 0x108441b8ad70e92 0x44bb8225071f 0x15cc0e88919000a)) (q (w 0xa6404581fb12e2 0x1c002808b042a 0x22e2c48182800b 0xe7a0c1c6bd0841) (w 0x89c3cc8719054e 0x7ee28686fb0d1e 0x265a10ac3ad0ac9 0x140e480010306))) (q (q (w 0xa6636c869c844b 0x149c2dc83830ef1 0x2e6420582650ba2 0x99614c860119ca) (w 0x15ac39b85270311 0x104412981bb0646 0x39d414c826502b2 0x180407082db19ca)) (q (w 0x8943e889951732 0x1b244f341598832 0x5660ac898c844b 0x16e41918e1902d1) (w 0x149c73a860104da 0x85610a856a84cb 0x60a132c5d104c9 0x294a0c1c1c90002))))) (q (q (q (q (w 0x140c183839cea 0x7fe28f81fe873f 0x60c52b839f1475 0x60c529439f800a) (w 0x287c475860103f6 0x28ec0c187550ea6 0x140c18a57073e 0x101c207826483f7)) (q (w 0xd4407742659732 0x6400d80110e6e 0x2e6467282650312 0x28dc077c2990c02) (w 0x5c40ac81fb0fa2 0x841464265800a 0x1c7c33f82a5069e 0x1dd4408861f077e))) (q (q (w 0x1b2431f82250eee 0x101c3c885ff1d22 0x9946c886fb081a 0x5c4297829901de) (w 0x7ec3e88159000a 0x9341b187f68043 0x2804368844f18c6 0x2a1c2c482a7015a)) (q (w 0x143c525862d0c66 0x100c3fd85e10556 0x239c28f86010af2 0x332a077c7d11732) (w 0x5a41898e190cde 0x2dcc2e885270b72 0x101c528870101de 0x18045cc8791081e)))) (q (q (q (w 0x1f4400280df02e2 0x896183889e81df 0x7ec01080ef1471 0x2ed4210402182b2) (w 0x7240008a4501df 0x421041598306 0x29020fdc0050392 0x99600281fb176a)) (q (w 0x72400080ef1485 0x7ec5da898e81df 0x25c2152c021000a 0x101c4d48b35044a) (w 0x44c15282651b22 0x2ed453983390fae 0x3bc0fd8835106e 0x1401081590af2))) (q (q (w 0x1e543c3820a8043 0x1e1c39c40ef9882 0x7ee30385af0c1e 0x28ec50185890f05) (w 0x562105c79f14a6 0x1a04243820b1082 0x1f5c09f87490226 0x2a1419c8ad70a6a)) (q (w 0x108441a8837176a 0x401085790306 0x1600280df0392 0x222a010cae90841) (w 0x14645e9853717fa 0x1340dd809d063e 0x18043d183230ad6 0x29ac29b41598dfe))))))) (q (q (q (q (q (q (w 0x16241298e5f0386 0x2e6a0acc6ff02b2 0x93c475818f0352 0x2e5c37f8159126e) (w 0x10643d186011aee 0x63e229899682b3 0x1cfc73a818302b1 0x1439280010e52)) (q (w 0x263c002873f132e 0x566002873f031e 0x26520c7c7291939 0x120c13d415982b2) (w 0x1343f4893314d6 0x35dc37f86011cea 0x60c00287250f46 0x1c943008e75042a))) (q (q (w 0x564026c0050e52 0x124282848a82b3 0x21343dc880310aa 0x1f1421086b7039e) (w 0x223c2e5883b153a 0x33cc44588911112 0x422786831856 0x33bc734404988a6)) (q (w 0x28fc520804913f6 0x15e422989dd141a 0x143a1872702b2 0x28640248a0082b3) (w 0x29440c7857913d2 0x5643a186011496 0x114c521418f800a 0x1d220acc159031e)))) (q (q (q (w 0x294c56b86fb04f2 0x29140e88421106e 0x1c9439380010706 0x5642bc8743149a) (w 0x56452b80050e7e 0x8520acc0050e7e 0x134148418f8e52 0x8340ac8183010a)) (q (w 0x39d40e2404d82b2 0x2160ac80050e4a 0x1bec3a486810e31 0x1b64288897515ae) (w 0x25741c788371cba 0x25e40e8879d0842 0x1c9400088b512e2 0x15e40268159000a))) (q (q (w 0x5641068007010a 0x28ea042c98d009b 0x1d8a0acc96f0e7e 0x269c12e894f0006) (w 0x39b42038bd90d6a 0x25c28c867113f2 0x1bec0248d75013e 0x15e439287a303fe)) (q (w 0x114c51988d7010a 0x276450588d5146e 0x28d451c804d000a 0x144b781590e86) (w 0x1d0c4ba4003809a 0x1e3c1f640059492 0x294c39f8974809b 0xe0038002810b))))) (q (q (q (q (w 0x266204fc59d1cb1 0x1aac1a341598006 0xc1c11982231bea 0x293a0e7c3c506c6) (w 0x288420c81cf0092 0x1d7c2bc89f111de 0x60c49c81590566 0x2b6413441cf8006)) (q (w 0x377c0e7875d059a 0x93409381250826 0x28f4048889f114e 0xd8c15983c514aa) (w 0x23bc20c8159060e 0xc0c189390ebe 0x227a0c1c003008a 0x108452a88370586))) (q (q (w 0xc1c15e89390392 0x296c2bc800102b2 0xc02280030306 0x1246d58a0482b3) (w 0x5642bc8999147a 0xc4f88a2114aa 0xc0ac8743149e 0x5bc0018a5b008a)) (q (w 0xfa001c00302b2 0x5d401fc059045a 0x145426d84e11196 0x57403c809d05ea) (w 0x21ac13f828712d6 0x348c1c58281071a 0x2c8a024c177116a 0xc7428a40598f3a)))) (q (q (q (w 0xe3425c827f02ba 0x5660bb8d230716 0x5be2b284950ad5 0x2bfc5c086c912ad) (w 0x193c6bf884282eb 0x5447584c90762 0x30467280130016 0x60e1ca86011a42)) (q (w 0x23ac0e7c3b11085 0x2e009800b002a 0x2c53589ef1735 0x2fc1ca80470812) (w 0x60c18483950a5e 0x34439c40158006 0x2a03dc6a300f6 0x1ec38f8bf105ee))) (q (q (w 0x339437b86050c3e 0xe542f185d30312 0x2e6c02680c080f7 0xc241ca80470016) (w 0x12c101404d8306 0x347c5af80cd05ee 0x1a6402681770456 0x60c03d80150b32)) (q (w 0xc1ca852f0266 0x113c52640158612 0x14d421c83b11406 0x2243a48889150a) (w 0x1ce42368dfd0cca 0x1aa406a810301e2 0x143c05581890342 0x2e6c1f78633199a)))))) (q (q (q (q (q (w 0xe54297800b14d6 0x18043c88d210612 0x347a025cb970812 0x12c14a804d8702) (w 0x12e0b88b97080e 0x1ee51d83b1129d 0x14bc02384071319 0x1c5c1848003072a)) (q (w 0x542bc80030096 0x8ac0058dfc802b 0xe44294817f0692 0x1e4435486ad0e72) (w 0x178c0c483950c02 0x5403d85d30612 0x5fc45240478006 0x624023822b16be))) (q (q (w 0xe5400a85e30ba6 0x13aa00ac3090006 0x34b4023c6e908e2 0x1dc706862f0aae) (w 0x624322800f0a1e 0x1ab40a38a6b013a 0x1e6c16a802502ba 0x1804690838b071a)) (q (w 0x98412d820e804b 0x88459480470c7a 0x40c078838518da 0x143c03b81a1033a) (w 0x198c37440478612 0x190c3df86b304c6 0x31b41108b290516 0xc2408180f108da)))) (q (q (q (w 0x8c41108e2c8097 0x62402583490336 0x1e145cd8a6b008e 0x1e8c18480250812) (w 0x1e6a012c6011a42 0x11e204838b05aa 0x22c5cd8abb0139 0x1804012804714d6)) (q (w 0x54297807b0612 0x5600183950016 0xe5414a84410099 0x31b2012c1710006) (w 0x40c078817f118a 0x14a403d40478612 0x57c1c886af0e72 0xd24118822114c2))) (q (q (w 0x178c2e98189008e 0xe54012800b002a 0x184a00ac3090006 0xec43274025839e) (w 0x24c44cb40478ce6 0x9459483630097 0x5c41ca810301e2 0x29c0cd40258006)) (q (w 0xde4147404d833e 0xe442048b9b009a 0x884023815f1a46 0xe5429780250692) (w 0x2e001800b0612 0x5c411586251a3d 0x2c0018395052a 0x101c4ae400b802a))))) (q (q (q (q (w 0x5414d8048802b 0x5600180e9072a 0x37741c5400b8016 0x12c00140258e56) (w 0x4ac30080248093 0x101c4108d231882 0x4cc02483631706 0x960058003072a)) (q (w 0x33ea03bc1fd0dcd 0xc1ca80cd02ee 0x9fc143802680f7 0x1cac0b8838b0502) (w 0xe5406681770c22 0x9e00580250006 0x27453582f50ed5 0x22e300818e8113))) (q (q (w 0x102420588b90111 0xc1ca807b004e 0x184a013c0250456 0x37c4203834100ae) (w 0x5dc115802706c6 0xe542978025052a 0x2c39581710006 0x13840ac40258c22)) (q (w 0x2f3404e8079007e 0x5c445c8cfd10f2 0x5741408d2302ee 0xe2c143827f15a6) (w 0x9e3958003072a 0x263202bc1710d89 0x21e401f846b02de 0xfe394852f0252)))) (q (q (q (w 0x12244c98ced1309 0x4f430d87490d02 0x7443f988651112 0x34c089812f0592) (w 0x13942d386e7007e 0xe1402b804d1792 0x27ac52e86b50d4e 0x170c04e82f500ea)) (q (w 0x14bc099898f1172 0x1c9c2bc8003072a 0x5dc3a187290e56 0x265c20584090456) (w 0x124012800b004e 0x31040c983408017 0x5c42bc8363008e 0xe542038d231042))) (q (q (w 0x2e84013c1d10006 0x9c120403f8006 0x101c0b88003072a 0x54012800b007e) (w 0xe744be400b800e 0x2c4cb8003002b 0xc94029813a804b 0x9145a28e150226)) (q (w 0xd8c1a080d5195a 0x224412183070456 0xe541ce8be10e92 0x36c01284c50af2) (w 0x2a9a013c0030016 0x107403a82f50dce 0x38540988383050a 0x184c1228cf7041e)))))))) (q (q (q (q (q (q (w 0x1d0c6f8834114d6 0x8ac22083630e4e 0x13140b883950266 0x2c06d8025060e) (w 0xfe01388eb0006 0x4c4089812d1b6d 0x184c1228cf7168a 0xd8c6f8834101aa)) (q (w 0x23ac18381330456 0xe5401f8a4503a2 0x9426281710af2 0x2c013800301b6) (w 0xc1d9891a8017 0xc244538932804b 0xecc48c8025080e 0x36cc4cb80258006))) (q (q (w 0x9e00580030832 0x25e4203830901c5 0x2c6d98025004e 0x2472012c0030832) (w 0x24da013c3b3073a 0x9401389b10736 0x26ba005c0030016 0x9c1ca822b1afe)) (q (w 0xe743788003073a 0x2c3ab84c501b6 0x8ac14f40258006 0xc1cd8937072a) (w 0x131401289b1143e 0x1d5c3aa875301b6 0x38fa005c0030016 0xe544ca83f90f3a)))) (q (q (q (w 0x2c39f87d10006 0x25dc1d48956804b 0x96012818a804f 0x25ac30b85f919c9) (w 0xf2c49a403f92e2 0x17441ca8175075e 0xe543cf87790eee 0x1cfc01287d10006)) (q (w 0x32d449240478016 0x186c06e84fd1266 0x21a43bb85bb1972 0x2224447879d07f2) (w 0xebc5e98935125e 0x2f4a024c2df072a 0x24f41d780491632 0x1f442bc80030002))) (q (q (w 0x1644ca40018016 0x1f4400183950002 0x11c005873f004a 0xebc1d489188003) (w 0x11c0a6893a808f 0x25dc1d58934808f 0x246c1d5895c8093 0x600180250002)) (q (w 0x9400081c91235 0x226c6e088728003 0x13639f830f071a 0xc1ca84070266) (w 0x15e00587d10002 0xa541d480a3004d 0x17b437b894a80f7 0x9c3ce80350f26))))) (q (q (q (q (w 0x9e1ca828102e2 0x2dcc44c82110add 0xd62dd85ed12d6 0x1fd401a82a30541) (w 0x301403d8175004e 0xa0402b800b0fa2 0xe54000830f080e 0x2ac401740278006)) (q (w 0x13c04e84e70192 0x1e743ca85b30372 0x209c1878407071a 0x301401380470092) (w 0xc3c0018395080e 0x15c00587d10002 0x5d41cc8d7a8003 0xfe43bb85d90d92))) (q (q (w 0x26ba013c3950f3a 0x5c41f08a67072e 0x25c2017c0e7052a 0x99a01ac9a9072e) (w 0x9400087d1004e 0x2c00183950e7e 0x16ec5428288804b 0x1d243ce84bf1112)) (q (w 0x15e44af8be1135e 0x2c000802501ce 0xb3c3a440278006 0x1e4c0df8ad704ba) (w 0xfc37b8ce510ce 0x16ec2f685d912d6 0x25dc3ce86db097e 0x15e40138397116a)))) (q (q (q (w 0x9401780e70fa2 0x9e001800b0002 0x9c0e8802f0069 0x40058003004a) (w 0x26bc1cd8934804b 0xe5439f80590006 0x94567800b0fa2 0x24a005c0030002)) (q (w 0x4012800b02c2 0x2664000c0030832 0x40c07888468017 0x9e1b18532804b) (w 0x256c0bb800b004a 0x400183950762 0x1cfc15e800a804b 0x40128a5b005f))) (q (q (w 0x256c2f7800a804b 0x24e41d983af14b6 0x2e0008003004a 0xe6c52d802f1271) (w 0xc00589b3073a 0x600080450002 0x365a001c5831a11 0x175c746400b8e96)) (q (w 0x1afc51440258bd2 0x1cb43b7402f945e 0x139437640358e82 0x11e1268320807f) (w 0x2d1a024ce871291 0x3600686970e6a 0x15e6db87cf04d5 0x20f202cc5830b51)))))) (q (q (q (q (w 0xbd4697407b8c0e 0x2260d681f9012e 0x2012049c3131091 0x1b3c2b440a38ba6) (w 0x1544156854e8157 0x3063ab80ce817f 0x7a40d480a31531 0x386444f83ac8147)) (q (w 0x33618381250c2a 0x2e5c13483530115 0x434392802d1cea 0x33417283410686) (w 0xc0c06080a307ca 0x37c4300813119ca 0x4cc512830706c6 0xba016c0010832))) (q (q (w 0x283a051c6b5152a 0x228c41d8a0907d2 0x262a060c3070002 0xb451640cd8002) (w 0x28c516402d8002 0xb451380c10ec6 0xd8c2188df10262 0x28bc4a683b1060e)) (q (w 0x25b2016c0cd0002 0x401680a3800e 0x1d5c0148392805b 0x33661884148053) (w 0xb6000802d1449 0x33e00087a31459 0x3461838407141d 0x1a541a3864b1921)))) (q (q (w 0x1ad401787430466 0x26946c187631256 0xc1c1b180c101a2 0x25b40008a2f0762) (w 0x33c51387b5000e 0x10644a6802d1316 0xedc06b402d8002 0x18b40d783230a32)) (w 0x33941aa805904da 0x14842b28e5f0006 0x26344ca85830c02 0x2f805a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1148541614467752134),(2,134705610260532),(3,53),(4,9408897949412680679602),(5,1148557009375502556),(6,69218973125754596474781830),(8,128657491853445),(10,837769594638180413),(12,128657491853459),(13,128657491853475),(14,131952268165252),(15,1035946126090887321),(16,240188780772721979184090939424),(17,1040457420353495219),(18,8634085154322931490912),(19,846777347407716500),(20,633902376145720155115045011610),(21,1044962120432017571),(22,9408974501257744490521),(23,633902378433287556491112882201),(26,77078282319927483605622948),(27,125357748953229),(31,9298240007368016109740),(32,89070240825351),(33,1261056276323049479),(34,2080948),(35,1148550411634393271),(36,4949504701120663904890212757184717),(37,1135007173198749757),(38,626473224752737860978570862744),(39,122606016749714),(40,76473782503115174597796018),(43,70124486718681623255302278),(45,77077544427637189358575769),(48,8560329682330737361029),(50,65289410679056260041703569),(53,12544240887017348177993),(54,73751411787513495148535941),(55,9002857884217955950740),(56,7932955736241769693331),(57,9408681751889541742758),(59,343044008982329508878854612406113068630150),(61,9408979008708549451930),(62,64681442464492038264176656),(63,17181942011),(64,77077913200374232416256134),(66,134705610457140),(68,37222278570143221767241674544368517253),(69,9408942985959515545750),(72,76775312806084401725612195),(73,968378385838825619),(78,95668115996806),(79,569520126108496104896633307288),(81,14228553812),(82,1139511873009786908),(84,66497450946868960168149137),(85,9003069581441411424420),(91,77380144857966264442298513),(93,534854480019712089810678464660),(94,76471458001670710783844486),(95,604185469781294710348062105748),(98,596749970494485033661232152710),(101,5192923331761572853466408125366472),(102,284378989985775707251914024106852473729603026502680582),(108,141304358772918),(109,1135009372758876221),(112,1148557009174143198),(114,1148518522240049296),(115,837768498280669245),(116,1135006073687121981),(117,8264871014483444801632),(119,2854842514969503482424316885425766315050066098),(123,1008905833407463520),(127,1139539363417989216),(136,4612122919274195460125),(138,69823841733316146147508358),(139,435807185773713844138603446325),(142,596752387682122551505227677830),(145,7748456757111532191891),(148,819742003801809042),(149,963857191877664914),(151,963870386419859607),(152,631414406587574302241830600838),(162,16980598933),(163,131403183644834),(164,16980599013),(167,65289927187904619238072468),(168,7969952816526467154073),(169,7969817698090406273160),(173,72845197051661986773057670),(178,9002857884217955868820),(179,986391685037916307),(186,139104127500332),(187,102815948365981),(189,9445602263833614090400),(190,8228112653018759348398),(195,9408970009756571443397),(196,9224471043821346062514),(197,1491124),(200,106115087376541),(209,10330573032681254363156),(210,1040435979809603734),(211,138550612820031),(219,631424986902366461408700891314),(224,1153061708514549950),(226,1884340),(227,9445818464107210014865),(233,76473450488750592482508852),(235,463042169349179571497212215443),(237,869290396399902854),(239,16107643061),(241,7121298999746791448729),(253,2843685335725836761046602095053895374090944664),(254,72845197051657038970732678),(255,77078245457960682199842950),(259,9224471030624521855139),(262,1966260),(265,7859159753297432559769),(267,783714856385847430),(269,6789108968389319229585),(270,8560329682882506678448),(275,9445818464106941358256),(279,1099005318040944813),(282,73753035317168062841659525),(283,619043772751798809598004445346),(285,8707894651364685750405),(287,72846303856306408943321222),(289,3547417),(296,140204578537635),(302,1085464828586475654),(303,604181237950387018668943917188),(315,15033860192),(318,1148550411903025342),(329,73751264213560904868110469),(332,77380587633871627650605261),(333,102816418258996),(334,140204578832588),(339,105015240040582),(340,633901773896676368766358823117),(343,1053967671761666148),(349,126459139653737),(351,139101174407331),(354,16912908412),(356,229256563884124),(360,4612172442925433061408),(364,46850487610450562513330229),(366,309516445619311729872514547757),(372,581889249377378466800635969682),(373,116561655046169),(374,8523364146487569604742),(376,12148170884),(380,100067706183826),(381,8449599694786998206597),(382,139104127500388),(383,864790645331607616),(401,15436677319),(402,6789181033131055235208),(411,9335119977568653639776),(412,3449113),(416,846777897163456660),(421,1139537714687279268),(436,58491224708153871964872293743751528480),(441,1139513522411446436),(442,1053962173263577112),(452,3383611),(457,1148520721598988442),(464,1153061708313092311),(474,1441256888481579040),(476,9445818464107210006701),(479,14362935495),(491,1085486270942593169),(492,7859263336088861835398),(497,77380144857962414540955849),(508,9408979022454189686972),(513,9445872513900344877244),(514,972894629782790297),(530,435607956371028118022826758942165699862548),(534,9408695264887715373203),(535,604183655912936430039031128212),(536,12282404999),(541,479133691380329833220119782450331610497030),(543,89070240825411),(545,15436792007),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(554,1153061708111863998),(557,9003096601389707141321),(561,73753035317191153861034117),(565,1026937276964864197),(567,1026932878649892996),(569,633901773896676366566060236932),(571,192420910940190),(573,89070240825423),(574,1008928926708973726),(575,1053968771944571042),(578,76473450488741795987030100),(582,619035913036677177452637946002),(583,812120101421584147896101642248),(584,812120101421584147895967424520),(590,119311374540937),(598,1040435979809398934),(603,869299743725289516),(604,923326993851793540),(608,9335106469518751998149),(609,986377388634980484),(610,1135009372222005309),(612,128657491853447),(616,7969822189595405746312),(620,127006143783075),(625,1085497817693896828),(628,1715930838636208196),(634,1008921229187940496),(635,11806479210458210877469),(636,604184865318429938479321612437),(637,11806353092076256993309),(640,1031427680909017241),(645,1139543212379906229),(650,8707709976289488380037),(653,6936768500367971164203),(654,959370087072440467),(655,1148522920622030982),(661,9224471039423366471827),(669,4949462597254910172753583712272480),(677,9003002018649834406021),(678,990910679573102740),(682,9002839869818506780819),(684,67706782702952795746746464),(685,99517413433497),(687,116558433886297),(699,101716973551644),(720,855784546662498470),(726,9335106465118758871104),(736,1711436583984922653),(759,139100503318701),(760,1098981675453816980),(762,1080963427244155029),(763,72844569857857132376129672),(765,1031434827734499481),(772,131953543389330),(775,963871487609299096),(778,999917878961954963),(787,138550881722492),(788,106114751643782),(797,9003096604688644874404),(802,1080995317913796782),(805,1062977070777671843),(806,855784546662293651),(807,99516876472364),(813,604185167217784900915444359316),(816,6678464537692285845532),(821,4612082381927800348697),(822,8412530533263460368412),(825,1135006622973837436),(826,69823841719803698333499526),(859,1711436585059000380),(872,131956697792617),(884,1135039063399366828),(888,140204578537530),(889,1135006066506440733),(898,1139531116543770772),(899,1040457422299799716),(903,9298235503766375211185),(950,1053962173263970376),(957,110514274730036),(958,9445818464106941382765),(959,1387177408666705940),(971,633902377990552192322054316206),(976,9297996766801333592125),(982,141304224292960),(985,1053963823134769180),(989,14794640053176776130566),(994,3514697),(995,75565722854139123649912966),(996,15089787958356128956422),(997,1031430430157873330),(998,6789226072426065059884),(1007,77077913394053208803385520),(1010,8781695141208057897161),(1011,1035927430970384412),(1012,968374536876777616),(1013,6789194543930004414609),(1014,1085497816955330684),(1015,106115020202132),(1020,7121271974300132548756),(1021,1148557008570163405),(1022,8117382639083049926789),(1023,3547421),(1026,1053962173800874068),(1029,73752592523266994701131924),(1033,1099010815733571757),(1035,1711436584387616797),(1036,1148548761762881719),(1037,1098977826827346053),(1038,9002970490153102155909),(1039,1076457628526428294),(1041,1711436585125814331),(1042,5192923331760982463072209833967816),(1048,5152291646260583638627424461422755),(1053,3547457),(1054,1139532766214004890),(1055,900808995714924616),(1056,141304359002208),(1057,774708206148550700),(1058,267426484283590783378655854660),(1059,139648849559684),(1061,1026909785281298532),(1063,17249050720),(1064,729668911339962396),(1067,126454710026372),(1068,619043772751744753206188720262),(1070,8560248627436069265541),(1071,117658617004164),(1073,954852191243370580),(1076,3514721),(1077,810737003167514676),(1079,3416421),(1080,3449189),(1082,864780198695960640),(1084,100066430959748),(1085,729666712316706840),(1088,1134996176338190460),(1090,1008895386771816544),(1094,126459139874987),(1097,1085478023464272017),(1103,1040432131384688790),(1107,1040435979809628338),(1108,229256563884092),(1110,990909029164671124),(1112,1130522268021588116),(1118,7859128216003466666008),(1119,604183655912936430035876872329),(1120,207266331328572),(1121,604186074354943536047022768328),(1123,8707894651364685938852),(1124,9408708775686597656730),(1127,9003078578194030895252),(1129,887299847174111366),(1133,73751411801025942694109268),(1134,564532698138107373520033136656),(1135,1080981020705308821),(1136,1035945024431603861),(1142,604181238061297200779406622854),(1150,8265100700813488201824),(1151,123158725328985),(1169,117661167190105),(1172,1053962173263609884),(1183,8265100711259184210016),(1186,139651399745625),(1189,1053962173263740972),(1202,109963377836121),(1205,1053962173263806516),(1217,959369537115160733),(1220,959372835784401053),(1231,123315045777652445849600045),(1233,1053962173263855674),(1242,72845197047157287634059398),(1243,8264871011734195830873),(1246,1053962173263904832),(1256,123157517369433),(1257,869299743725060230),(1258,851283137400242204),(1259,604184563013161039129321316486),(1261,1139511323186667673),(1263,1022438076189417620),(1264,968378385771700377),(1273,1130524467246309524),(1278,1085478023263002777),(1284,11806353092076257116185),(1290,1135009365041324077),(1295,1135035763589218428),(1297,1148547113166889158),(1326,56523776100114064710279313),(1327,119859250946199),(1328,1058434982672908420),(1330,968375087236694163),(1333,1013405584475791494),(1334,8560284664479895593158),(1340,3449141),(1341,995415928669397190),(1342,73753035317191152720199813),(1344,864796144299327633),(1345,187475121897532),(1346,3416405),(1348,1711436584052072507),(1349,3481957),(1355,9445602264933595521200),(1356,77380144799411771899379857),(1357,9003042533452146950292),(1358,3416445),(1360,176480005619772),(1364,3514709),(1365,9002839869819446263941),(1371,106390084249006641569333277),(1379,1098981125563719828),(1381,999917878962200774),(1383,837764099160416317),(1384,604184865318429938479321612420),(1386,130857387729062),(1387,3449209),(1390,139104127590618),(1391,972895731307823254),(1392,29319919527920164816945220),(1393,37782916796574630708518941),(1394,37782510954696409776357408),(1397,37782916774043986845630496),(1403,2150158270771006118235229424582662),(1405,9224471044370564792483),(1406,9445818464106941382849),(1408,134702322122836),(1409,999917878961709203),(1411,7859114700806403817619),(1417,869294245496012936),(1418,9002857885867424555155),(1419,7859128224799693914259),(1421,8191327264457341984921),(1423,9002857885867424587923),(1424,9003002020299303198868),(1426,1031427681110368419),(1428,1098981675520925859),(1431,9297974263098257735804),(1432,9003002018100078518420),(1433,9002857885867424719011),(1436,32644834507276465109377092),(1437,869299743993495686),(1440,574469467638996418572978274436),(1442,101167352012950),(1443,8560320698775009566884),(1444,8523368657784919367830),(1445,77078356138428424200396934),(1446,9445881522748867313884),(1447,1139511872942653613),(1454,9003074085041173471428),(1459,8892375579808369000584),(1462,633901773675301922483006242868),(1466,1148524020670529670),(1470,77380144853462115059105968),(1473,1148520721666203798),(1477,815240603533221912),(1479,9002857885317668741268),(1482,9224362949183414984863),(1485,1148522920890466438),(1486,1139543212245663925),(1491,1531277205324406809),(1492,631425589446589677585986584732),(1495,8707908163813708046537),(1499,3449173),(1501,725165861937872960),(1507,860289793879400594),(1510,128657491853494),(1512,8523364151435908800665),(1514,1008892082800304153),(1515,869298094323564692),(1516,5192928283521619269470572959350918),(1518,1085473624947933318),(1519,77380661380308928101400766),(1521,9408924972660920434871),(1523,1085496718383702182),(1525,9445872513898734067869),(1527,9003096604688644874436),(1528,132503030710406),(1529,9003002020299303198916),(1533,1085496718383702214),(1535,846777897163366533),(1539,1044961022799683717),(1543,17249050688),(1544,797232802361991302),(1545,386269332112014665571836854288),(1546,23576378033472625478598662),(1547,9002880405515030405284),(1549,9335137999664684073153),(1550,9224241334949502181530),(1554,470474041341850409802881228946),(1557,206715165941785),(1558,7932928714643804045465),(1559,206715166138441),(1560,11806208974139200626713),(1561,141304223359040),(1563,3837319101692659286036),(1565,128655344099495),(1567,7859128224800969097373),(1568,104465954168995),(1570,633902378359356468307539976326),(1574,9224471042171541536931),(1575,9003074084491283415204),(1582,11806208975238712238105),(1583,11806208975238779346969),(1584,9408924972660920434886),(1586,37782916774054981492047901),(1587,9003096605238333579428),(1589,1585320401054588960),(1590,75566866538752097593114756),(1592,31435650307129169148248093),(1593,1040435979876753586),(1595,8560194574893215694993),(1596,10367362937489367212057),(1599,9002880406064719110292),(1603,1139514621720789020),(1605,563007134200692796),(1606,7932955736791659724959),(1608,815240603533221972),(1610,1148550411634647238),(1612,1139543212379906244),(1615,8560262142083443769353),(1618,9298212976966775767068),(1619,11806353092076257107997),(1621,7121294495048188510236),(1624,9002880406064719110308),(1627,1139548708125704244),(1633,1085496718316462281),(1635,1139541012483932224),(1639,1585320401323098191),(1640,8264956585624875040796),(1641,9408708773487305965718),(1643,141302545809504),(1650,1153061708514549982),(1651,1711436583582261277),(1653,633902376256387107658975674502),(1656,1896066026564132932),(1658,633898146676459638310772990149),(1659,963870937719267480),(1660,8523368657784315240595),(1663,77380661366789881808347326),(1671,824258248752439446),(1677,819743653069250706),(1679,1098981125765111981),(1683,1031430430157873300),(1684,1153060609002873052),(1685,9003002018649834152084),(1688,1139536612759609522),(1689,1080995317913796799),(1695,9224471044371974340786),(1697,9003002018649968648388),(1699,65289927305006456155340949),(1701,37782916796577930048897104),(1705,9003002017000365129797),(1710,1711436584387829820),(1716,604184563086857925836271714450),(1719,11806353092076122800153),(1721,9445818464105330712752),(1722,9445881521099398504607),(1728,8892375584756573978788),(1729,1711436584387567645),(1730,4888526236156368524870305942093964),(1736,1148557009375518910),(1737,1148550411634622662),(1740,9408852906269715611846),(1741,9224471039423098011795),(1742,9445881521098727104687),(1743,563003283292266521),(1757,1026937276964839561),(1758,1711436584387780668),(1759,1153061707440677054),(1760,117658147291287),(1762,7084364974254185283648),(1763,8117540287062857556101),(1775,139650124783762),(1776,9371905359531524661413),(1777,8560320675682781823109),(1779,9003002016999425630355),(1780,1153060608667246805),(1782,9224471046571266031794),(1784,1148519072331612335),(1785,309517654397539374763851620377),(1787,101167352135815),(1788,604183655912936430039030988932),(1790,950359038251647110),(1797,7268845924141164167301),(1801,954875284611965077),(1802,828762948696850591),(1806,130857454854307),(1808,824257699868868660),(1809,8560158546095391252613),(1811,70125077064031577861980292),(1813,127008962560183),(1827,9408924972660920434854),(1829,619034704184649047666267979927),(1832,9445881512852389896375),(1841,9408938480159858057399),(1844,9408924972110828871878),(1846,77380661380311127124738249),(1851,8560320691627646886052),(1852,9224471041072029909155),(1855,8634112174270824333458),(1856,128658297274572),(1857,9408965510005368823991),(1858,8634058123378244501636),(1859,1053968221517553861),(1862,1053965472738410592),(1864,128657491935436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2362460 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf144c1842d05f1 0x30540d58ab71236 0xfa44c388b706ee 0x164066897c80b3) (w 0x22244478a9d10d2 0x7444c388b71302 0x1666b782e105c6 0x11541d082271799)) (q (w 0x1d2434089930df6 0x25746b782df00b2 0x153a060c3e9000e 0x1bec5ef810719fe) (w 0x1d944c9891b0b76 0x2b5c3a488170d02 0x30441a8837153a 0x1484003895d0e8a))) (q (q (w 0x18ec74340c187d2 0x41c2a983a10466 0x246c2dd86fb1322 0x1a043b289930d7e) (w 0x2b5c3a48763102e 0x282441a8837153a 0x25743a285210182 0x2822060c995000e)) (q (w 0x166448883b00b2 0x263c4e880c11319 0xb4099893d0096 0x2f32017c997005e) (w 0x181c2a8854f09be 0x11e451185631a8e 0x30629085850d22 0x301c01a82f10e71)))) (q (q (q (w 0x264411986390c76 0x1a3c02c87490d06 0x1d1420c87b5131e 0x3044b2898501b2) (w 0x25744c985210e8a 0x24f40258007131a 0xbe017802d0266 0x160c001800d0645)) (q (w 0x224c1df400d8466 0x934023851f14ca 0xd5a025c30d114e 0xd5a02cc30706c2) (w 0x9ca060c201040a 0x2e2066c2330d2a 0x37dc28f825504ae 0x297c198835906b6))) (q (q (w 0x33e18381990342 0x11f42d884c7046d 0x35e3da879681a3 0x6206cc7550b71) (w 0x34406b80d904fa 0x11641388353049a 0x166c05980ad0942 0x2c1c091812503f2)) (q (w 0x8842a7855304be 0x85c53583d90462 0xd1c1ef8179031a 0xd8c2f88df10862) (w 0x41c4c483070e8a 0x1ce4354879a81bb 0x2c1c00c834d0ea6 0x34fa071c3070e8a))))) (q (q (q (q (w 0x48c222412d8ea6 0x6dc3da40998132 0x1e6c3ca85eb0bd2 0x1d1408385f0829b) (w 0x5640ca80c482b3 0x11f43c887b50a2e 0x4c4c480dd0b0a 0x1aa42ef85eb0aa2)) (q (w 0x6418387530e72 0x14942a985e90bae 0x166a062c1070e8a 0x41c0c28b070232) (w 0x166a0b0c3070bbe 0x41c3a28161171e 0x6142f841618bbe 0x3140b08125160e))) (q (q (w 0x149428f85530aa2 0xc1c08387450026 0x9441034013881e 0x175c2ef814c818b) (w 0x5863548790829b 0x15b4645416f8f6a 0x494068814c82f3 0x1d140918b070026)) (q (w 0x177c4c48307020e 0x19cc009c159030a 0x1ce43218627068e 0x150c0bc8a1f0ea6) (w 0x175c2f48159072a 0x1d1408383070b76 0xf5c0b7414d8bd6 0x27439c844301a2)))) (q (q (q (w 0x2c1c6f88753024a 0x37dc04c84450032 0xcc4062842f007a 0x177c2f58989060e) (w 0x5640c285e90bae 0x2663a281070aa2 0x2c1c071812508f9 0x177c18381070246)) (q (w 0x5640c285e90bae 0x29042bf890e81c7 0x1d9444e8ad70e92 0x294c04c834706ca) (w 0x16ec0ac8395029a 0x177c3a28107060e 0x15b43a4414d8bd6 0x111444e88b115ae))) (q (q (w 0x44264801b0eca 0x4b400c81890f66 0x5641ca8171029a 0xc1c2dd85d70bd2) (w 0xa720a6c745020e 0x6c396844718c2 0x4b400c81890022 0x94473f416f8d02)) (q (w 0xd8c555417f8ea6 0x6163a28183860e 0x2bec0c4418f820e 0x5fe0b7817f10ae) (w 0xd1c00985430131 0x5c00c80e30ea6 0x5340b7818f02fe 0x41c18385d70bd2)))))) (q (q (q (q (q (w 0x8cc01a40138e8a 0x1ecc05f81790d02 0x5c400980090312 0x16ec18381070e8a) (w 0x5641ca85e90bae 0x41c6fb83d88027 0x4e1b183070026 0x272c4a083a51335)) (q (w 0x61c39c4035898a 0x33a004c5530012 0x11bc25d84d701ba 0xd141e28013006e) (w 0x1d141b18347007a 0x4aa04cc107060e 0xd6c290853d00ca 0x804062840f0a3e))) (q (q (w 0x1d141a380170182 0xc1c1b18df7020e 0x3704054406588b2 0x35a054c35b04e2) (w 0x3641a9801904fa 0x34405c8181160e 0x127c054824d04aa 0x16142c984a30b1e)) (q (w 0x48c2a7865b013a 0x234c6f880dd07b2 0x262404c845900ca 0xd141ef8df70026) (w 0xc1c3a28363068e 0x14940044065820e 0x194114865911a6 0x41c3a283470026)))) (q (q (q (w 0x2618383631bee 0x37dc00483d90aa5 0x1d14183801306c6 0xc1c0384009820e) (w 0x19654e88168027 0xc1c4534071906a 0x367c49d8955127a 0xa5c0b9409987d2)) (q (w 0x218423b85a306fe 0x1ffc02187bb182a 0x13c40d583890486 0x205c08888971146) (w 0x17240e8809905c6 0x15fc0388d6f058e 0x10c21d40998766 0x13c40d5824310d2))) (q (q (w 0x205c08888a31142 0x35bc16385c903a2 0xa541d9857f00e2 0x1a3c5f140438132) (w 0x2a612283248133 0x2fe2ff85d11531 0x31625d84c70ddd 0x2582067c7510ef1)) (q (w 0x1a3c72340d7800e 0xd5c449851e81b3 0xc2404481a081bb 0x1b603680790ffa) (w 0x22618383631535 0x132070c5ff01c1 0x1361e38751080e 0x3860708d331b7d))))) (q (q (q (q (w 0x148439c830b11d9 0x48e3ac873881c7 0x2e9a095c5170e41 0x247a0a6c5cd1506) (w 0x1b242d64159878a 0x2bc2534173923e 0x37c5548538815f 0x37e2e687611142)) (q (w 0x1e4c0bcc2d30d65 0x606003896e82ff 0x61e23084591d09 0x5060a080c31a35) (w 0x6263a98ded0f25 0x27820c7c53f07b1 0x46c2b3419387fa 0x874639411b8a52))) (q (q (w 0x18e462741958d1e 0x1a4348826e8337 0x1b1c36a8010833b 0x6b62c684428353) (w 0x6de528879d14a5 0x464189821b01c9 0x1fac07241b986d6 0x73e1b58311048a)) (q (w 0x7e640d822110ad 0xd941838343162a 0x3b40e788568403 0x1c72101c33f01fa) (w 0x1e140b68259018a 0x34c27e8b831a1e 0x215c57181190c9a 0x255411082310d7e)))) (q (q (q (w 0xc0c10180270682 0xc1c0b880e5012a 0x448783650ae2 0x143a1873f0e52) (w 0x215a002c31b010a 0x6e411080278462 0x3e41a080c581f2 0x1cfc3da80051266)) (q (w 0x243c1b286110402 0x1aa002c9c70002 0x27fc673889d176e 0xf6c4fe89ad1266) (w 0x33452485c30786 0x1ac4ff41b986ca 0xf920fec8e303fa 0x7e406281191706))) (q (q (w 0x22745db81fd0676 0x6e44aa86bf0ed2 0x1ed418180cd1492 0xe54308875f0b86) (w 0x2541b28df1000a 0x243c18380e500c6 0x2942002c9c70002 0x140db40cd8f3a)) (q (w 0x3244468392800b 0x14941f28b831cc6 0x88411888570a3a 0x243a282330456) (w 0x1c427b40c986c6 0x40448780438086 0x33452980c9068e 0x1d144e3830706c6))))))) (q (q (q (q (q (q (w 0x1451580091266 0x31040548ba8800b 0x140440d855510ae 0x18c04a83650e86) (w 0x108a038c30701ca 0x73c1f482df1542 0x13c3ca40cd9882 0xa61f284070052)) (q (w 0xa417a81b914a1 0xd0439287451456 0x1442b80fd0526 0x3940318171019a) (w 0x7341d985c9060e 0xa64e38a5306ca 0x16cc0dc86450f21 0xf940b68c11098e))) (q (q (w 0x2e0c069814b1456 0xd0439287290e8a 0xa407685550232 0x37c40b8800511c6) (w 0x394031809506ca 0x129a014ca53060e 0x194c22682bb035a 0x13f412c887119e2)) (q (w 0x1da45718d0f113a 0x1afc08c81530ae2 0x29244aa88571456 0x8ac11082310192) (w 0x18c01482110466 0xc1c1d985c901ca 0x28da014ca53138e 0xc1c072821b0242)))) (q (q (q (w 0xa449980f906ca 0x10c00489328053 0xa448780011456 0x82014c9c714a6) (w 0x624010c5f907d2 0x179c0c78e8119ca 0x238c3ba8de90b76 0x33603f873f14aa)) (q (w 0x20f423f801702d1 0x7ec0c4c739081e 0x1b4c740852301de 0xc1c06686d90d92) (w 0xd8c0e8857f0e7e 0x28ac00485ef159e 0x1fc487804d0002 0x11fa026ca5114aa))) (q (q (w 0x25439c80d102c2 0x7c1ec80890442 0x4041a388e301ca 0x1cfc3088365060e) (w 0x9142fb8a50803f 0x206c1b281f910ae 0xc1c07280630e7e 0x110c2538596819b)) (q (w 0x5b42d9856a81a3 0x14a42c680d30646 0x11cc12c80b501a2 0x2f40448d0f0296) (w 0x3b42aa811902a6 0x25403180cd002e 0x276c00f80e51036 0x1cfc03f804d06ca))))) (q (q (q (q (w 0x238c52a80050052 0x164e38611060e 0x20ec12183e90849 0x30ac089889106ba) (w 0x389c2c08681186e 0x238200fc90f13fe 0x8cc00680710c1e 0x290447183630112)) (q (w 0x29540048745000a 0x1b340708e80801b 0x1d2c3fd800b0eea 0x290400685dd0f3e) (w 0x2e3a28a55000a 0x17fc6df85230311 0x2942006c74b0f3e 0x3474040298db2))) (q (q (w 0x343648a50801b 0x1de43ba83c70052 0xc1c2ee879f0e96 0x243a280051482) (w 0xf92005c00b14aa 0x385400f80670152 0x9140e4813100e6 0x3d442b890f19ee)) (q (w 0xd1c06a81090202 0xd8c6f880c90686 0x1d1400489330016 0x29544e3830711c6) (w 0x155405488568017 0x206c115809500c6 0xd9452a830701ca 0x2c5158001121e)))) (q (q (q (w 0x804487400d938e 0x271c0058a2b0002 0x7c00683e4803f 0x101c4f08a36801b) (w 0x44878a55001a 0x364e3800b1456 0x3407c80c5068d 0x243c1b28a55060e)) (q (w 0x271c0058a2b0002 0x1bdc5f8871e801b 0x7bc05f8e810d92 0xa640ff8519012a) (w 0x343cf874b14a2 0x29540028a4111c6 0x2c5158001121e 0x1afc3b1400d938e))) (q (q (w 0x484045401f8762 0x4487800d146e 0x290452a800b1456 0x2952002c9c7000a) (w 0x2e2005c0050326 0x10ac19184930932 0xd6456f89d30852 0x49411088d2801b)) (q (w 0xf426f8083001a 0xd1c2a8854f079e 0xd8418388e318fe 0x148400289890e8a) (w 0xd841fe8c40801b 0x42407a8857000a 0x222006c00d14aa 0x1224524813701aa)))))) (q (q (q (q (q (w 0x44c61789ff0d06 0x2b5c434856b0c36 0x227445085f90486 0xe9c6c18ae51146) (w 0xc8c2b685210e8a 0x243c0e5858513fe 0x262449985c90016 0x342c18a41000a)) (q (w 0xd140848856801b 0x305c1de80930182 0x141b0830707e2 0x2ca442b40298e8a) (w 0xf4c28e83450212 0xa44d6800d14a6 0x141b083070e8a 0x4341e88b28801b))) (q (q (w 0x141b08017001e 0x2952014c00b001a 0x215c049804d87fa 0xa400283610072) (w 0x243c2bc866a80e3 0x1ce0068a2b0016 0x1c465883d314a6 0xa600280290fce)) (q (w 0x24c01c80c110ad 0xa44d683f1182e 0x9a014c00506c2 0xd1c04980278182) (w 0x14014830706c2 0x12014c005009a 0x1cc4d6404d809a 0x2f5c49983bd00e3)))) (q (q (q (w 0xc6c01480850ff2 0xb02039c00506c2 0xa3c25d809f00ee 0x3094174816b009e) (w 0x7cc6208093183a 0x1fa464686290866 0x40c019807106b2 0x215c039833d0fce)) (q (w 0xc1c4718c410492 0x1ca4392800d0016 0xa404287430e7e 0x13404980590636) (w 0x24c013800506c2 0x28dc0028361009a 0x2e0848340800b 0x13e2006c4010c51))) (q (q (w 0x9e1a083430e6a 0xa604b809b03ed 0x2d32019c30d162d 0x144c9404d8f3a) (w 0x161c2a74005838a 0x1746f140598a42 0x10c400388b480e3 0x1b1c38c40739172)) (q (w 0xc241de88c880ef 0x2161c4837a8107 0x12045c6870009 0x18fc00240938c72) (w 0x2fe37d8004813f 0x12060c6770009 0x19e400240c58cf6 0x33633e80048193))))) (q (q (q (q (w 0x12068c67f0009 0x1a2400240d38d1a 0x3be348800481c3 0x12098c68b0009) (w 0x93400241378d1e 0x586320800482a7 0x120b5c66f0009 0x1c04002416d8dea)) (q (w 0x63e38180048313 0x120c9c6fd0009 0x91c00241ad88f2 0x6e61258004836f) (w 0x120e2cb490009 0x313400241f38e0e 0x7e6511800483ef 0x120fdc7df0009))) (q (q (w 0x325400241fd99f2 0x8065a5800483ff 0x12101cd750009 0x364400242079932) (w 0x85663380048417 0x1210bcbe70009 0x2f7c002421b9986 0x88e3f28004843b)) (q (w 0x12112cbd90009 0x2f4400242379b3a 0x91e26c80048483 0x12125c2ed0009) (w 0x184002424d9ad2 0xae015800480c3 0x12117c22f0009 0x39a4002424f9d06)))) (q (q (q (w 0x956736800484a7 0x1212bcb5d0009 0x115400242599ca2 0x986256800484b7) (w 0x1211fc23f0009 0xee400242639026 0x8e011800484cb 0x12133cad50009)) (q (w 0x244002405b80b6 0x45608a80048123 0x12028c0510009 0x32c002426d8a16) (w 0x9e61a580048197 0x1213dce2b0009 0x229c002427d98e6 0xa1644f80048503))) (q (q (w 0x12143c6750009 0x69400242899c3a 0xa2e5fd8004834b 0x12147c9d70009) (w 0x11c00242918552 0x4b60968004808f 0x1206cc0d90009 0x12c00240998132)) (q (w 0x6560ca80048097 0x120cec19d0009 0x5bc002419b8336 0x166c9800482df) (w 0x5ea149c5cd18c9 0x54c062417b87a6 0x21aa14cc137052f 0x398c43c429d800e)))))))) (q (q (q (q (q (q (q (w 0xa741788858853f 0x1d2c25c84c314c2 0x3421b42a180e6 0xca419681eb087a) (w 0x211c3d3810f021a 0xc42f400d80e6 0x211c00684470007 0x40018862801b)) (q (w 0xa72001c44710f6 0xc43a410f820e 0x217a001c847001a 0x43c431400d9b32) (w 0x33a087c87b0002 0x1f1c08540cf878e 0x211c25c86f1021e 0x21ec00088630006))) (q (q (w 0xa84423410b80e6 0x43e00088630e7a 0xa7a0f5c2f118d9 0x268c42384490896) (w 0x1cc53084b90986 0x15b400689b6853b 0x211c0398449088e 0xbc40b7400d8266)) (q (w 0x16ec544416f8e92 0x21ac3a2825f053a 0x1cc0008863000e 0xccc19a82b884bf) (w 0xd7c1ac88431876 0x1d8c43c86b5133e 0xc08587c906ee 0xfa40d180a10226)))) (q (q (q (w 0x4e444282df058e 0x17042138421027e 0x21440e480430766 0x2a7412f80d51922) (w 0x2244444883b0486 0x11ec020843f14c2 0x1c43580010266 0x211c0b78073001a)) (q (w 0x112425c84c3001a 0x218c003886b0e8a 0x2202001c0730002 0x7aa001c003021e) (w 0x16142b1400d80e6 0x25dc18389948083 0x1cc31440a1800e 0x276039809c8217))) (q (q (w 0x2f72087c0731675 0x1cc40f413f80e6 0x68e039825c82df 0x2e6a0f5c07316e9) (w 0x1cc28f425d80e6 0xa7603982a684bf 0x45a14fc07313a5 0x1cc25c411780e6)) (q (w 0xa8e03984488543 0x2d02152c07314c1 0x1cc26142a780e6 0xaae039844a8553) (w 0x2fc2156c0730889 0x1cc67542b380e6 0x80603982008577 0x37f2112c0730449))))) (q (q (q (q (w 0x1cc04042bd80e6 0x92e039824a8103 0x3112161c0730f8d 0x1cc11f42c780e6) (w 0x76e03981da847f 0x45205ec0730179 0x1cc08e411580e6 0xb3e03983d8823b)) (q (w 0x56a143c073050d 0x1cc476415b80e6 0xa3e039828e85ab 0x15a172c0731369) (w 0x1cc469405780e6 0x37603980dc85d3 0x61a025c0730095 0x1cc071418780e6))) (q (q (w 0xc5418b801c80e7 0xbb6290873881c7 0x123217cc2950dd1 0xc4e00b828302ee) (w 0x123a059c0b30139 0x40402c431780aa 0xc761b5827c8637 0x974166825f0821)) (q (w 0x1e4438d81c7037e 0x2fc09b825d8f26 0x5841888738863f 0x1b240b6871a8643) (w 0xc8e09b87ab0602 0x1e52192c45f040d 0x3dc0054329978e 0x3da196c51d110a)))) (q (q (q (w 0x1cfc1a28341061a 0x25c41b68a4507a6 0x3f429d4331800e 0x291400389710e7e) (w 0x3dc09b8e228667 0x33440b8832d021a 0xdb415f83310666 0x2914003897107a6)) (q (w 0x2fc0b38416866b 0x1c8c60d86d9066e 0xc043d68435026e 0xc345a7823f1486) (w 0x27405680b5066a 0x5ec21a80290362 0xccc52187ad0602 0xafc1988cd102e2))) (q (q (w 0x1c4b883d306da 0x12c5234029948a 0x290c39f8183110a 0x4513893f148a) (w 0x25c401489c31216 0xca2025c98f000e 0x1b6419b807b0c0e 0x1ce432180ff0eea)) (q (w 0x5c521873f0a42 0x210400389710616 0x263a03dca450e96 0x4513807b19ee) (w 0xf1c01489c31216 0x1cfc0258b2907be 0x291c522800712e2 0x12e2c281c48053)))))) (q (q (q (q (q (w 0x25c40148363131d 0x4dc0664029800e 0x2c54199855880f7 0xdc4522873f1652) (w 0x263a07fc00712e2 0x1c4b88167860e 0x50c08e8a4282f7 0x3945a281cf00c6)) (q (w 0x206c4428a47131e 0x1cfc2aa817b068e 0x25c4522802906e2 0x464142411d800e) (w 0x3fc19580f70287 0x1c4b8811d0052 0x2fc3c84029931e 0x46e0d6811a81ff))) (q (q (w 0x476185830d1109 0xb720bdc545068d 0xe8c3b141cf8b9a 0xca6049873885bb) (w 0x23f44b88117144d 0x43c0f3841919a2 0x45e49781770052 0xe14442822d14b9)) (q (w 0x1d408b819703ae 0xfd41f983c102ee 0x43e497810f03ce 0x65208bc0bf0f25) (w 0xd9c1808893053e 0x1a41df417782a6 0x6561b58047047e 0x290a0ebc3070509)))) (q (q (q (w 0x46403180f70bee 0x54c1ad835704be 0x1c4b88365060e 0x161c0a841e7948e) (w 0x79e0f3898e82a3 0x892195c7630051 0x1da40144225827e 0x10d40f681ea8663)) (q (w 0x1a5c23140818102 0xd0c3a2810c8667 0xc2c007801717ae 0x24fc1a3400f86da) (w 0x16144c640178e8a 0x194c34189fb02ee 0x290c32b844d0aa2 0x25c41b682cf0e8a))) (q (q (w 0x59c1a3410d800e 0x21c4086821102cf 0x1d141b6832b113a 0xa41dd800712e2) (w 0x15843cc410d92a2 0xc1c1b08cd307fa 0x28cc4c787a5017e 0x1c4b88a4703fe)) (q (w 0x24fc0868a3f1486 0x472086c00712e2 0xdb400b8735180e 0x1c4b882330d2a) (w 0xdb41a3432b9486 0x36219ac30b0442 0x290c06cc161036e 0x4dc6c0410d821a))))) (q (q (q (q (w 0x291a19bc221036e 0x192c195410d821a 0x290c00389710d2a 0x254435f8a3f0d6a) (w 0xcb2086c10d0052 0x41c1e8836d066a 0x25c43a2810d125e 0x2c7c07b410d800e)) (q (w 0xcae1b683d10ff2 0x113c4fd8177131d 0x1afc198889d19e2 0x15e45218233147e) (w 0x25441dd81e71216 0x25c40868a270b9a 0x24bc0b38029000e 0x1c4b8836d0656))) (q (q (w 0xefc09280f6821b 0x5dc0a982991b02 0x1c4b88137050a 0x43439587271486) (w 0x54c4c7410d931e 0x4dc07b8d8082cf 0xc1c1ad80c31486 0x59c4c7800712e2)) (q (w 0x1c4b8836d021a 0x1d7c0a9802e8187 0x242c06189c30052 0xd1a07bca4703ce) (w 0x1682086c30706c6 0x1d7c523802f080e 0x25c418480f70052 0x242c06189c3000e)))) (q (q (q (w 0x2401740f783ce 0xf9419641678ebe 0xbc06c816706c6 0x451380f7148e) (w 0x242c52180c31386 0x1d7c003897103ce 0x23fc61b402f8052 0x2a402b80670d02)) (q (w 0x3854089825f01aa 0xa14140810d002e 0x4cc183836302a6 0x263c3a2802f0456) (w 0x30e5ea8001144e 0x5c68f81611061 0x263c183836302a6 0xbc11587450186))) (q (q (w 0x9dc0008a270832 0xadc3538024802f 0x47403c806d0a2a 0xf6c3a28107187e) (w 0x290c17b8277005e 0x45138017005e 0x9da00bc4190266 0xbc00b80258456)) (q (w 0x5c0f3890a802f 0x1b608c8b82802f 0x6840cb85bb05b1 0x7ac52340c38746) (w 0xbc1ea80c300ea 0xb72061c02907d2 0xe2444e837b0a36 0x1dfc10f881514f2))))))) (q (q (q (q (q (q (w 0xe8c06180d501d6 0x25c41f4810f1352 0xa45dd855b03c6 0x270c1ea817105e6) (w 0x83a014c02f002e 0x1c9c081811d036e 0x1fbc0b88cd11666 0x270c1ea836d0456)) (q (w 0x263a061c02f002e 0x90c09d8113168a 0x14c34087491122 0x30c1048b1304d6) (w 0x41c6688a270af2 0x8ac3f7836d01aa 0x5c4179800712e2 0x242c01780171386))) (q (q (w 0xc3c13e40298052 0x5c4e1836707e2 0xbcc0fd40c3931e 0x291c00b89c3005e) (w 0xbcc1e78a9681b3 0x36609b80d881d7 0x270c3d281eb022d 0x1b747468755002e)) (q (w 0x291c01780d90d96 0x9cc38980b881ef 0x2040f68063056a 0x3612040c7a505e6) (w 0xf3c15d800f014e 0xbcc040800712e2 0x1e940618029005e 0x36452380171386)))) (q (q (q (w 0x9da007c0f7012e 0x5c4e1800f06da 0x3e521802f004a 0x5e17a82e70139) (w 0x186a012c50904a9 0x333a014c4ff0b8e 0x6b4062402f8b86 0x64008847a8103)) (q (w 0x163c00740b98036 0x3163d3800e8187 0x3a06cc7a9001d 0x164400740f78bba) (w 0x4663d7800e821f 0x3a08ec1e9001d 0x177c007413b83ca 0x5de3d1800e82cf))) (q (q (w 0x3a0cbc5e3001d 0x143400741e38bb6 0x79e300800e83cb 0x3a0f4c5ff001d) (w 0x180c00741eb8c0a 0x82630f800e83db 0x3a10fc623001d 0x146400742558a26)) (q (w 0xa662ca800e84ef 0x3a15ac589001d 0x160c00742bb8b16 0x7c60f8800e85b3) (w 0x3a16ec5cf001d 0x174c00742e78c56 0xcae2fe800e85eb 0x3a0eec1dd001d))))) (q (q (q (q (w 0x7bc00741d983b2 0xcb631b800e83df 0x3a198c62d001d 0x18bc007433d8c62) (w 0x3e31a800e867f 0x13d21a2c61108f9 0x18443da434b8c22 0xd3e308859a869b)) (q (w 0x165a1a8c6110be5 0x1d7c3d043538c22 0xd7628483e286ab 0xc5a08dc58d0235) (w 0x12ec02443178afa 0x28641008a208093 0xd7e2c28a0a8403 0xb0c2d381870aa1))) (q (q (w 0xc1c56581f905aa 0x261c0d685210056 0x23c046808700fa 0x1cfc25984b1095e) (w 0xd7e510835f0e96 0x1f40d682531431 0x23c04680870e66 0xdde25984b1095e)) (q (w 0x1e4405c86071415 0x1e7405f825d0db2 0x28843a582011432 0x28841bb873f025a) (w 0x181c22e80b886f3 0x6b42b181f90952 0xc2c23d805f00fa 0x21c1bb8379061a)))) (q (q (q (w 0x12c4257808f011a 0x44818a210966 0x8044dd835f140e 0x5840db808080bf) (w 0x17c2c68a0a8103 0xd7c50380011206 0x17e07782011376 0x17e02f800712d1)) (q (w 0x8064dd80011205 0xc1c1a18cb106ca 0x30cc1b082c68687 0x1d2c00389691376) (w 0x32163c9871442 0xd9401c80ed168a 0x44818b8f0242 0x17c2006c9870686))) (q (q (w 0x281c29081f70586 0x261c18382c7001a 0x23c046808700fa 0x1cfc25984b1095e) (w 0x28843a5800712d2 0x21b441d8ca6801b 0x282c0f381cd18d6 0xf7c60983d31376)) (q (w 0x23c04684af0962 0xf1c4d084b3010e 0x1d2c05f8791001a 0x286410583e90f3a) (w 0x3600389691442 0x15ec076c1e700f9 0x1e7405f8791001a 0x27d4510874b1432)))))) (q (q (q (q (q (w 0x23c046808700be 0x3625984b1095e 0x339202fc2550e45 0x2d4198420b83ce) (w 0x6b402042c7867a 0x3840498bae8687 0xd7e11981f281c3 0xcc21b0c2d91415)) (q (w 0x2e21bbc1e503c6 0x1f467280bf0742 0x23c04680871442 0xddc25984b1095e) (w 0x2e21b0ca1906c2 0x3b4510437999ca 0x12bc047808d010e 0x1292076c4b30962))) (q (q (w 0xcac0d6821b030e 0xd82195c2550186 0x5dc50c436181da 0xd861b0837b9442) (w 0x6b410d8a7b030d 0xdfe2c28727051e 0x4444dd83fd0501 0x287418384f10af6)) (q (w 0x20c4d04381801a 0x44457289bb074e 0x240c027857f0396 0x6b412081fd0082) (w 0x17241c089f50b0a 0x261c29080091826 0x1c4b48a2100fa 0x23c046808709e2)))) (q (q (q (w 0x287425984b1095e 0x197a027c361001a 0x1d0c04982330262 0x1ac6a588dd0d6a) (w 0x23404384f109da 0x12cc25884af011e 0x2a142e1800712d2 0x3450e802f10ca)) (q (w 0x11ea017c04f140e 0x2c0c0a78b4501fa 0x240c15d83650242 0x31418389bb0002) (w 0x3b4510807d130e 0x21c0038969005e 0x12c4257808f011a 0xbe0278a070966))) (q (q (w 0x3b40628b1b0401 0x28840278a07056a 0x12c403e81ad130e 0x21c047808d095e) (w 0x1ccc12040838966 0xd3400082531206 0x13c503800d1376 0x1f40d689871442)) (q (w 0x23c04684af0962 0x20e04184b3010e 0x288404187a51431 0xdea017c02f13ea) (w 0x13c503802f0ae2 0x288402d8986805f 0x20e119855480b7 0x261a02dc05b1415))))) (q (q (q (q (w 0x234043807d0496 0x12cc25884af011e 0x16c48180011376 0x9aa02dc04f140e) (w 0x1f2c14081530852 0x3b618381310466 0x198c01d8089130d 0x24c098823315a2)) (q (w 0x1c4b48743009e 0x954252405b80b6 0x15c403e81ad056a 0x12bc047808d010e) (w 0x13c50384b30962 0x2bc113414f81a6 0x87405c825f0a12 0x2fc0d6821b0742))) (q (q (w 0x21c510807d130e 0x12c4257808f011a 0x2be069802f0966 0x1c6405cc0bf1441) (w 0x282a100c02f09c2 0x26ea10ec4ab035a 0xa6448180010602 0x36ec05c8721043a)) (q (w 0x13c503820108d6 0x2b8205cc05b005e 0x281c27884ed0b86 0x360068a1d009e) (w 0x113400681370171 0x113c3be88448173 0x28844fa80bf0d06 0x281c27784ed015e)))) (q (q (q (w 0x16c508802f009e 0x2ba05cc1370172 0x2e412a800d089a 0x79c1d08378815f) (w 0x340f280bf005e 0x281c2278a0b0172 0x284405789f5009e 0x5ba006ca2100b6)) (q (w 0xcb438c872303da 0x36ec26f84e10662 0x34c12a814f0956 0x15d403e89f5035a) (w 0x21c006856d0ae2 0x12c4257808f011a 0xbc0278a070966 0x2502006ca1900b6))) (q (q (w 0x1ce2017c8f30002 0x99a027c5b50b6e 0x29941df405b82a6 0x2bda03ec27b02a6) (w 0xa3c039400d801a 0x21e290834280e7 0x1ce203bc16d00ed 0xf4458f408d860e)) (q (w 0x104069832a811f 0x2012020c521035a 0x1c82057c6c70daa 0x1a6402f40b98566) (w 0x53e169809c80bf 0x12aa0b7c277001d 0x29f4568420184aa 0x8cc3a181310bf6))))))))) (q (q (q (q (q (q (q (q (w 0xc1c4c5421d8126 0x92e36c84848483 0x317a0d1c1a30e3d 0x6c40a742538766) (w 0x53e16082b9014e 0x54c09b82f704d5 0x104a0d8c22b06c6 0x262a12fc193017e)) (q (w 0x2012135ca2d0362 0x9412e87550ea6 0x2892012c0bf01a6 0x92a12ec153185a) (w 0xfe407f87770b4e 0x92c18f427b8e96 0x9ec1e98a250c0e 0x2c045178a2d01fe))) (q (q (w 0x1fe517807f1462 0x89c37782591315 0x2fc3af813703f6 0x1fc516826b0602) (w 0x9744c541fb9462 0x241a120c24106e2 0x26fc5188241005a 0x9ac03f875f03f6)) (q (w 0x22c67a825680ff 0x8920fdc0bf03fe 0x20143aa8203046e 0x1d0c22d81fb0d8e) (w 0x230a0fdc07f0126 0x9412b871909ae 0x1fc049808b0e86 0x7ec1df4025817e)))) (q (q (q (w 0x2fc01683a1137e 0x9b41358a3103fe 0x1d0c119819b015e 0x3b403f41fb80fe) (w 0x262c0fd890706de 0x8960f480fe81db 0x941df83a1015d 0x3b403f81ff017e)) (q (w 0x6dc43140259462 0xdc4199819d0aaa 0x9404987430466 0x9603f81fb120e) (w 0x1fe32e84d70e31 0x2ca057c3eb0019 0x8740aa84d10596 0xc401d837100e2))) (q (q (w 0x24c09882330cc6 0x47404e40318e86 0x960128a2c8077 0x28a059c2b30e3d) (w 0x135c25440a3804a 0x56c52c40ed8956 0x1d0c1b88082833b 0x28f41838c2c8107)) (q (w 0x7ee1b8899902a6 0x7fe09b8153042d 0xc1c0a98e15047d 0x8de0dc8b66842f) (w 0x9061e38de106e5 0x4dc5328ddf1b01 0x26641b18a3d02a6 0xa12125c9cd14b2))))) (q (q (q (q (w 0xc1c19c81390226 0x94c1f4827c84af 0xc1c1b18257106e 0x38540ce42578392) (w 0xd8c1838257128a 0x914083893901aa 0x43408480f50006 0x24540008a310e8a)) (q (w 0x6764cc824b03f6 0x54c12bca651479 0x6746ef899906c6 0x60c12b8002833b) (w 0x28c44cc83630e8a 0x7ec48a824b0002 0x60c0a282c28307 0x1064183809102a6))) (q (q (w 0xd8c0ce8a5b0482 0x92c0008a311332 0x11602281fb122a 0x246a048c30d1b35) (w 0xa820a2c95d0322 0x5520c1c0f50212 0x266a0c8c0690b26 0xef40ac419d9956)) (q (w 0x9541964159833a 0x1494151419d8186 0x7bc0ee809c83f7 0x54c6168a3883bb) (w 0x9ba120c36b0142 0x272125c2450442 0x1cd404c425780c6 0x54c06e4259947a)))) (q (q (q (w 0x28e451e836b04b2 0xefc39a829681bb 0x65451c40dd81ba 0x37451e80e5012a) (w 0x3763a2810c812b 0x25604a81371471 0x39604a812104c1 0x1cdc1b581531859)) (q (w 0x1cd46164195812a 0x25ec3c7815301a2 0x15ac072836b03ae 0x1c04a8121032a) (w 0x396003891881a3 0x111c03081370419 0x343c1b58b4514ca 0x25409080d102a6))) (q (q (w 0x1a414c820080c3 0x42c63b40958d32 0x3461b383fb053e 0x1ca01ec03d1c15) (w 0x6d42dc407385b2 0x6d62ea8bf2832b 0x17543a785231049 0x147408488428403)) (q (w 0x48e04f812284b3 0x24ea12ec73b0651 0xc8416a8261800e 0x27c046826084d7) (w 0x9ac2f385d51296 0xbe030802e84c3 0x9ae49d85930809 0x1d1459482590be1)))))) (q (q (q (q (q (w 0x3bc040425986c6 0x3d4001860f0103 0x9b61b188f30212 0x43432781530f99) (w 0x9ac3a2836304da 0x250449d802f129a 0x195410880dc84d7 0x1d24226888910de)) (q (w 0x1444a985530d06 0x98412e82c30ada 0xc1c4a785210642 0x253413589470e8a) (w 0xb0a028c93b005e 0xaf41a381010c1e 0x14943a2830706c6 0x1d2c4ad42618a42))) (q (q (w 0x1cbc130405180a2 0xf94036864e84db 0x2e3c1a3895b0012 0x1d1418383650202) (w 0x14449d802f129a 0x1e6c0b5856280db 0x148416c81e71cc6 0x256c3a28757129e)) (q (w 0xf9412c416b87d2 0x224441d825302d6 0x9ac4a386831856 0x256c00489170086) (w 0x23cc017894d1276 0x2504028895900da 0x253412c893a80db 0x3104161416b805e)))) (q (q (q (w 0x1d1418383630112 0x5ac1f284070eae 0x256c004806d12a6 0x144017894d1276) (w 0xb646a1402f800e 0x1b61888e7880a3 0x3460a980ef01a1 0xba0b5c1370e41)) (q (w 0x24ec1838281096e 0xc1c140402f800e 0x9760a4825c84b3 0x24f2013c743004d) (w 0x1cac695402f805e 0x4041b8819084d7 0x82e0bb820a8323 0x9be29082d90a9d))) (q (q (w 0x15420bac4c702e9 0x9ee3a284610212 0xea05bc0b70695 0x42c38d403b83b2) (w 0x2fc09b8297863e 0x2fc14b429f8406 0x167c30c42038406 0x18447a42978c36)) (q (w 0xaf616c8aca8573 0x1474330800b10a1 0x10241c5400b9652 0x74e36481d28587) (w 0xb2e4b6800111e9 0x1f603e81530499 0x2b2a065c1490195 0x15fc2b681e70ef6))))) (q (q (q (q (w 0x25b44b7858112ce 0x259a126c97b0af2 0x3a188c9730d06 0x30c165431f83ba) (w 0x8c13e42cb8532 0xa8415483508047 0x24240008a248543 0xca60b082aa8643)) (q (w 0x111a195c0011219 0xd0e00d80110032 0x1cec69484c10195 0x31c18c4207840e) (w 0x1cf42f3804c818f 0xd36030895c8633 0x25cc4bb80930131 0x371c07643618d06))) (q (q (w 0x25ac0c3886b14da 0x181c0fc802b03fa 0x259c043877b0b0a 0x25ec0c0895d06c2) (w 0xae2015c7490d02 0x3b64ae896d0002 0x95418f402b8056 0x16ec3b9836883f3)) (q (w 0x11e023891483fb 0x2404341805b1219 0x245405f8047035a 0xcca023c9111212) (w 0x1d1417642b9847a 0x8e611c802e863f 0x15ec199c5c91915 0x245404c891086c3)))) (q (q (q (w 0x88e069822286cb 0x1614092827b0541 0x1d1402580411662 0x299408a404b8a42) (w 0xecc0238360822b 0x23c4396824f11f6 0x58445e804b1202 0x1d7c48a800906ca)) (q (w 0x1c47a89091222 0x5dc0f380fe8097 0xd94396804b0543 0x12e4888909122a) (w 0x206447c839d1915 0x93c47d80bf008e 0x1cb415085c30abe 0x241c48a89091222))) (q (q (w 0x54c08a43618096 0x4444788b8b06c6 0xa842af83610bf2 0x1cb40b0824f11f6) (w 0x242448a800711ea 0x245404c804b1222 0x1ad414f404b9222 0x26642d8a8b0ca2)) (q (w 0x16ec2e28beb11e1 0x113c04c806a8223 0x1cfc24080cb121a 0x242415081110a5e) (w 0x23d448a874b0f3a 0x1b641ba4099800e 0x1d2c069821b0406 0x32e05f879d0742))))))) (q (q (q (q (q (q (w 0x4b41ba86d90631 0x240404c89070a42 0x1cfc3ce83a10196 0x244405f804b1226) (w 0x23d448a8909060e 0xa7a023c007008e 0x1b5403f404b8e96 0x109c16f81fc80ff)) (q (w 0x2244447883b10d2 0x11c47b4099872a 0x3fc0f389088197 0x44648a80d90e96) (w 0x8a08ac73d0369 0x444488402381a2 0x4461ee802e81a3 0x23d2012c02512d9))) (q (q (w 0x1844bf412d849a 0x6d6156855082c3 0x3bc040885d054d 0x20608d81ad00d2) (w 0xba0fec2b7005d 0x1474304420384fe 0x93e30483408437 0x765948b150039)) (q (w 0x236a120c2411329 0x77c4bb421b8436 0x244ca427f800e 0x9044888001145a) (w 0x28b43a2821a8013 0x17d43fc421b84fe 0x9fc0478b290c12 0x86c106408f87a2)))) (q (q (q (w 0x86c1e8820c8437 0x244bb421b8a5e 0x2610d89c9000e 0x23c39582811329) (w 0x2451680011392 0x2652047c2411222 0x44e4808f07fa 0x9044888009145a)) (q (w 0x237a004ca59041a 0x9843a2808900da 0x237c028860e80db 0x1b437588cf09c2) (w 0x2d3413087390d46 0x1d1452c884f0e96 0x1c4bb830701ee 0x265400483e50266))) (q (q (w 0x43c202899480db 0x20ca044c00712ee 0x2161cd8c5d010a 0x9d404283e91881) (w 0x237c1228329041e 0xc1c086810901ea 0x2444036822b132a 0x24d44d787450112)) (q (w 0x272400389770012 0x4120891080db 0xa1a044c9c9010b 0x224516408f8e6a) (w 0x25dc0ef806d0113 0x2ffc00e406d800e 0x237c127401d86e2 0x28b40ef8b290a3a))))) (q (q (q (q (w 0x25dc00e89110002 0x214516401d800e 0x25dc00e80858e8a 0x764e4806d000e) (w 0x40406e81430c11 0x1b60038977060e 0x18240eb81251471 0x50e003897701ba)) (q (w 0x50c08480f50651 0xc1c3a582610e72 0x295c52c800712ee 0x24d403689110086) (w 0x7404489950012 0x1c4bb80851392 0xff413e40099392 0x2844ca836714b2))) (q (q (w 0x101c13e40098012 0x26541b18a59003b 0x2400389770612 0x1b61e7802e8013) (w 0xba042c3db005d 0x8ac01740898792 0x50e17b802e8143 0xba0efc22d005d)) (q (w 0x1b6c017420f8dc2 0x8ae365802e8437 0xba116c29507c9 0x1b8c01742418582) (w 0x98614a828c849f 0xba13ac2f3005d 0x1e4017427f8506 0xa0614a86ea80f3)))) (q (q (q (w 0xba141c2950ddd 0xac401742878d9e 0xa7e14a86ec851b 0xba03ac075005d) (w 0xa540a342a79626 0xac66c2802e828f 0xba15bc7ed005d 0x39dc017426384c6)) (q (w 0x3a614a80e88583 0xba073c29501cd 0x2ac01742f393fa 0x15e02b802e8157) (w 0xd2037c06f005d 0x2a40174035852a 0xfe14a803e8153 0xba132c265005d))) (q (q (w 0x8bc0174247848e 0x3ae075802e845f 0xba00bc017005d 0xa5401642f78626) (w 0x53e0a7802e805b 0xba0d8c1b1005d 0x68c017423b8476 0xbe563802e8347)) (q (w 0x22f214ac32b1389 0xc43d43138202 0xcae00c80110633 0x23da14ac2951451) (w 0x25fc4c583618002 0x8e4107866486cb 0xda60d88008841f 0x198a195c01b0655)))))) (q (q (q (q (q (w 0x44fb436b855a 0x4517436f9202 0x1844c643739226 0xa4e35f829286eb) (w 0x1020bdc17b0cc5 0x28f409989450afe 0x98a020c5791462 0x18448d42638e82)) (q (w 0xde648f800111e2 0x68a067c73f019d 0x1d5449441e583ca 0x55208bc11704b6) (w 0x246a12dc0fd00ba 0x89c08b837b87fa 0xc0449c80bf0f4a 0x45e1bc8935026e))) (q (q (w 0xde649a81b11235 0x334147855d0939 0x6ec12f87b30192 0x54c14281ff042e) (w 0x1d7c48d830704fa 0xde449a8137045a 0x45c49587450016 0xc2400e89388017)) (q (w 0x22f2005c91b0016 0x40407a81090006 0x1d140178247003b 0x3942bb800a805f) (w 0x39667b801c8017 0x2662bf81d10131 0x185208bc30b1cf1 0x1a64095424785b2)))) (q (q (q (w 0x97e1bd800a8257 0x24a405f8137044d 0x97c0e083010c0e 0x1e620e0c00b0f4a) (w 0x1e9412f81c1017e 0x24d449c892d0016 0x2a0b3c1670017 0x4ec00540fb81f6)) (q (w 0x70610c82928277 0x2a10cc2250089 0x1be40044107820e 0x97e3ce8008844b) (w 0x1cd40dc81370191 0x1e74022427d8326 0xa3e187818a850b 0x5fa149c2090165))) (q (q (w 0x9dc026809d0e4e 0x1b243a580d90412 0x3640f580b303d6 0x1bdc3c886c90dee) (w 0x12026c74b01b2 0x4400c82ab088e 0x36407f81e90036 0x111c04a40058e96)) (q (w 0x6c00880190656 0x12e06c804a812b 0x13402586d90009 0x1cac3988774800b) (w 0x13637c81788097 0x6bc0a0826f025d 0x1600280448167 0x9ea06cc2550e41))))) (q (q (q (q (w 0x26344c288790a42 0x1ce3a2807281ff 0x248c097c1e70089 0x28020a0c57f0266) (w 0x5dc02041798542 0xbac2bf8a0106ee 0x91a020c1410ada 0x15b42a5883f025e)) (q (w 0x248c17585210afe 0xa8402241418266 0x1c94491857f1402 0x28020a0c1410266) (w 0x4cc491857f0416 0x5e20bfc76d008a 0x15fc0a0804504a2 0x259402081331246))) (q (q (w 0xb740bf41418266 0x15fc17581410082 0x9d461d81fc8083 0x175c0054141854e) (w 0x5fe2ec800a82f3 0x6be17e84e314ad 0x79e31e8229168d 0x64e0c982d70199)) (q (w 0x2a105c39d1b79 0x2dc38c41a18342 0x1b413a81fc816f 0x2062c980808453) (w 0x186409e84fd193d 0x6b40e285f90226 0x161429080d3010e 0x4f60bb8044810f)))) (q (q (q (w 0x262a0bbc0050011 0x24003896d0362 0x28e3ce80a2835b 0xb0a0e2c1370011) (w 0x28c01642038406 0x6b40228061120e 0x23c111402d8012 0xb44c5408f8236)) (q (w 0x226044800a805b 0x62a051c25f0089 0x1c076411b80c2 0x1d0425e804881db) (w 0x6b610180448093 0x80e12782870655 0x49e09381ed0ac9 0x8ea0f4c1e90089))) (q (q (w 0x401681330406 0xee01d800a83db 0x272a0c1c183119d 0xb44df420382ee) (w 0x1062c08040805b 0xc6a084c1090309 0x191c0d741858e8a 0x8ee3a282d4835f)) (q (w 0x8da0a7c29d029d 0x22c03b4237826e 0x91e1b1824a80ef 0xbda125c0930571) (w 0xd9c011424f862a 0x9461b8825a8047 0x83a12dc3030255 0x1d0c08b420f8e76)))))))) (q (q (q (q (q (q (q (w 0x8a60508228822f 0xa420c1c7450305 0xdc410e425f8e76 0x85e1b18216843b) (w 0x2ea0fcc29903f1 0x18403e40bb859e 0x73e1dd81ce80fb 0x120bdc74302f5)) (q (w 0x1d2c02240998132 0xa463ab8044850f 0x11214ec7530089 0x1e0402242a18eaa) (w 0xaae3d28044854f 0x11215cc4070089 0xff402240bf817e 0xb561fb80448587))) (q (q (w 0x1120c7c18f0089 0x103c02242eb8c0e 0xc0e206804485ef 0x11218dc3ff0089) (w 0x102c02243798802 0x6260c4804486f7 0x112062c0c50089 0x1e6402241eb83d6)) (q (w 0xe0e3c980448703 0x1121c2c7950089 0x1e6c022438b8f22 0x57e0af800a808b) (w 0x2a0aec15d0015 0x17a4005416382c6 0x3e607c800a871f 0x2a078c0f10015)))) (q (q (q (w 0xf4400540f381e6 0xe5e1ef800a8727 0x2a1ccc3cd0015 0x784005439b8bd6) (w 0x40e081800a83c3 0x2a082c1050015 0x634005407980f2 0x1d603a800a831b)) (q (w 0x2a0eac1d50015 0x65c00542f585ea 0x47608e800a832f 0x2a0ecc1d90015) (w 0x67c0054085810a 0x2e0cc800a833f 0x7d20b4c17102d1 0x5c41a8419982e2))) (q (q (w 0x5c60b8822c83eb 0x7a41598b7d030d 0x67434c83310366 0xacc6b941b384aa) (w 0xd4609b80c0845b 0xcf416381d90139 0xb26164888883b3 0x21d20a6c3bb0299)) (q (w 0x112078c10301e2 0xe42022c2910572 0x22413f824f02c6 0x58e16e8b208207) (w 0x159202cc0fb00b1 0x3ee29082d9025e 0x2da127c0bf00f5 0x1b4c045825f02da))))) (q (q (q (q (w 0x22e0028149040e 0x175465b81d30eed 0x2de39e8b6d0bce 0x6520a4c8930139) (w 0x126c08a4195837a 0xb0c0c541158926 0xa1c05f838307a6 0x144438f41bd8f56)) (q (w 0xca41a841d38db2 0xc8c00883430032 0x4fc18d809d03a6 0x2fc143838306f2) (w 0x1c9c1a841d38f56 0x169c1758779077e 0x274095838b03a6 0xe0c1bc813f0636))) (q (q (w 0x6f43d580bf050e 0x6f61a180c0827f 0x74e39682a1053a 0x232103c2b902e1) (w 0xaba046c7430126 0x26f212fc2a1053a 0x8640de427f8656 0x2e20dec13d03a6)) (q (w 0xe2c1c18209037e 0x46457e40b9826e 0x27208cc69904aa 0x11a104c3790636) (w 0xed41c2431b8002 0x6415181b48647 0x4043a280110036 0x2e20dac2dd021e)))) (q (q (q (w 0xca635086a5027a 0xa0a15ec12f0579 0xca600284e50652 0x6c00c82bd10bd) (w 0xca411583430022 0xe2a194c2dd09ca 0x113c59c4351825e 0x16ec012c007004a)) (q (w 0xe021bcc13d0d6a 0x3c38682770412 0x289401681f1025e 0x15b40208575120e) (w 0x7c6194813d06f2 0xca6150829d0ed9 0xca405f835113f1 0x7c609e84e503e2))) (q (q (w 0x1a0405f81d30171 0x2e609e84e503e2 0x97c09e83511469 0x2e605f84e50172) (w 0x4f40f8c5ab0431 0x9fc16181288433 0x15ac15d83810376 0x641a1812f0ac6)) (q (w 0x641518e910253 0x2fc10c81a90036 0x4f427280b90d8e 0x59a00dc1190033) (w 0xc8421080b98392 0xe040fc83e91212 0x8b409e809b03d6 0xec43b488a31076)))))) (q (q (q (q (q (w 0x3a44115801b1382 0x1ad42dd80051476 0x6412a813d09ca 0x4a200cc13d03e2) (w 0xd4439782a1053a 0x2fc09e84e50032 0x6e2a38e128033 0x59204dcb290039)) (q (w 0x13ec0bb41198616 0xe6c1cc877882cb 0xaac1c141bb8e7a 0xd441df41f1817e) (w 0xdf44af42198182 0x2c00f89d502ae 0x25cc16580370342 0x59c17d854b115a))) (q (q (w 0x108450481050386 0xb439b872b04a6 0x221c1c484190002 0x222454e88911076) (w 0x2e003824d0056 0x25ba0abc0bf0705 0x1d942dd854b05b2 0x9340158889153a)) (q (w 0x1cdc395800712f2 0x94e20c8001005a 0xc4400680550921 0x113423086b712ce) (w 0x41417d88ad12e6 0x13541298d831aba 0x30c441187650b76 0x4016895f07d6)))) (q (q (q (w 0x20ec45989630832 0x1f144448a9d1122 0x2c126802b111e 0x1c14d800712f2) (w 0x156710895c8017 0xe1c0088179033d 0x9040fe88cf0456 0x1cdc39581df0286)) (q (w 0x36c1ca8079020a 0x1bcc20c8001005a 0x1c02a800b01d2 0xa140ab400b841a) (w 0x140e8842107d2 0x20ec39880e7041a 0x2c126802b1122 0x9fa02ac007051e))) (q (q (w 0x2642f385d502da 0xb409980b70096 0x93401584190002 0x2c02a821b000e) (w 0x2e106800b050a 0x9fc00282eb069d 0xe141c186a10502 0x5a441e404b8e62)) (q (w 0xd3c13f82eb172a 0x1cdc39880050d92 0xb3416b803c800b 0x1a841c581bf0822) (w 0xc9c02580050502 0x1dd43bc8111072e 0xbec18383090e62 0x118439b872b0a96))))) (q (q (q (q (w 0xb400e88ad08ce 0xc3418c84190002 0x16099800b0616 0x222454e801f1321) (w 0x1a0c4c2403d8e92 0x265c01e804b9322 0x152c2b682fb060e 0x22b423087370e56)) (q (w 0xc64000802d003a 0x1064099830b061a 0xac201ec0050016 0x240a1805584fa) (w 0xbec23080370612 0x22b417481330632 0x1064000802d003a 0x2c01e830d0616))) (q (q (w 0x10c16c898c80f3 0x21420c8001005a 0x1cac2a5830700f2 0xb409983190e6e) (w 0xc3418584190002 0x68201ec00b007a 0x1e60e181c9010a 0x50c185830900a9)) (q (w 0xc24183897c80ab 0xf44cb40998016 0x160058307000a 0x285402a403d8146) (w 0x90202ac309072a 0x208c02186b5010a 0x109c16f8997027a 0x2a74448883b00f2)))) (q (q (q (w 0x7c4cb40799112 0xba401b805500f2 0x118404c803d132a 0x2a7400e82fb115a) (w 0x15b400287491112 0xc6439b872b0a96 0xb4099830b061a 0x2c18384190002)) (q (w 0xc6417d83071322 0xb400e8133061a 0x2c18584190002 0x118417d83070096) (w 0xc3418c801d115a 0xb4099800b0616 0xfa002c4190002 0x60c0fa84c70d2a))) (q (q (w 0x11a411e88c70cc6 0xc2c39b872b0e6a 0x51c1698382803f 0xc2c184873104c2) (w 0x15b413d8040806f 0xb40e880b8807b 0x3fa01fc4190002 0x322c34189850b0a)) (q (w 0x12e4c689971322 0xc6401e85bb060e 0x2c099830b061a 0x1cdc20c8001005a) (w 0x544cb4055800a 0x2c183830900aa 0x5d40518776802b 0x179c2ea81110022))))))) (q (q (q (q (w 0xb4398872b002a 0xc6400284190002 0x4cc005830b061a 0xb740218996802b) (w 0x11a40f6820f02f2 0x141838735002a 0x4cc185830d0632 0x1064000802d0016)) (q (w 0x5e40d48008802b 0x1cd423488c7003e 0xc2c1868319047a 0x7c00c8994803f) (w 0x231c00a8005060e 0x1064000802d08d2 0xc3418c823d0e6a 0x7e00581330616))) (q (q (w 0x231c00f85d515b9 0xb439a8469047a 0xc3418c84190002 0x14099800b0616) (w 0xe0c010838a803f 0x1cc43b886a10043 0x28c01b40558b76 0xebc02a81890d66)) (q (w 0x179c2ea839b0022 0xf4398873501ee 0x4cc185830d0632 0x1064000802d0016) (w 0x54002803f0e6e 0x106401a804a8023 0xf400a801f0022 0xc1c18c80050b76)))) (w 0x2c184830d0616 0x4cc20c8001005a 0x58e6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,729663412841750553),(2,12013019161),(3,53),(4,240),(6,262470491963644309505084358662),(7,9445732883617782431840),(9,968378385771700371),(11,11879563308),(12,132507057758304),(13,995407681258299541),(14,959366237305086017),(16,5192915900489135668468230031638560),(17,125907571843255),(18,633889377167519425908632649801),(19,574473397053909695618212077732),(20,106390084249003342296588320),(21,1693452421843918900),(22,14228652116),(23,959369537114349612),(24,8449581679838867169413),(25,959366236768223379),(26,1135012671696379949),(29,95668316930076),(32,13422501913),(33,563003284097572889),(34,130856783405239),(35,12282167320),(36,8892375604550803562701),(38,75566756119536571266883759),(39,1099002568590639259),(40,9003002018100078477408),(43,8560118003803140374572),(44,9003002018100078125084),(45,15973785783),(47,9445818463005349118048),(48,1499289),(50,1878069770600325149),(53,12544240887017348177993),(54,106115557138476),(55,9002857884217955745836),(56,8560320675682781962373),(57,9224362946984592973920),(58,79724055724060),(59,1153054011530453200),(61,132507124678822),(62,1099004216583061687),(63,633899053481513820926045339853),(64,118211795820697),(65,125906229338259),(66,103915995889692),(67,58491711485977407433062046959803826201),(68,103916398542876),(69,1153060609002873032),(70,1126025815018365109),(71,8892402618450308407449),(72,9224471039423098036371),(73,1876195),(74,72846414689904786288672833),(77,73752334156245677089398849),(78,11678236816),(79,1925347),(80,12148056108),(82,1139511873009786908),(84,6789226067477725773868),(85,9003069581441411350572),(87,17614096549201299612075530763752308742),(89,604181237950477097808719700064),(93,65289853472986468395139220),(94,9334894775594569187481),(95,1974511),(96,130857454813382),(97,119311307448416),(98,17248559200),(99,6863008549520194945173),(100,130857454813350),(101,1245208),(102,130857454583974),(103,1153060607593242805),(104,139098422247448),(105,16175145161),(107,12886376512),(108,77380144857964063338397792),(109,1135009372758876221),(110,959367338091905172),(111,37782916756040583989141529),(112,129757741752521),(113,131953946157188),(114,64685390486616308928651329),(115,837768491099988013),(117,1153027620231094316),(118,14228553793),(119,1908937),(120,7084364964907463475228),(121,117107988783132),(123,139103053717600),(124,99516071190556),(125,118211795402848),(129,9224214307852568068124),(130,117107988668444),(131,117110136283164),(132,117110270763141),(133,12953460894),(134,1098978926540390548),(135,119311307055200),(138,9335038906727443013831),(139,1126025815018348707),(140,1098981675319451796),(141,1474713),(142,88520417607708),(145,1099007515789058226),(147,7969961829223414095968),(148,633897239834439900610678063200),(149,9445818464104860745873),(150,98966247776308),(151,14967038048),(152,1908965),(155,1974505),(157,88520954478620),(158,17248952416),(159,16980517057),(160,4746561748936031561914460931162156),(161,16174686252),(162,106115086319644),(164,8892235968219853406366),(166,4612122914323507159065),(167,8707723493684836311084),(168,7933059328379048050841),(169,1499303),(171,140754267545790),(172,851279839670779932),(173,8892235968220457369758),(174,102815008776220),(175,102814740275228),(176,12886155328),(177,9002997515050206527584),(178,11807055653618126790685),(179,121510329843740),(181,1153054011731607728),(182,16175194347),(183,77380144785897670455730272),(184,9298023808194400591901),(185,76473450488743443911147548),(187,2072672),(188,121510733455388),(189,4706086072897495897044092261384356),(190,8228112653018759348398),(191,139103053766684),(192,1753268),(193,8744716073121437098146),(194,990910129817165977),(195,1053962173867958469),(196,1958123),(197,1491124),(198,121508719763484),(199,1958063),(200,959377233696522393),(201,1085495066834231471),(202,9224362949183414722711),(203,121509792972828),(204,7084274890716094791709),(205,134156258156708),(206,77380144776888824685133920),(208,8117414157133011845148),(209,77380144857966262831267884),(210,104465887019158),(211,138550612820031),(214,9224218816401005469740),(215,130307497607292),(216,132503433551916),(217,5192893617270735534276839502028896),(218,70730314867715269306032224),(219,1368227),(220,1433767),(221,9445872513898264354844),(222,72846562335930364844408928),(224,4612140928722553643037),(226,233),(227,9445818464107210014865),(231,37782769240634789804220445),(233,138004683096268),(234,88521357598748),(235,12282405014),(236,77379443800615671177150492),(237,106114550341785),(238,95668317397088),(240,88520954880028),(241,121510330736736),(242,633898146676459623464479490092),(243,8560320691627378516131),(244,14967070816),(245,14966579296),(247,88520954880096),(248,137455128289470),(249,125908377215140),(251,1126034061355532451),(252,77380144785889425058111584),(253,117112149655684),(255,16175161527),(256,77380587534778690275287240),(257,105561438552128),(259,76169411045737387432189981),(260,12953575568),(261,14020088499304699273275),(262,1966260),(265,7859159753297432559769),(266,1099010816069116068),(267,132503433552008),(268,77380476899357391788245088),(269,139104396091436),(270,1031440875048452249),(271,122610378874976),(273,1085498367248359625),(274,16040943791),(275,9445818464106941358256),(276,869294245294473260),(278,9445818464105330712734),(279,134155788124204),(282,73753035317168062841659525),(283,132503500611720),(284,125906229436460),(285,8117540287063797440674),(287,1085468677548261512),(288,8707709976288884260908),(289,3547417),(291,1044935731011936392),(293,1099004216650145925),(295,16174858406),(296,972877036053012613),(298,132505178546272),(299,95668116070537),(300,12752183477),(301,1153054011731550353),(302,139103590564018),(303,138004011778148),(305,132506520821804),(306,1153054011731836972),(307,15973785766),(309,990910679572963476),(310,117112149827765),(311,9003002018100078084192),(314,12953460780),(315,132505178087520),(316,139103590449316),(319,1053962173263904920),(321,9298226494919463764013),(322,17249050865),(323,2072827),(324,15973810339),(325,132506923630790),(326,130304812916780),(328,2056379),(329,633898146676459633364312506464),(330,1026937276159164516),(331,12986944727089064575008),(332,119310501748832),(334,2056427),(335,9298240007368015970349),(336,2056411),(338,129203489095812),(339,17249034479),(340,120407396073604),(341,17248952513),(342,108312768168068),(343,1053967671761666148),(345,16174686366),(346,119311441666144),(347,1085497816954929196),(348,12819325111),(349,119311441272928),(350,118211795796064),(351,139101174407331),(352,8560320691627646812204),(353,12953575607),(354,16912908412),(355,9445732885817342435424),(356,207266331328604),(359,959382731456159892),(360,4612172442925433061408),(362,12953575611),(364,119311441764448),(366,121510733455456),(370,8892235967670567338142),(371,141302076547168),(373,14967070935),(374,9224471039423098298546),(376,12148170884),(377,1085478023262838828),(378,121510732496924),(379,12819292319),(380,1135039063399366701),(382,139104127500388),(383,864790645331607616),(385,12819292335),(393,959366237305085976),(395,99135754568056224639819793),(397,100615515185217),(398,104465887019161),(399,9224389968582357196978),(400,117661972496449),(401,96723511428158030262796320),(402,1139543212245557449),(405,1053962173263577153),(406,9445723876418527690848),(408,9445732885817342951520),(409,4612154446120854454301),(410,1098984424098521236),(411,132504104640675),(412,3449113),(414,9445732885817342558304),(415,8191345279406278180960),(416,846777897163456660),(418,1004422578033639521),(421,941364485729419361),(422,12080848948),(423,977398780306587745),(424,1153058959533989984),(425,977398781112287329),(426,837753651719577661),(430,9445818464106740031689),(431,125908377215157),(432,100065759371329),(434,116561118937240),(436,12282404908),(437,604184865318429912088492261508),(439,954873082366459969),(441,1135023664531472449),(442,1753241),(443,77380144785897674012991584),(445,12819325087),(447,72846156421981903275991221),(448,140753462083774),(449,140754267521214),(450,140754267390142),(453,140754267521246),(455,121510330736668),(457,106115557138460),(459,139100905971740),(461,139103053717532),(479,14362935495),(513,9445872513900344877244),(628,1715930838636208196),(637,11806353092076256993309),(661,9224471039423366471827),(678,990910679573102740),(687,116558433886297),(760,1098981675453816980),(778,999917878961954963),(787,138550881722492),(822,8412530533263460368412),(859,1711436585059000380),(872,131956697792617),(898,1139531116543770772),(903,9298235503766375211185),(994,3514697),(997,1031430430157873330),(1012,968374536876777616),(1029,73752592523266994701131924),(1037,1098977826827346053),(1038,9002970490153102155909),(1041,1711436585125814331),(1053,3547457),(1061,1026909785281298532),(1076,3514721),(1077,810737003167514676),(1079,3416421),(1080,3449189),(1085,729666712316706840),(1108,229256563884092),(1119,604183655912936430035876872329),(1120,207266331328572),(1246,1053962173263904832),(1263,1022438076189417620),(1273,1130524467246309524),(1290,1135009365041324077),(1330,968375087236694163),(1344,864796144299327633),(1358,3416445),(1397,37782916774043986845630496),(1408,134702322122836),(1426,1031427681110368419),(1431,9297974263098257735804),(1432,9003002018100078518420),(1479,9002857885317668741268),(1486,1139543212245663925),(1499,3449173),(1527,9003096604688644874436),(1539,1044961022799683717),(1543,17249050688),(1557,206715165941785),(1559,206715166138441),(1560,11806208974139200626713),(1563,3837319101692659286036),(1568,104465954168995),(1592,31435650307129169148248093),(1596,10367362937489367212057),(1603,1139514621720789020),(1605,563007134200692796),(1606,7932955736791659724959),(1618,9298212976966775767068),(1635,1139541012483932224),(1643,141302545809504),(1683,1031430430157873300),(1688,1139536612759609522),(1705,9003002017000365129797),(1710,1711436584387829820),(1762,7084364974254185283648),(1779,9003002016999425630355),(1785,309517654397539374763851620377),(1788,604183655912936430039030988932),(1802,828762948696850591),(1811,70125077064031577861980292),(1829,619034704184649047666267979927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2362460 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe2a005c01905f1 0xc345974011817e 0x7e07c8340802b 0x7c201bc061132d) (w 0xf605f820903a6 0xe3201fc2c30705 0xa52025c08902ba 0x6b202ac0f9020e)) (q (w 0xdec02540798522 0x1844c8404b8522 0x28e20c82950133 0x385402b402f805e) (w 0xd8c086801d048a 0x15e0508745060e 0x4d200bce15002d 0x310408983e918f2))) (q (q (w 0x5c134805306b6 0x7448682450392 0xd8c08680d50202 0xbc4d58991060e) (w 0x5e05080a30e8a 0x19b41a480051219 0x28400b808500aa 0x5e20c80a30e8a)) (q (w 0xd04128818d04d5 0xd5a017c3710462 0x88442540538606 0x299451a40a38462) (w 0x374051836302a6 0x26414a80551322 0xa1400840558832 0x28e15c83588023)))) (q (q (q (w 0x742f887730041 0x9b439c86430d52 0x264414385bb0e8a 0x29342ea85e7055e) (w 0x243400280430afe 0x1541d781cd0132 0x7ac1494021802e 0x292c66b816d0716)) (q (w 0xabc07b80170016 0x840f1825f05ba 0x840c28a348043 0x91c059833e8133) (w 0x7424b84990926 0x3ec15e812f00a2 0x1042bf8a3504de 0x243401087450ada))) (q (q (w 0xddc12f40518132 0x2de5258cd7070a 0x293414382850709 0xfa452580b70086) (w 0x4e419c88370842 0x7241d785650226 0xa1c0fb40b78a42 0x2dc16c8043149a)) (q (w 0x1d1400b80d5003a 0x15404c890d000a 0x1b4205bc52100a2 0xc8a008c2870022) (w 0x2244525883b050a 0x293414380110e92 0x2dc598826f0086 0x843a28017075e))))) (q (q (q (q (w 0x15404c890d0392 0xa143ba401180a2 0x29341438a4b05fa 0x4409782eb0086) (w 0x2434010874500aa 0xa1406740118132 0x460088a34802f 0x106400880610529)) (q (w 0xb0c12c40119322 0x4600889c51322 0x1c8411382770079 0xc2403c4021817e) (w 0x44003897280a3 0x15618a81028023 0x4dc010c0c50041 0x48407d40998602))) (q (q (w 0x2e600c8330816f 0x34c09582270079 0xdec04e40c58556 0x272069c2db019f) (w 0x21aa028c0510096 0x156148805502be 0x68a028c08500a1 0x65c00c809502da)) (q (w 0x3c19681eb03d2 0x62a04ac13d04aa 0x1de205bc181016e 0x152074c73f072e) (w 0x244a02ac1a1020a 0x5b41a840d181a2 0xb1c0cc40f7853a 0xa8416e8195067a)))) (q (q (q (w 0xb641bb80f704fe 0x3fe09780fb0a42 0x322a081c2f70139 0x47c0f241118aea) (w 0xa842b282b70252 0xaec09783510e5e 0x78c0da40f781ee 0x61c0f1854c8243)) (q (w 0x4a606181630656 0x4d6150829d0655 0x14209cc1b112fd 0x4e406b40518612) (w 0x2fc13240d79392 0x51e09e80088273 0x14a0aec153049d 0x3644dc40538492))) (q (q (w 0x4f43408683017e 0xd44069838481b3 0x1c62069c12f0522 0x65c00589bd02da) (w 0x762005c0d705ea 0x16ec03d855d0606 0x54c0eb8259017e 0x1a0c003802512c2)) (q (w 0x4bc35f802d0af2 0xad4005833080f7 0x1ec4dc869904aa 0x35c00889c1025e) (w 0x272c4bf816111f6 0xbdc646400b9392 0x56472580a280f7 0xc3c15c829106c6)))))) (q (q (q (q (q (w 0x5dc0a3800a8147 0xc0c0c783808017 0x270409782d903b2 0x51c005816712fe) (w 0xb9430a82fe8017 0x3640e789b9056a 0x2704097807b0566 0x258418383631392)) (q (w 0x4401682030382 0x366005897f01ae 0x5844e080ff0011 0x2e0a380d90016) (w 0x2841b88085003d 0x12c03c809c803f 0xa6404a404b8112 0xdd419040798276))) (q (q (w 0x18403c8984812b 0x2e402f40798012 0x7bc0b7405f84aa 0x1a0c2dd81108173) (w 0xd5409d8079067a 0xaec00480b901a6 0x1ad409c4079825e 0x26143418575004a)) (q (w 0x50c02f80790b9a 0xaec097802d0012 0x9604a814700c2 0x51c00480bf01ed) (w 0x440058095004a 0x11c1b0802c804b 0x2c0168001004a 0x1e605f816a804b)))) (q (q (q (w 0x1a0c22784e90ec5 0x7e204ac3b10d7e 0x4f44c2805f05de 0x2c00880950012) (w 0xdd403082bb025e 0x2e6012802d006e 0x2baa069c00b0642 0xcc416f81c30b76)) (q (w 0x4f412a805f001e 0x3441d886bf0012 0x34c09782b50002 0x2e4068809506de) (w 0xb40008011004a 0x1ba007c1770016 0x963a28085020e 0x6606180190365))) (q (q (w 0x87c14e82250715 0x55409081dd05ce 0x40416788bf0a9e 0x3c087874506e2) (w 0x96202fc00f016e 0x17c065406f840e 0x1d1404d85f080bf 0x1afc454409b86c6)) (q (w 0x47402a40b78762 0x224025838d00ea 0x208c4af82910572 0x25740158889153a) (w 0x4e2025c167025a 0x12c35a8009027a 0x1c099800f004a 0x12e005805f000a))))) (q (q (q (q (w 0x4b401580b71111 0x17c00381330022 0xe0a025c04b0016 0xec0b68019009a) (w 0x4a42a689f313be 0x1d140b380c3033a 0x263200cc13d020e 0x2400c83bf02ba)) (q (w 0x12c3a2810704de 0x4cc007800b02ce 0x3fc4b7401980be 0x1c0998009027a) (w 0x1d14072810c8077 0x4cc050898d0097 0xec004813d01fe 0x2304015403b8266))) (q (q (w 0xecc0038133025a 0x962026c03b0d7e 0x1564c682d107d2 0x134004813d01fe) (w 0xecc0e4803b0d7e 0x4cc008800f0032 0x28ea00cc00b00be 0x1d140b3810704de)) (q (w 0x19c0208c368077 0x35400e81130152 0x3ec16c81270fd2 0x15c025810d0d02) (w 0x9b43a281330142 0x724037800500a6 0x265c313809b0076 0x17c003801912f2)))) (q (q (q (w 0x2e0bb800f0016 0x4bc07d80b30679 0x264004400f85b2 0x354c32a400b8016) (w 0x662978123194a 0xee07981050005 0x303c07481730eed 0x321c39f82871392)) (q (w 0x1360be838a8097 0x17e08c8dc50691 0x170c2b882c90e91 0x2044c2406f805a) (w 0x23da040c06106ea 0x2612044c10701ba 0x26e47b809985e6 0x1a0c1b480ed0012))) (q (q (w 0x2222037c0ed00de 0x15c43a4806580ca 0x90403a80508153 0x2a400f808511f2) (w 0x1d244448a9d0416 0x2842b880090286 0x1a0c1b4809a80a3 0x3b403786b500a2)) (q (w 0x1da2028c009005a 0x30ba037c5c90766 0x7c08d406580ca 0x284044401f80ca) (w 0x19400f800711ea 0x1a6402b88f6803f 0x1c04088f51202 0x23d200fc009003e))))))) (q (q (q (q (q (q (w 0x19600388f700ae 0x26200fc01f00a1 0x24003834d00ae 0x1a0403286830d02) (w 0x2c0088051003e 0xdc489401f81ae 0x5e4195401f803e 0x15840d24051871e)) (q (w 0x2ba022c2b9008a 0x108435b8d5d1862 0xefc02280db12be 0x12043418029062e) (w 0x258c45981d1000a 0x222454e88911076 0xac44788690f8a 0xa623a80070afe))) (q (q (w 0xa44b380511015 0x33439387330076 0x7fc0a980c90512 0x1c0998137017e) (w 0xa60218001005a 0x24021802512ba 0x2c00280070022 0x35c00f8001005a)) (q (w 0x240d88996803f 0x1c00f8979004b 0x7840ea809c803f 0x86c14281388077) (w 0x37e200fc01f0012 0x3e42c38151005e 0x634109402f8e8a 0x164c40e854f05e2)))) (q (q (q (w 0x3c41a040458322 0xae40098c4105fe 0xd44bf83630146 0x1c4b08395074a) (w 0x1ec0ad40139396 0x1ac4e082111372 0xd8c18385c30ca6 0x27201ac02d12fe)) (q (w 0x54c4dc80671c2a 0x14c01a8683042e 0x21c44bf830706c6 0x4c3b4889d176e) (w 0x258435f802d0b86 0xefa009c9cb000e 0x93c70a8a650292 0x37402982ff02a6))) (q (q (w 0x41c4bf830706c6 0x58400389610026 0x2400f800b0022 0xd604783748027) (w 0xd2028c0611309 0xd604a8051017e 0xb4167802f06e9 0x46c07c8371006a)) (q (w 0x4400f80090026 0xb43a282cf008a 0x46c1b880f9006a 0x4400f80090026) (w 0xa4023402f806e 0xdfc2a840298316 0x1d1429085850446 0xb404a836e806b))))) (q (q (q (q (w 0x2dc4448c2e808b 0x4940eb40478d06 0x2ec110834f0006 0x141b1810901ba) (w 0x41c0238901130a 0x19c0814003808a 0xd92022c21704b2 0x15e01680478636)) (q (w 0xec406581d100a9 0x41c05f803500ab 0x1afc014800300ae 0x8c40fd80188007) (w 0xe5450a83490422 0x69c2104019820e 0xa2441d886f0032 0x4dc05f88911112))) (q (q (w 0x74400286831856 0x1c4bc80011602 0x189c02980448003 0x25e40008a03132e) (w 0x244c1b98007000a 0x24009802f0006 0x600f800b0022 0x1cf41cd80590301)) (q (w 0x292001c00101da 0xe5c07c8371171e 0xe00080030e7e 0x4e0ab82f7047d) (w 0x55a001c00302c1 0x20ec210801987d2 0x4b40e8802b1122 0x6ec073800711ea)))) (q (q (q (w 0x240768287050a 0x2c0018001003e 0x5fc364827e805f 0xa1407484030eee) (w 0x241cb873f050e 0xe0018001005e 0xc003804b12c1 0x640b240018002)) (q (w 0x4b401588911076 0x24142811b000e 0xe1438001003e 0xc08d80290589) (w 0xe00580110012 0x55c11b825b019d 0x13200cc291017e 0x54c00c8157046e))) (q (q (w 0xa1c34c8271017e 0xe2a00cc069050a 0xacc05f8157037e 0xdc414282870032) (w 0xa629780468033 0x8b40c981150689 0x740df809d006a 0x55c144838b04b6)) (q (w 0xa141438699017e 0x2400c8029005a 0x23c10b898c8033 0xae0348009017e) (w 0xa017c6bf006d 0x10c484402b8056 0xa2400e80351476 0x1a64014802d017e)))))) (q (q (q (q (q (w 0x400480190056 0x2a0200cc00b0006 0x89c1a580630026 0x2f40df82b300f2) (w 0x2fc0ab82890716 0xdc41438285026e 0x2a7403789968027 0x1a0c2bd87491112)) (q (w 0xc00c801300a2 0x76008800b0002 0xc7402982f704ad 0xae1b88307042e) (w 0x4c015802f0039 0x2c0088003003e 0x15b410040138032 0x1b2427e827f0c32))) (q (q (w 0x1c6c03c822710d2 0xb40b282b31072 0xa41f485f9037e 0x4dc05f81570716) (w 0x2c00081cd003e 0x4c14282870032 0x10c480401d8012 0x1bc0d340299406)) (q (w 0x222441d8a9d09f6 0x15ec34187491122 0xa5c0d5800c8057 0x1c7427d84fd0c32) (w 0xb84171883b10d2 0x31c4448888f05be 0x23a44f689131856 0x1ad436086bf0d72)))) (q (q (q (w 0x15ec09b80bf0056 0x4c00e80290d06 0xebc0e680110012 0x2c0018001003e) (w 0x360b080038032 0x6fc04e830312fd 0xa140ab825b0716 0x4e00480bf050e)) (q (w 0x90c43480871381 0x53445188a1005a 0x1afc1dd85c90ed2 0x15fc0e580131396) (w 0x2c004800d11f6 0x440018001003e 0x4e18582ac801b 0x85c2d380170821))) (q (q (w 0xd2c0588cc7012e 0xacc03c871b044e 0xa140ab838b037e 0x2405f8137050e) (w 0x272c1dd8332802f 0x7c0038961002e 0x15ec00886830002 0x2c001800d1372)) (q (w 0x409f80088003 0x74c01f818a8007 0x2fc09b8301044e 0x1c4bb80010556) (w 0xcec04882a48017 0x10f413983bf0462 0x2d4058828b013e 0x1c84141803d03a6))))) (q (q (q (q (w 0xc04062871b044e 0xaac19b80bf026e 0x24005800106da 0x1a9c0a040038006) (w 0x53c05380ad0452 0x3ac21e82d50412 0x28413a836d00da 0x2c00080090556)) (q (w 0xe13180018006 0x1ad402084fd1be5 0x71c09580210e42 0x2fc155803d060a) (w 0x4c402481450776 0x400480030126 0xc2414882ec8007 0x2e00080930e82))) (q (q (w 0x8cc02f80050691 0x24c3a08131180e 0x41c042800d8002 0x15409a82ec8023) (w 0x1ad4232897f05e2 0x301c119819b0cc6 0x4cc04987410262 0x62414f40178002)) (q (w 0x198c0608465017e 0x1d0409882330336 0xefc00cc0010126 0x5c0b3835f04de) (w 0x400881070e82 0x14ac08b82ac8023 0x2ac13f82a10a46 0x4c4603822f0582)))) (q (q (q (w 0x411c80930e82 0x25fa00ec133002f 0xa9c144401f8086 0x6c1568073001e) (w 0x2c0b8800d01ea 0x6433183bf08ca 0x1d040988c070466 0x41af81330126)) (q (w 0x2574008801d003e 0x6c11d40038006 0xd1c0bd81b70a82 0x540f98e2708ca) (w 0x301c119836d0cc6 0x404987410262 0xc7a005c9790266 0x7cc1df8465026a))) (q (q (w 0x4c411980190cc6 0x3600080930e82 0x2c4e58005004a 0xe099800312f2) (w 0xc4c43d830d068d 0x8cc1b68e27036e 0x24c3a08131180e 0x16000835f0002)) (q (w 0x8cc041833506d5 0x24c3a08131180e 0xc00280010202 0xc34009400592ba) (w 0x301c119800d0cc6 0x404987410262 0xd1a005c8fb002e 0x8cc04186630026)))))))) (q (q (q (q (q (w 0x1d040988c0706e2 0x3600081010126 0xc4ae80050016 0x8c1b3807c8007) (w 0x400187410002 0x405f805a800b 0x2005c003041a 0x117c000400f8e82)) (q (w 0x4e39d80008023 0x200ac7430001 0x11a400040178466 0x6e11e80008033) (w 0x200ec6630001 0x34c4000401f8f96 0x8e69380008043 0x2012cb9d0001))) (q (q (w 0x2c940004029846a 0xb61ae80008057 0x2017c2150001 0x7cc000403584f2) (w 0x9e0138000806f 0x201ec0930001 0x2fbc000403f84ce 0x10e03880008083)) (q (w 0x2022c21d0001 0x1dc00040478106 0x13602d80008097 0x2028c07f0001) (w 0x38400040318062 0x15612e800080a7 0x202bc24b0001 0x79c000405980fa)))) (q (q (q (w 0x17e192800080b7 0x2030c1af0001 0x23400040498092 0x6045800080c7) (w 0x3c00c801b0039 0x16ac6f380328033 0x9fc031804f0552 0x4402d804103f6)) (q (w 0x640248307001e 0x16200cc03d026e 0x6400dc00f06c6 0x1a9414f400d801a) (w 0x2840fd80630306 0xdc077805b00ae 0x3400d800f00a6 0x1c001800b000a))) (q (q (w 0x31a002c75f0007 0xe4102832f01c6 0x184291870500aa 0x44029805f006e) (w 0x241428000800f 0x60018005000e 0x22001c017005d 0x4002c04d017e)) (q (w 0x1e0dc803e8003 0xe00a80030011 0xd4c085811f0295 0x15c07e804300ba) (w 0x740ed82ad04a2 0x11c00b81b9036e 0x54000803d008a 0xa415680348017))))) (q (q (q (q (w 0xafc0118017061a 0x4c0e2836d0042 0x94004400d87a6 0x63c003400f807a) (w 0xc3401482ac800f 0x5400f80230056 0x37c47b401186da 0x441c9898b132e)) (q (w 0x7435a855f089a 0xdb400b80030016 0x54000803d038a 0x2e0c5800d0316) (w 0x2c00080ed12fd 0x460008364801b 0x52c387855d0181 0x138407c803b0682))) (q (q (w 0x4e00a803d003a 0x9c18481710519 0x10c1a980131036 0xab402b803100ba) (w 0xdc40228047036e 0x5c00e80030002 0x4400a81c5007a 0x6006800b000e)) (q (w 0x6000800f0019 0xf405f813d0431 0x4f402881d28007 0xc392803d017e) (w 0xb402581bc8007 0x4dc09e800304aa 0x4004803d017e 0xa)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h28 h56 h58 h59 h60 h64 h84
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2362460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3477,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z4110 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1589,Z2414⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,Z1818,Z2647⟩,⟨⟨Z482,Z3948,Z482,Z482⟩,(R u84 Z1226 84),Z2029,Z2843⟩,⟨⟨Z686,(R Z4036 u27 27),Z686,Z686⟩,Z1475,(R u60 Z2243 60),Z3239⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R Z4130 u63 63),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1629 u28 28) u64 64),Z2464⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1101,Z1858,(R u101 Z2729 101)⟩,⟨⟨Z529,Z3966,Z529,Z529⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2093 121),Z2910⟩,⟨⟨Z704,Z4054,Z704,Z704⟩,Z1506,(R u37 Z2285 37),Z3294⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),(R Z4148 u51 51),(R (R (R Z942 u20 20) u27 27) u51 51),(R (R (R Z942 u20 20) u27 27) u51 51)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3910,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1128,(R u101 Z1896 101),Z2772⟩,⟨⟨Z573,Z4002,Z573,Z573⟩,Z1335,Z2152,(R u121 Z2980 121)⟩,⟨⟨Z754,(R Z4071 u43 43),Z754,Z754⟩,Z1529,Z2339,Z3323⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3754,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1004 84),Z1753,Z2590⟩,⟨⟨Z454,(R Z3929 u51 51),Z454,Z454⟩,Z1184,(R u101 Z1937 101),Z2797⟩,⟨⟨Z632,Z4019,Z632,Z632⟩,Z1421,Z2214,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z795,Z4091,Z795,Z795⟩,Z1546,Z2369,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3506,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z849 65),Z4115,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1594,Z2427⟩,⟨⟨(R u7 Z311 7),Z3859,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1064,Z1837,Z2676⟩,⟨⟨Z486,(R Z3952 u43 43),Z486,Z486⟩,(R u121 Z1268 121),Z2049,Z2858⟩,⟨⟨Z691,(R Z4040 u27 27),Z691,Z691⟩,Z1494,Z2254,Z3251⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3608,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,Z4134,Z899,Z899⟩,Z1634,Z2476⟩,⟨⟨(R u71 Z363 71),Z3896,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1107,Z1868,(R u101 Z2738 101)⟩,⟨⟨Z540,Z3970,Z540,Z540⟩,Z1317,(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨(R u7 Z722 7),Z4058,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1511,(R u101 Z2307 101),Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z4153 u51 51),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 (R u65 Z1703 65) 101),Z2553⟩,⟨⟨(R u65 Z424 65),Z3914,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 (R Z1904 u69 69) 101),Z2781⟩,⟨⟨Z588,Z4006,Z588,Z588⟩,Z1339,Z2162,(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z770,(R Z4075 u56 56),Z770,Z770⟩,Z1534,Z2345,Z3328⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3762,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1017 84),Z1758,Z2626⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,Z1210,(R u101 Z1941 101),Z2801⟩,⟨⟨(R Z646 u69 69),Z4023,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1426,(R Z2221 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z799,(R Z4095 u56 56),Z799,Z799⟩,Z1553,Z2373,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4120,Z864,Z864⟩,Z1600,Z2435⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3864,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1073 u69 69),Z1844,(R u84 Z2683 84)⟩,⟨⟨Z491,(R Z3956 u56 56),Z491,Z491⟩,(R u121 Z1276 121),Z2053,Z2894⟩,⟨⟨Z696,(R Z4044 u27 27),Z696,Z696⟩,Z1498,Z2262,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z4139 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1651,Z2484⟩,⟨⟨(R u71 Z367 71),Z3902,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1117,(R u37 Z1879 37),(R u101 Z2746 101)⟩,⟨⟨Z545,Z3974,Z545,Z545⟩,Z1325,(R (R Z2138 u41 41) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z739 71),Z4063,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1515,(R u101 Z2316 101),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3668,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R (R Z4158 u51 51) u56 56),Z961,Z961⟩,Z1727,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R u37 Z1911 37),Z2788⟩,⟨⟨Z596,Z4010,Z596,Z596⟩,Z1379,Z2167,(R u121 Z3138 121)⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,Z1538,Z2358,Z3337⟩⟩,⟨⟨⟨Z285,Z3778,Z285,Z285⟩,(R u84 Z1021 84),Z1762,Z2633⟩,⟨⟨Z472,Z3939,Z472,Z472⟩,Z1217,(R u37 (R u7 Z1973 7) 37),Z2805⟩,⟨⟨Z652,Z4027,Z652,Z652⟩,(R u84 Z1434 84),(R u60 Z2235 60),Z3198⟩,⟨⟨Z803,(R Z4101 u63 63),Z803,Z803⟩,Z1580,Z2378,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z4124 u56 56),Z882,Z882⟩,Z1606,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z327 71),Z3874,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1083,Z1848,(R u84 Z2692 84)⟩,⟨⟨Z522,Z3962,Z522,Z522⟩,Z1282,Z2057,Z2906⟩,⟨⟨Z700,(R (R Z4049 u27 27) u63 63),Z700,Z700⟩,Z1502,(R Z2273 u124 124),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,(R (R Z4143 u43 43) u56 56),Z908,Z908⟩,Z1656,(R u121 Z2516 121)⟩,⟨⟨Z386,(R Z3906 u27 27),Z386,Z386⟩,Z1124,(R u101 Z1890 101),Z2760⟩,⟨⟨(R Z569 u28 28),(R Z3979 u63 63),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1331,(R Z2143 u58 58),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u71 Z746 71),Z4067,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1519,Z2325,Z3318⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3710,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1000 84),(R (R Z4164 u56 56) u63 63),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1749,Z2577⟩,⟨⟨Z444,Z3925,Z444,Z444⟩,(R u71 Z1174 71),(R u101 Z1933 101),Z2793⟩,⟨⟨(R Z621 u5 5),Z4015,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1390 u123 123),Z2201,(R u121 Z3149 121)⟩,⟨⟨Z788,(R Z4087 u43 43),Z788,Z788⟩,Z1542,Z2365,Z3372⟩⟩,⟨⟨⟨Z290,Z3801,Z290,Z290⟩,Z1028,Z1799,(R Z2642 u123 123)⟩,⟨⟨Z478,Z3944,Z478,Z478⟩,Z1222,(R u101 (R u71 Z1999 71) 101),Z2836⟩,⟨⟨Z681,Z4032,Z681,Z681⟩,(R Z1468 u25 25),(R u60 Z2239 60),Z3207⟩,⟨⟨Z809,(R Z4106 u43 43),Z809,Z809⟩,Z1584,Z2382,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3481,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4112,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1590,Z2415⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1054,Z1830,(R u60 Z2661 60)⟩,⟨⟨Z483,Z3949,Z483,Z483⟩,(R u84 Z1227 84),(R Z2034 u56 56),Z2850⟩,⟨⟨Z687,(R Z4037 u27 27),Z687,Z687⟩,Z1476,Z2250,Z3245⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4131 u63 63),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1630 u64 64),Z2465⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1103,Z1859,(R u101 Z2732 101)⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2096 121),Z2911⟩,⟨⟨(R u7 Z713 7),Z4055,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1507,(R u37 Z2291 37),Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z4149 u56 56),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z415 65),Z3911,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R u101 Z1898 101),Z2773⟩,⟨⟨Z576,Z4003,Z576,Z576⟩,Z1336,Z2154,(R u121 Z2981 121)⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,Z1531,Z2341,Z3324⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3756,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1005 84),Z1754,Z2591⟩,⟨⟨Z455,(R Z3930 u51 51),Z455,Z455⟩,Z1196,(R u101 Z1938 101),Z2798⟩,⟨⟨Z635,Z4020,Z635,Z635⟩,(R u84 Z1422 84),(R Z2217 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z796,Z4092,Z796,Z796⟩,Z1547,Z2370,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4116 u43 43),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1595,Z2430⟩,⟨⟨(R u7 Z312 7),Z3860,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1067,Z1839,(R u84 Z2677 84)⟩,⟨⟨Z487,Z3953,Z487,Z487⟩,(R u121 Z1270 121),Z2050,Z2887⟩,⟨⟨Z693,(R Z4041 u27 27),Z693,Z693⟩,Z1495,Z2256,Z3252⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z4135 u51 51),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1635,Z2477⟩,⟨⟨(R u71 Z364 71),Z3897,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,Z1869,(R u101 Z2740 101)⟩,⟨⟨Z541,Z3971,Z541,Z541⟩,Z1319,(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨⟨(R u7 Z725 7),Z4059,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1512,(R u101 Z2310 101),Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z4154 u56 56),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 (R u65 Z1704 65) 101),Z2554⟩,⟨⟨(R u65 Z427 65),Z3916,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),Z1905,Z2783⟩,⟨⟨Z593,Z4007,Z593,Z593⟩,Z1340,Z2164,(R u121 Z3132 121)⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,Z1535,Z2346,Z3331⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,(R u84 Z1018 84),Z1759,Z2627⟩,⟨⟨Z467,Z3936,Z467,Z467⟩,Z1212,Z1957,Z2802⟩,⟨⟨(R Z647 u69 69),Z4024,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u84 Z1428 84),(R Z2222 u123 123),Z3186⟩,⟨⟨Z800,(R Z4096 u56 56),Z800,Z800⟩,Z1555,Z2374,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4121,Z869,Z869⟩,Z1603,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),Z1845,Z2685⟩,⟨⟨Z493,Z3958,Z493,Z493⟩,(R u121 Z1277 121),Z2054,Z2897⟩,⟨⟨Z697,(R (R Z4045 u27 27) u51 51),Z697,Z697⟩,Z1499,Z2264,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z4140 u43 43),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1653,Z2485⟩,⟨⟨(R u71 Z368 71),Z3903,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u37 Z1880 37),Z2748⟩,⟨⟨Z546,(R Z3975 u51 51),Z546,Z546⟩,Z1326,(R (R Z2140 u41 41) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z740 71),(R Z4064 u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1516,(R u101 Z2317 101),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨Z969,(R Z4160 u51 51),Z969,Z969⟩,Z1728,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z436,Z3922,Z436,Z436⟩,(R u71 Z1169 71),(R u37 Z1912 37),Z2790⟩,⟨⟨Z597,Z4011,Z597,Z597⟩,Z1384,Z2168,(R u121 Z3142 121)⟩,⟨⟨Z778,Z4084,Z778,Z778⟩,Z1539,Z2359,Z3339⟩⟩,⟨⟨⟨Z286,Z3780,Z286,Z286⟩,(R u84 Z1022 84),Z1763,Z2636⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,(R u84 Z1219 84),(R u37 (R u7 Z1974 7) 37),(R (R (R Z2831 u51 51) u56 56) u63 63)⟩,⟨⟨Z676,Z4028,Z676,Z676⟩,(R u84 Z1437 84),Z2236,Z3200⟩,⟨⟨Z804,(R Z4102 u63 63),Z804,Z804⟩,Z1581,Z2379,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z4125 u56 56),Z884,Z884⟩,Z1609,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,Z1849,Z2700⟩,⟨⟨Z523,(R Z3963 u27 27),Z523,Z523⟩,Z1288,Z2058,Z2907⟩,⟨⟨Z701,Z4050,Z701,Z701⟩,Z1503,(R Z2274 u124 124),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R Z4145 u43 43),Z909,Z909⟩,Z1657,(R u121 Z2519 121)⟩,⟨⟨Z387,Z3907,Z387,Z387⟩,Z1125,(R u101 Z1891 101),Z2762⟩,⟨⟨(R Z570 u28 28),Z3999,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1332,Z2144,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z748 71),Z4068,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1520,Z2329,Z3319⟩⟩,⟨⟨⟨Z180,Z3712,Z180,Z180⟩,⟨(R u84 Z1001 84),(R Z4167 u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1750,Z2583⟩,⟨⟨Z450,Z3926,Z450,Z450⟩,(R u71 Z1175 71),(R u101 Z1934 101),Z2794⟩,⟨⟨Z626,(R Z4016 u63 63),Z626,Z626⟩,(R Z1391 u123 123),Z2203,(R u121 Z3150 121)⟩,⟨⟨Z790,(R Z4088 u43 43),Z790,Z790⟩,Z1543,Z2366,Z3373⟩⟩,⟨⟨⟨Z292,Z3810,Z292,Z292⟩,Z1032,Z1813,(R Z2644 u123 123)⟩,⟨⟨Z479,Z3945,Z479,Z479⟩,Z1223,(R u101 (R u71 Z2000 71) 101),Z2837⟩,⟨⟨Z682,(R Z4033 u63 63),Z682,Z682⟩,(R (R Z1469 u25 25) u61 61),(R u60 Z2240 60),Z3208⟩,⟨⟨Z811,Z4107,Z811,Z811⟩,Z1585,(R (R Z2408 u43 43) u63 63),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z4113 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1591,Z2418⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,Z1831,(R (R (R Z2670 u20 20) u51 51) u56 56)⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,Z1228,(R Z2035 u56 56),Z2855⟩,⟨⟨Z688,(R Z4038 u27 27),Z688,Z688⟩,Z1487,Z2251,Z3246⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,(R Z4132 u43 43),Z895,Z895⟩,(R (R Z1631 u28 28) u64 64),Z2472⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1104,Z1865,(R u101 Z2734 101)⟩,⟨⟨Z535,Z3968,Z535,Z535⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨(R u7 Z716 7),Z4056,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1509,(R (R Z2299 u41 41) u61 61),Z3299⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3653,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),Z4151,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨(R u65 Z418 65),Z3912,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),(R u101 Z1899 101),(R Z2776 u56 56)⟩,⟨⟨Z583,Z4004,Z583,Z583⟩,Z1337,Z2158,(R u121 Z2982 121)⟩,⟨⟨Z764,Z4073,Z764,Z764⟩,Z1532,Z2342,Z3325⟩⟩,⟨⟨⟨Z185,Z3759,Z185,Z185⟩,(R u84 Z1008 84),Z1755,Z2592⟩,⟨⟨Z456,(R Z3931 u56 56),Z456,Z456⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z1939 101),Z2799⟩,⟨⟨Z641,Z4021,Z641,Z641⟩,Z1423,(R Z2219 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z797,(R Z4093 u51 51),Z797,Z797⟩,Z1550,Z2371,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4118,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1597,Z2432⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1070 u69 69),Z1842,Z2679⟩,⟨⟨Z488,Z3954,Z488,Z488⟩,(R u121 Z1271 121),Z2051,Z2888⟩,⟨⟨Z694,(R (R Z4042 u27 27) u43 43),Z694,Z694⟩,Z1496,Z2258,Z3253⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4136 u56 56),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1637,Z2482⟩,⟨⟨(R u71 Z365 71),Z3898,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,Z1870,(R u101 Z2742 101)⟩,⟨⟨Z543,(R Z3972 u43 43),Z543,Z543⟩,Z1320,Z2112,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z733 71),(R Z4060 u51 51),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1513,(R u101 Z2311 101),Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z4156,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1712,Z2557⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),(R u37 Z1906 37),Z2784⟩,⟨⟨Z594,Z4008,Z594,Z594⟩,Z1373,Z2165,(R u121 Z3136 121)⟩,⟨⟨Z774,(R Z4078 u63 63),Z774,Z774⟩,Z1536,Z2348,Z3333⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3764,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1019 84),Z1760,Z2630⟩,⟨⟨Z469,(R Z3937 u63 63),Z469,Z469⟩,(R u84 Z1213 84),(R u37 (R u7 Z1962 7) 37),Z2803⟩,⟨⟨(R Z649 u69 69),Z4025,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u84 Z1431 84),Z2223,Z3187⟩,⟨⟨Z801,Z4099,Z801,Z801⟩,Z1556,Z2375,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,(R Z4122 u51 51),Z871,Z871⟩,Z1604,Z2457⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z1846,(R u84 Z2686 84)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z3959 u63 63),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u121 Z1279 121),Z2055,Z2899⟩,⟨⟨Z698,(R (R Z4046 u27 27) u56 56),Z698,Z698⟩,Z1500,Z2267,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z4141 u43 43),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1654,Z2486⟩,⟨⟨(R u71 Z369 71),Z3904,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1122,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R Z567 u28 28),(R Z3976 u56 56),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1328,(R (R Z2141 u41 41) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z742 71),Z4065,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1517,(R u101 Z2320 101),(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z159,Z3689,Z159,Z159⟩,⟨(R u84 Z997 84),(R (R Z4161 u51 51) u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1734,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z440,(R Z3923 u43 43),Z440,Z440⟩,(R u71 Z1171 71),(R u37 Z1913 37),Z2791⟩,⟨⟨Z598,(R Z4012 u51 51),Z598,Z598⟩,Z1388,Z2169,(R u121 Z3143 121)⟩,⟨⟨Z785,Z4085,Z785,Z785⟩,Z1540,Z2361,Z3351⟩⟩,⟨⟨⟨Z287,Z3795,Z287,Z287⟩,Z1023,Z1765,Z2639⟩,⟨⟨Z476,Z3942,Z476,Z476⟩,(R u84 Z1220 84),(R u101 (R u71 Z1988 71) 101),Z2833⟩,⟨⟨Z679,(R Z4029 u51 51),Z679,Z679⟩,(R Z1443 u124 124),(R u60 Z2237 60),Z3205⟩,⟨⟨Z805,Z4103,Z805,Z805⟩,Z1582,Z2380,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z887 u20 20),Z4128,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1614,Z2462⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1098,Z1853,(R u37 Z2710 37)⟩,⟨⟨Z525,Z3964,Z525,Z525⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2059,Z2908⟩,⟨⟨Z702,Z4052,Z702,Z702⟩,Z1504,(R Z2275 u124 124),Z3292⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R (R Z4146 u43 43) u63 63),Z910,Z910⟩,Z1658,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z392 1),Z3908,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1126,(R u101 Z1892 101),Z2770⟩,⟨⟨(R Z571 u28 28),(R Z4000 u27 27),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1333,Z2145,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z749 71),Z4069,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1527,Z2332,Z3321⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3713,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1002 84),Z1751,Z2588⟩,⟨⟨Z452,Z3927,Z452,Z452⟩,Z1177,(R u101 Z1935 101),Z2795⟩,⟨⟨Z628,(R Z4017 u27 27),Z628,Z628⟩,(R Z1392 u123 123),Z2205,Z3155⟩,⟨⟨Z791,Z4089,Z791,Z791⟩,Z1544,Z2367,Z3380⟩⟩,⟨⟨⟨Z293,Z3820,Z293,Z293⟩,(R Z1046 u5 5),Z1814,(R Z2645 u123 123)⟩,⟨⟨Z480,Z3946,Z480,Z480⟩,Z1224,Z2011,Z2839⟩,⟨⟨Z683,(R Z4034 u27 27),Z683,Z683⟩,(R (R Z1470 u25 25) u61 61),Z2241,Z3209⟩,⟨⟨(R u1 Z817 1),Z4108,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1586,Z2409,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4114,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1592,Z2420⟩,⟨⟨(R u7 Z306 7),Z3858,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1058,Z1834,Z2674⟩,⟨⟨Z485,Z3951,Z485,Z485⟩,(R u121 Z1265 121),Z2048,Z2856⟩,⟨⟨Z690,(R Z4039 u27 27),Z690,Z690⟩,Z1490,Z2253,Z3247⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z4133,Z897,Z897⟩,(R (R Z1632 u28 28) u64 64),Z2474⟩,⟨⟨(R u71 Z362 71),Z3895,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,Z1867,(R u101 Z2736 101)⟩,⟨⟨Z538,Z3969,Z538,Z538⟩,Z1315,(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z719 7),(R Z4057 u43 43),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1510,(R u101 Z2304 101),Z3300⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z4152 u63 63),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R u65 Z421 65),Z3913,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),(R u101 Z1901 101),Z2780⟩,⟨⟨Z584,Z4005,Z584,Z584⟩,Z1338,Z2161,(R Z2998 u124 124)⟩,⟨⟨Z768,(R Z4074 u51 51),Z768,Z768⟩,Z1533,Z2343,Z3327⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3760,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1011 84),Z1756,Z2593⟩,⟨⟨Z459,(R Z3932 u56 56),Z459,Z459⟩,(R u84 Z1209 84),(R u101 Z1940 101),Z2800⟩,⟨⟨Z644,Z4022,Z644,Z644⟩,(R u84 Z1425 84),(R Z2220 u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z798,(R Z4094 u51 51),Z798,Z798⟩,Z1551,Z2372,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4119,Z859,Z859⟩,Z1598,Z2434⟩,⟨⟨(R u7 Z316 7),Z3863,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),Z1843,(R u84 Z2680 84)⟩,⟨⟨Z490,(R Z3955 u51 51),Z490,Z490⟩,(R u121 Z1274 121),Z2052,Z2889⟩,⟨⟨Z695,(R Z4043 u27 27),Z695,Z695⟩,Z1497,Z2260,Z3257⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3612,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z4138,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1641,Z2483⟩,⟨⟨(R u71 Z366 71),Z3901,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u37 Z1873 37),(R u101 Z2745 101)⟩,⟨⟨Z544,Z3973,Z544,Z544⟩,Z1322,Z2117,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z736 71),(R Z4061 u56 56),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1514,(R u101 Z2313 101),Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4157 u63 63),Z958,Z958⟩,Z1726,Z2560⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1165 71),(R u37 Z1910 37),Z2786⟩,⟨⟨Z595,(R Z4009 u43 43),Z595,Z595⟩,Z1378,Z2166,(R u121 Z3137 121)⟩,⟨⟨Z775,Z4080,Z775,Z775⟩,Z1537,Z2356,Z3335⟩⟩,⟨⟨⟨Z284,Z3776,Z284,Z284⟩,(R u84 Z1020 84),Z1761,Z2632⟩,⟨⟨Z470,(R Z3938 u63 63),Z470,Z470⟩,(R u84 Z1215 84),(R u37 (R u7 Z1971 7) 37),Z2804⟩,⟨⟨(R Z651 u69 69),(R Z4026 u43 43),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1432,Z2234,Z3188⟩,⟨⟨Z802,Z4100,Z802,Z802⟩,(R (R Z1579 u27 27) u63 63),Z2376,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z4123 u51 51),Z873,Z873⟩,Z1605,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1079,Z1847,(R u84 Z2689 84)⟩,⟨⟨Z520,Z3961,Z520,Z520⟩,(R u121 Z1280 121),Z2056,Z2902⟩,⟨⟨Z699,(R Z4048 u27 27),Z699,Z699⟩,Z1501,(R Z2270 u124 124),Z3261⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R (R Z4142 u43 43) u51 51),Z907,Z907⟩,Z1655,Z2487⟩,⟨⟨(R u71 Z370 71),(R Z3905 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u101 Z1889 101),Z2758⟩,⟨⟨Z568,Z3978,Z568,Z568⟩,Z1330,(R (R Z2142 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z745 71),Z4066,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1518,(R u101 Z2322 101),Z3317⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3708,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R Z4163 u56 56),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1735,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z443,(R Z3924 u43 43),Z443,Z443⟩,(R u71 Z1172 71),(R u101 Z1932 101),Z2792⟩,⟨⟨Z599,(R Z4013 u56 56),Z599,Z599⟩,(R Z1389 u123 123),Z2198,(R u121 Z3144 121)⟩,⟨⟨Z787,Z4086,Z787,Z787⟩,Z1541,Z2362,Z3352⟩⟩,⟨⟨⟨Z288,Z3799,Z288,Z288⟩,Z1025,(R (R Z1791 u43 43) u51 51),(R Z2641 u123 123)⟩,⟨⟨Z477,(R Z3943 u27 27),Z477,Z477⟩,(R u84 Z1221 84),(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨Z680,(R Z4030 u56 56),Z680,Z680⟩,Z1447,Z2238,Z3206⟩,⟨⟨Z806,Z4105,Z806,Z806⟩,Z1583,Z2381,Z3437⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨(R u84 Z891 84),Z4129,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1628 u28 28) u64 64),Z2463⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,Z1100,Z1855,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z526,Z3965,Z526,Z526⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2060,Z2909⟩,⟨⟨Z703,Z4053,Z703,Z703⟩,Z1505,(R u37 Z2278 37),Z3293⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨Z915,Z4147,Z915,Z915⟩,Z1659,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z398 1),Z3909,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R u101 Z1895 101),Z2771⟩,⟨⟨(R Z572 u28 28),Z4001,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1334,Z2150,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z751 71),Z4070,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1528,Z2335,Z3322⟩⟩,⟨⟨⟨Z182,Z3739,Z182,Z182⟩,(R u84 Z1003 84),Z1752,Z2589⟩,⟨⟨Z453,Z3928,Z453,Z453⟩,Z1182,(R u101 Z1936 101),Z2796⟩,⟨⟨Z631,Z4018,Z631,Z631⟩,(R Z1393 u123 123),Z2211,Z3158⟩,⟨⟨Z794,Z4090,Z794,Z794⟩,Z1545,Z2368,Z3382⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3821,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1051,Z1817,(R Z2646 u123 123)⟩,⟨⟨Z481,Z3947,Z481,Z481⟩,(R u84 Z1225 84),Z2022,Z2841⟩,⟨⟨Z685,(R Z4035 u27 27),Z685,Z685⟩,(R (R Z1472 u25 25) u61 61),(R u60 Z2242 60),Z3210⟩,⟨⟨(R (R Z833 u25 25) u49 49),(R Z4109 u51 51),(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1588,Z2411,Z3458⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
