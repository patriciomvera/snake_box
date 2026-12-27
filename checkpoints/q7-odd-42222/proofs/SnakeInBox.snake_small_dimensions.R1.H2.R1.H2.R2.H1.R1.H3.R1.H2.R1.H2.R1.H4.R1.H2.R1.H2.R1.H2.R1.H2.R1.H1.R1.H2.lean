import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2487347 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11879702695) (lf 119311374549144) (lf 141304224653501)) (node (lf 7674638256168252833928) (lf 7010591510958326464662) (lf 1053968771944571042) (lf 3457315)) (node (lf 10404369013426501148690) (lf 125908377215173) (lf 16846266603) (lf 3375461)) (node (lf 56628540153895) (lf 132505178579145) (lf 9445818464107210014896) (lf 56628540153895))) (node (node (lf 10000375941) (lf 401425) (lf 9224371956933029675162) (lf 1153058960070918334)) (node (lf 5704425477) (lf 1531963) (lf 61029808136231) (lf 3375425)) (node (lf 10551960982613777399830) (lf 44535120453641) (lf 8389533805) (lf 3285391)) (node (lf 57727112241189) (lf 981902380739747986) (lf 811091) (lf 57727112241189))) (node (node (lf 92919001325701) (lf 1499315) (lf 139103053766869) (lf 3285391)) (node (lf 10256777044239291965458) (lf 4228341807) (lf 9076870068535266164902) (lf 3162443)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 62129856929895) (lf 3441021)) (node (lf 128104447385737) (lf 1761367) (lf 8389566549) (lf 128104447385737))) (node (node (lf 1433745) (lf 103366039732372) (lf 1585337443887579224) (lf 3211543)) (node (lf 10330573011789929414664) (lf 1441222253663944752) (lf 132506789404873) (lf 3359063)) (node (lf 6778331173) (lf 100344827939109294114897932) (lf 111225898279995991998988336) (lf 131955757547606)) (node (lf 128654538793122) (lf 5973401685) (lf 8255135803) (lf 128654538793122)))) (node (node (node (lf 10872832132) (lf 12819226795) (lf 6376087579) (lf 1153060609606910140)) (node (lf 1812127763) (lf 9076653869361651826838) (lf 107598382910851810972958756) (lf 3195179)) (node (lf 102265185853586) (lf 125908377182341) (lf 16040943787) (lf 3506533)) (node (lf 100616656707747) (lf 1728595) (lf 9445818463007429755056) (lf 100616656707747))) (node (node (lf 13221798021) (lf 7583703057) (lf 761947) (lf 2105473)) (node (lf 10268876933) (lf 11585104751532957909018) (lf 108203214755541699262988326) (lf 3506497)) (node (lf 14966595743) (lf 57729796874249) (lf 8389501005) (lf 3482023)) (node (lf 57727649128485) (lf 102762089264516544363790356) (lf 2056439) (lf 57727649128485))) (node (node (lf 110511187435657) (lf 12550856883) (lf 1826911) (lf 3522821)) (node (lf 100615985504407) (lf 11732412989545260630046) (lf 57731273498697) (lf 3342667)) (node (lf 12013838499) (lf 8560262142083443769480) (lf 132507192090855) (lf 3383707)) (node (lf 8560118005452542083208) (lf 103367511405016791359471638) (lf 7986667575) (lf 8560118005452542083208))) (node (node (lf 1140957193) (lf 65425170178103) (lf 1859683) (lf 3424537)) (node (lf 119307280507029) (lf 175930450837552) (lf 132506789388457) (lf 3539287)) (node (lf 125905424130211) (lf 14832738501) (lf 141303419363565) (lf 1966192)) (node (lf 7315267597) (lf 5973401625) (lf 16980598971) (lf 7315267597)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 14832853203) (lf 17249034479)) (node (lf 14161240211) (lf 3825655833) (lf 128108474179749) (lf 3359031)) (node (lf 156136825372684) (lf 1630279) (lf 62129722712165) (lf 3457383)) (node (lf 127005875314855) (lf 6107619411) (lf 958515) (lf 127005875314855))) (node (node (lf 40133852209157) (lf 131953275027624) (lf 8389369941) (lf 1056881)) (node (lf 1237015) (lf 9224227824150620029098) (lf 131407143526567) (lf 3195205)) (node (lf 12819095703) (lf 119310502125765) (lf 139104396091621) (lf 3424627)) (node (lf 89464347826477860678582280) (lf 102762974726248130400518164) (lf 2056419) (lf 89464347826477860678582280))) (node (node (lf 1155085) (lf 12685041829) (lf 1576312102422495262) (lf 3227913)) (node (lf 118209782210711) (lf 12819325103) (lf 57731273269289) (lf 3244369)) (node (lf 15235080355) (lf 1925325) (lf 16175194287) (lf 126456051843126)) (node (lf 3959808043) (lf 122609976631495) (lf 16577781975) (lf 3959808043))) (node (node (lf 10035389090457605734408) (lf 93696104730989123407855654) (lf 7181492323) (lf 3195163)) (node (lf 7969822186296669536392) (lf 55530236715013) (lf 1080992019110461608) (lf 3277151)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 132507192074417) (lf 125905424130181)) (node (lf 4228259887) (lf 48933972287513) (lf 16846119099) (lf 4228259887)))) (node (node (node (lf 78582687194285503361908741) (lf 3288719401) (lf 16846151899) (lf 16577847487)) (node (lf 5704425491) (lf 12416639129) (lf 1044961022799544484) (lf 3522871)) (node (lf 4228112411) (lf 14362935495) (lf 8389501035) (lf 3457387)) (node (lf 819750800968704162) (lf 14295916691) (lf 974899) (lf 819750800968704162))) (node (node (lf 40134926082057) (lf 3691405347) (lf 1024093) (lf 3187075)) (node (lf 47830836387863) (lf 16980091067) (lf 9076870068535266394310) (lf 3375433)) (node (lf 10805821584) (lf 128107668906183) (lf 1080994218402152652) (lf 3219847)) (node (lf 97318121824393) (lf 990910679573217428) (lf 1859763) (lf 97318121824393))) (node (node (lf 112709673787525) (lf 12684927125) (lf 122610177982622) (lf 3244303)) (node (lf 963870386419851410) (lf 860289795624386718) (lf 62129453998121) (lf 3424597)) (node (lf 2751766563) (lf 5436448837) (lf 1080995317913796782) (lf 138550948364346)) (node (lf 58827026554915) (lf 9076770979996205891734) (lf 8389615723) (lf 58827026554915))) (node (node (lf 14026940553) (lf 105015642841255) (lf 15369789603) (lf 3522845)) (node (lf 3959676955) (lf 11953940561512800755716) (lf 7449960491) (lf 3440993)) (node (lf 30239321546787) (lf 7583965257) (lf 132507057660081) (lf 30239321546787)) (node (lf 7449468967) (lf 119311441666201) (lf 14020102025499227619420) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 119311240331416) (lf 141304224522429)) (node (lf 1204243) (lf 9076653869361651925158) (lf 1876069) (lf 3408169)) (node (lf 120407194820755) (lf 117111478853765) (lf 15906726059) (lf 3391845)) (node (lf 30239724199971) (lf 132505178579089) (lf 8892402629997261095088) (lf 30239724199971))) (node (node (lf 11074117765) (lf 925745) (lf 1810525) (lf 1153058959534047422)) (node (lf 10268876947) (lf 34638576115739) (lf 108203214782563847118798918) (lf 3408193)) (node (lf 10805829787) (lf 57729796874309) (lf 68726792429645) (lf 3342703)) (node (lf 57727649128487) (lf 1744981) (lf 811059) (lf 57727649128487))) (node (node (lf 110511187370117) (lf 1532083) (lf 139103053717709) (lf 3326211)) (node (lf 87421443301523) (lf 4228341791) (lf 9076870067985174806694) (lf 3195211)) (node (lf 87650737709102135901454371) (lf 7969930299079227113608) (lf 62129856929839) (lf 3473789)) (node (lf 6789194545579406164104) (lf 103367511432038939215151174) (lf 7852564565) (lf 6789194545579406164104))) (node (node (lf 1433759) (lf 103366442385556) (lf 1585337443887579216) (lf 3277079)) (node (lf 10330573028832560988180) (lf 175930450886712) (lf 132506789404841) (lf 3408215)) (node (lf 55528088969221) (lf 14027432133) (lf 111225898279995991730552880) (lf 1753174)) (node (lf 128655344124075) (lf 48934106603593) (lf 2072827) (lf 128655344124075)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 6107586587) (lf 1153060609606779068)) (node (lf 10134659219) (lf 9076653868811560468630) (lf 107598678058756990325784612) (lf 3391789)) (node (lf 119857371898002) (lf 954875284611965060) (lf 15772442795) (lf 3539301)) (node (lf 127004935774371) (lf 5839167571) (lf 1007733) (lf 127004935774371))) (node (node (lf 7231862348606289805445) (lf 132503030849705) (lf 68725718605909) (lf 8658067569)) (node (lf 117108257235077) (lf 11585104749883086422042) (lf 108203214782563297027211302) (lf 3522881)) (node (lf 10671579287) (lf 99135754527527676485877828) (lf 132507057873125) (lf 3506545)) (node (lf 57728185999397) (lf 102762974726248130400632852) (lf 2023651) (lf 57728185999397))) (node (node (lf 110512261177481) (lf 12282388643) (lf 6376087639) (lf 3547567)) (node (lf 118209782161559) (lf 105015911309487) (lf 57731273498665) (lf 3457357)) (node (lf 15235063971) (lf 8560262142083443753096) (lf 16175194347) (lf 1245208)) (node (lf 8560118009301034123400) (lf 103367511432038939215052822) (lf 2023655) (lf 8560118009301034123400))) (node (node (lf 5435957261) (lf 30239992635415) (lf 6913040483) (lf 3473689)) (node (lf 88520954912905) (lf 1613893) (lf 128108474212521) (lf 3490139)) (node (lf 15369281699) (lf 15906480325) (lf 132507192107217) (lf 2064508)) (node (lf 7315169293) (lf 48934106505241) (lf 2056427) (lf 7315169293)))) (node (node (node (lf 1409392645) (lf 1450033) (lf 16846135515) (lf 17248936159)) (node (lf 7748434236364146507923) (lf 31339772715033) (lf 130307497435301) (lf 3408183)) (node (lf 156136825323532) (lf 56630687899719) (lf 7584194667) (lf 3506535)) (node (lf 100617059360931) (lf 5839151123) (lf 1007735) (lf 100617059360931))) (node (node (lf 22541666230281) (lf 131953275027600) (lf 761941) (lf 17249050865)) (node (lf 30238247673875) (lf 9224227824150620029082) (lf 127008828350631) (lf 3227973)) (node (lf 14966579351) (lf 128106595147973) (lf 132507057823949) (lf 3252619)) (node (lf 89464347826477860678565896) (lf 119311307530437) (lf 2056403) (lf 89464347826477860678565896))) (node (node (lf 139277) (lf 12013838485) (lf 14967070935) (lf 3326217)) (node (lf 819742003801809042) (lf 12819325087) (lf 62129454227529) (lf 3342673)) (node (lf 15235113123) (lf 1925339) (lf 16040943847) (lf 131953610063926)) (node (lf 3959775267) (lf 9076798002144061571270) (lf 16577781943) (lf 3959775267))) (node (node (lf 10805715085) (lf 93696104730989123407855638) (lf 6913024035) (lf 3326235)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 1049465172316979368) (lf 3342687)) (node (lf 15369281669) (lf 1712209) (lf 132507191877809) (lf 15369281669)) (node (lf 3154468903) (lf 5973286937) (lf 2072701) (lf 3154468903)))) (node (node (node (lf 10000343173) (lf 401449) (lf 14967070875) (lf 16040845503)) (node (lf 1677893637) (lf 101717107875993) (lf 1062975421309026468) (lf 3359035)) (node (lf 6375596059) (lf 15436677319) (lf 68727060930661) (lf 3506539)) (node (lf 1035923583082487970) (lf 14698602707) (lf 1007715) (lf 1035923583082487970))) (node (node (lf 9740205143287027277828) (lf 3691405331) (lf 68725718556749) (lf 3195139)) (node (lf 47832447000599) (lf 16912982202) (lf 9076870068535266394278) (lf 3424585)) (node (lf 10805772432) (lf 119310502125705) (lf 1135039063399416012) (lf 3375485)) (node (lf 97318121808009) (lf 972894631594852500) (lf 1728691) (lf 97318121808009))) (node (node (lf 13691363460) (lf 103366442500260) (lf 6376104017) (lf 3260687)) (node (lf 1253401) (lf 4228325425) (lf 132506789404901) (lf 3473749)) (node (lf 55528088969251) (lf 6241787981) (lf 1974385) (lf 1638472)) (node (lf 58827831894059) (lf 9076798002144061472918) (lf 8389615707) (lf 58827831894059))) (node (node (lf 11879587985) (lf 105015642841239) (lf 15772475619) (lf 3490079)) (node (lf 3959644179) (lf 117111747322053) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 56627600613411) (lf 5436416017) (lf 141303419314353) (lf 56627600613411)) (node (lf 7449600047) (lf 119311307448473) (lf 14020102025499227553884) (lf 7449600047))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 1794139) (lf 139104127525053)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 107598678076773038304280644) (lf 3424553)) (node (lf 120409073901723) (lf 125907571875973) (lf 16040943843) (lf 3424613)) (node (lf 56628540137507) (lf 132505178546321) (lf 9445818464107209818288) (lf 56628540137507))) (node (node (lf 11074183301) (lf 3288670225) (lf 6241869909) (lf 1153056760510791870)) (node (lf 117108257235091) (lf 34638576050203) (lf 108203214782563847118798886) (lf 3440961)) (node (lf 10805829783) (lf 44535120437257) (lf 8389501029) (lf 3408241)) (node (lf 57728185999399) (lf 46734814781461) (lf 679987) (lf 57728185999399))) (node (node (lf 110512261111941) (lf 1466531) (lf 121510666338508) (lf 3350935)) (node (lf 100615582834835) (lf 4228309039) (lf 1908841) (lf 3244363)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 62129856897071) (lf 3506557)) (node (lf 8560118009301034123428) (lf 103366625961301253300994070) (lf 7986798679) (lf 8560118009301034123428))) (node (node (lf 11678236816) (lf 1499191) (lf 1585337443887546448) (lf 3375385)) (node (lf 10330573028832560988168) (lf 175930450886704) (lf 128108608430249) (lf 3473751)) (node (lf 6778298373) (lf 14832771277) (lf 111225898279994892218925104) (lf 1867876)) (node (lf 3288686605) (lf 48934106603545) (lf 16980599019) (lf 3288686605)))) (node (node (node (lf 872488965) (lf 12819226791) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (lf 10403111059) (lf 1515577) (lf 107598678076771388835266596) (lf 3522861)) (node (lf 119859250970779) (lf 1026932878649892996) (lf 9224444023324234498218) (lf 3359079)) (node (lf 100617059377319) (lf 6107603027) (lf 958563) (lf 100617059377319))) (node (node (lf 1122313) (lf 132503030800529) (lf 8389369947) (lf 8658067569)) (node (lf 14295441557) (lf 105016045559979) (lf 128108608643239) (lf 3547567)) (node (lf 12819095707) (lf 99135754527523827993837576) (lf 139104396091627) (lf 3539313)) (node (lf 89464347826477860678582308) (lf 102762974708232082422267924) (lf 2023635) (lf 89464347826477860678582308))) (node (node (lf 110512261243017) (lf 12282388627) (lf 6376087583) (lf 3178761)) (node (lf 100615985488019) (lf 105015911309471) (lf 62129454243913) (lf 3178833)) (node (lf 11476983971) (lf 181426532859980) (lf 16175194343) (lf 1376296)) (node (lf 8560118009301034107016) (lf 122610110882003) (lf 2023639) (lf 8560118009301034107016))) (node (node (lf 3288473609) (lf 34638307581975) (lf 7181475939) (lf 3490073)) (node (lf 6789122479188201341064) (lf 55530505183301) (lf 132506789159081) (lf 3211615)) (node (lf 11342749829) (lf 15906611405) (lf 141303419363561) (lf 11342749829)) (node (lf 1351139265060618276) (lf 5973385289) (lf 2056411) (lf 1351139265060618276)))) (node (node (node (lf 4630618117) (lf 3288719401) (lf 14832853147) (lf 17248936127)) (node (lf 1220629) (lf 3825541145) (lf 1062977070778040516) (lf 3473719)) (node (lf 1302559) (lf 179226167279687) (lf 68726792478821) (lf 3539303)) (node (lf 127005875298467) (lf 14430150867) (lf 974947) (lf 127005875298467))) (node (node (lf 40133852274697) (lf 131953274978448) (lf 8389369933) (lf 17249042672)) (node (lf 47830433718291) (lf 9224218816401005428890) (lf 131407143297191) (lf 3342661)) (node (lf 14966841503) (lf 110514274869385) (lf 139104396091597) (lf 3449251)) (node (lf 97318121824421) (lf 121510330671253) (lf 2056371) (lf 97318121824421))) (node (node (lf 106501) (lf 12685090981) (lf 14967070879) (lf 3162383)) (node (lf 963857191877664914) (lf 12819292335) (lf 62129454227497) (lf 3375445)) (node (lf 8338730055520019054755) (lf 15705260236) (lf 16040943791) (lf 1490998)) (node (lf 7181000739) (lf 8191327264458147414166) (lf 16577650871) (lf 7181000739))) (node (node (lf 10805715081) (lf 93696104703966975552176150) (lf 15504023779) (lf 3391773)) (node (lf 7969822190145161560200) (lf 55531042021381) (lf 1080992019110232232) (lf 3375457)) (node (lf 1026913085091496068) (lf 5436448841) (lf 141303419347153) (lf 1026913085091496068)) (node (lf 4228243499) (lf 119311441764553) (lf 114852675792889672658419804) (lf 4228243499)))) (node (node (node (lf 11074084997) (lf 3288670225) (lf 14698569883) (lf 1153058960071049438)) (node (lf 5704458261) (lf 12416524441) (lf 1062977070777794724) (lf 3277119)) (node (lf 6375596055) (lf 15436792007) (lf 62129722662989) (lf 3211631)) (node (lf 1035927981531652258) (lf 14430134419) (lf 1007699) (lf 1035927981531652258))) (node (node (lf 9740205152083120300036) (lf 3959840803) (lf 6241820749) (lf 3227907)) (node (lf 47832446984211) (lf 1564735) (lf 8781695141208057757862) (lf 3457353)) (node (lf 1335331) (lf 128107668906181) (lf 1135037413930598604) (lf 3391869)) (node (lf 128104984289445) (lf 990909030104334484) (lf 1126035161941164210) (lf 128104984289445))) (node (node (lf 148437157003280) (lf 103366442500244) (lf 6241853521) (lf 3326223)) (node (lf 48929945346069) (lf 8657559609) (lf 128108608659657) (lf 3490133)) (node (lf 6778298403) (lf 7315529805) (lf 62129856946257) (lf 1736788)) (node (lf 10994736881380318601250) (lf 9076798001593970114710) (lf 8389615675) (lf 10994736881380318601250))) (node (node (lf 14027071633) (lf 100617327796375) (lf 15504007331) (lf 3522847)) (node (lf 6107389979) (lf 125907840344261) (lf 16040960235) (lf 3514795)) (node (lf 30239724216359) (lf 7583965201) (lf 141303419117745) (lf 30239724216359)) (node (lf 91277957943850287122169894) (lf 119311374647496) (lf 14020088513050675347548) (lf 91277957943850287122169894))))) (node (node (node (node (lf 1335443) (lf 11745452199) (lf 6376104027) (lf 1153060609606910172)) (node (lf 1812111379) (lf 9076626847213796245654) (lf 107598678076773038304280612) (lf 3162411)) (node (lf 120409073868947) (lf 125908377247941) (lf 16846282987) (lf 3457381)) (node (lf 56628540203047) (lf 114912656949392) (lf 9445818464106941382832) (lf 56628540203047))) (node (node (lf 13221666949) (lf 7583703081) (lf 8389369947) (lf 1126035162746568894)) (node (lf 14295408787) (lf 11585104751532957909034) (lf 108202919607636519910162470) (lf 3473729)) (node (lf 12819112095) (lf 57729259970569) (lf 7315693645) (lf 3457393)) (node (lf 57727112241161) (lf 102762974726248130400632900) (lf 111830139851395718072385586) (lf 57727112241161))) (node (node (lf 92919001391241) (lf 1466515) (lf 138553297944780) (lf 3514795)) (node (lf 118207768879251) (lf 4228309023) (lf 62129454243941) (lf 3260747)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 1648378493627318318) (lf 3539325)) (node (lf 8560081976655523119240) (lf 103367511432038939215151126) (lf 7986798647) (lf 8560081976655523119240))) (node (node (lf 1187857) (lf 34638441930803) (lf 1585337443753328720) (lf 3408153)) (node (lf 10330573028832560971784) (lf 1441222253663944752) (lf 132506789388489) (lf 3490135)) (node (lf 11342749859) (lf 15906513101) (lf 132507192107241) (lf 1884262)) (node (lf 3288637453) (lf 5973401673) (lf 16980599003) (lf 3288637453)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 14967087323) (lf 1153060608667254972)) (node (lf 14161207443) (lf 3825655849) (lf 107598678076773038304034852) (lf 3457327)) (node (lf 156136825372692) (lf 1026937276964839556) (lf 1941613) (lf 3408231)) (node (lf 127005338443943) (lf 5704933395) (lf 958547) (lf 127005338443943))) (node (node (lf 22541666164741) (lf 97318457376912) (lf 6241820749) (lf 1056893)) (node (lf 14295408773) (lf 105016045559963) (lf 131407277777063) (lf 3178821)) (node (lf 14966579355) (lf 99135754527527676485877768) (lf 139104127639781) (lf 3359091)) (node (lf 89464347826474012186542088) (lf 102762974726246480931749908) (lf 2023603) (lf 89464347826474012186542088))) (node (node (lf 756688309946753156) (lf 12550824083) (lf 6376054815) (lf 3211529)) (node (lf 118209782145171) (lf 12819325111) (lf 62129454243881) (lf 3211601)) (node (lf 12013854883) (lf 1794253) (lf 132507192058031) (lf 117659958689846)) (node (lf 1400875) (lf 122610110881943) (lf 2023607) (lf 1400875))) (node (node (lf 5435957257) (lf 93694038668630720082395158) (lf 6778806307) (lf 3522841)) (node (lf 7969822190145161576596) (lf 55531042054213) (lf 1080992019110461640) (lf 3244383)) (node (lf 15369314469) (lf 14832738445) (lf 132507192074449) (lf 15369314469)) (node (lf 1351139265060569100) (lf 5973385241) (lf 2056379) (lf 1351139265060569100)))) (node (node (node (lf 2483200005) (lf 401455) (lf 14967070931) (lf 17248805055)) (node (lf 1677893651) (lf 12416639145) (lf 1062977070778040484) (lf 3506487)) (node (lf 2080595991) (lf 127008023060679) (lf 7315742821) (lf 3359083)) (node (lf 127005875364007) (lf 14698586323) (lf 974931) (lf 127005875364007))) (node (node (lf 40134926016521) (lf 3959873587) (lf 761933) (lf 3162371)) (node (lf 30238650343447) (lf 9224227823600260169882) (lf 135805189808295) (lf 3342663)) (node (lf 10805821592) (lf 119311039013063) (lf 139104127590605) (lf 3187075)) (node (lf 128104447402149) (lf 990910679573217476) (lf 1859795) (lf 128104447402149))) (node (node (lf 630797) (lf 12685090965) (lf 14967038111) (lf 3211535)) (node (lf 963870386419859607) (lf 12819292319) (lf 57731139051561) (lf 3391829)) (node (lf 1351717) (lf 1679437) (lf 16040911023) (lf 1523770)) (node (lf 7181131819) (lf 9076798002144061571222) (lf 2056315) (lf 7181131819))) (node (node (lf 11879456905) (lf 93696104730989123407757334) (lf 15772459235) (lf 3440925)) (node (lf 1269787) (lf 11953868503918762827780) (lf 1925227) (lf 3408225)) (node (lf 1368103) (lf 7583965261) (lf 141303419347121) (lf 1368103)) (node (lf 7449468971) (lf 119311441764505) (lf 14020102025499227619436) (lf 7449468971)))) (node (node (node (lf 13221568645) (lf 7583703081) (lf 16846119067) (lf 1153058960071049406)) (node (lf 46730922074117) (lf 101717040758936) (lf 1892455) (lf 3350935)) (node (lf 6375858207) (lf 1646665) (lf 7584194661) (lf 3244399)) (node (lf 1384489) (lf 14698569875) (lf 1007667) (lf 1384489))) (node (node (lf 92918464454789) (lf 3959840787) (lf 8389369941) (lf 3252619)) (node (lf 47832447049751) (lf 4228341815) (lf 9076843046387410583718) (lf 3490121)) (node (lf 2617548835) (lf 119311039013001) (lf 1957999) (lf 3416479)) (node (lf 128105521160357) (lf 990910679573102740) (lf 8389566565) (lf 128105521160357))) (node (node (lf 1302673) (lf 101167016476820) (lf 1585318752055656528) (lf 3490065)) (node (lf 10330428896601853558792) (lf 175926021652528) (lf 128108608659625) (lf 3539285)) (node (lf 2751766533) (lf 5167947789) (lf 111225898279995991999184944) (lf 126458199326806)) (node (lf 102266259726498) (lf 1777753) (lf 8255266875) (lf 102266259726498))) (node (node (lf 14027202705) (lf 105015642742935) (lf 15772442787) (lf 3359011)) (node (lf 50031738707987) (lf 112713432342661) (lf 15906726115) (lf 3539297)) (node (lf 56628003282983) (lf 12396716465226405969936) (lf 9445818464107210014928) (lf 56628003282983)) (node (lf 11879702699) (lf 119311374647448) (lf 14020102025498824900700) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11823b6c301076d 0x119a3b7c4290896 0x9ca3b8c377086e 0x113c16383c70b4a) (w 0x15142524773817e 0x163c1d84775830e 0x1ccc36243a98752 0xec6000834d0c7a)) (q (w 0x1dde02f806105b1 0x1a8c36bc73f0dad 0x1aae32586aa8ef3 0x18f23bdc7290e0d) (w 0x195a31ec0010c7e 0x402e863b0e72 0x15407d80f90c7f 0x1a923bec113021e))) (q (q (w 0x52c240477f8e6a 0xc00381748f03 0x73403c858882eb 0x1a423c1c4e9045a) (w 0x1e1e35087858e92 0x86c0c082df04e2 0x1c323c4c5c7051e 0x1e2e380870d8e92)) (q (w 0x1e0a3c6c39f0b79 0x1cfc39e478382de 0x1a8a3c8c6a30f1f 0x1e4417147938e7e) (w 0x191e32386dc8f2b 0x1e5e11680470395 0x6723bcc7790755 0x10e42304799829a)))) (q (q (q (w 0x174322865c8f37 0x195439b864c8c8b 0x169a32ec05d007a 0x10fc2fc479d8e5e) (w 0x2941cc83b88f3f 0x1cbc3a4873a8f43 0xf4a397c5a70bf2 0xe5c2de47a3872a)) (q (w 0x1e9e35282e88f4b 0x1ea6095808d01a5 0x1eae23a84df0975 0x1a623d6c43308c1) (w 0x29c12e46998c96 0x1e3c39247af848e 0x1ece1ca83d88f63 0x1bda3dac6a305d1))) (q (q (w 0x118439ec73d0e7e 0x1bee37e86fa8f6f 0x1eee23087b98d52 0x12623dec79105d1) (w 0x3521d9c5b70766 0x1efe14182870262 0x195c3e0c7390d85 0x15043e1c05d069a)) (q (w 0x1d2433247c58a8a 0x11fc2de46918d22 0x1e2615f87888f8f 0x13ac14e816f0391) (w 0x1f2e1fc87628f93 0x1c123e6c29d0e99 0xe6404947058e6a 0x1f4605280088f9f))))) (q (q (q (q (w 0x19d23e9c3fb0eb9 0x1ce434447d58f26 0x1e4e3c987028d13 0x1f5e12380a304b9) (w 0x1a2a3ecc0a70f9d 0x1f6e351868b8e7e 0xf5a338c7390ce1 0x1f441dd47dd8b9a)) (q (w 0xc3a3e8c5b708f2 0xd8e1a4834706c6 0x96a3efc3970771 0x59c12d47e1848a) (w 0x1c0e39f87028fc7 0x159424787258e4a 0x19e632586788fcb 0x80c3f3c12700c9))) (q (q (w 0x1fae37e87448fd3 0x1b6a144c5af0511 0xa1a3f6c7070e52 0x12623f7c1890496) (w 0x1ca43a147f18602 0x12d625a86268fe7 0xada3fac59d0bf1 0x1e2c25447f7857a)) (q (w 0x1fe629285f68f17 0x1fee18b85d107b1 0xb7a3fec5ef056d 0x153430f47ff857e) (w 0x200e2f186069003 0x181a402c1910391 0xa12403c36b06d2 0x125a404c5cf05ae)))) (q (q (q (w 0x1cfc33a480b8a62 0x1cfe23a84948ceb 0x192406c22b0395 0x5140e6480f831a) (w 0x179c1aa48118396 0xee240ac5e51027 0xb3c14248178b6e 0xaf42f782b29033)) (q (w 0x207616980649037 0x5bc12f481f85a2 0x8dc15f82a89043 0x1b0e361834c9047) (w 0xa12412c479092d 0xc0424a48278baa 0x20ae10681ca9053 0x1b622cfc59f0bf1))) (q (q (w 0x20b63a086d98e6a 0x17e4417c79105c9 0xf1a418c5dd057e 0x17c09d48338716) (w 0x14d44094137826e 0x4ee307860b0a5a 0xc62307c12d0211 0x1592409c31d09ca)) (q (w 0x18ea41ac22906fa 0x1b041a648378e72 0xe1403246398c72 0x20062f188008d83) (w 0x125241cc0ab0775 0x19241dc52b08ee 0x14b42bf483d8456 0xc2424c483f8a96)))))) (q (q (q (q (q (w 0x137424c484182e2 0xef2421c4750602 0x1ec0324845872e 0x722424c129108f) (w 0x1c8434e484b82e2 0xb2602e82c90cb6 0x211234ec7490dc1 0xda440a46e18882)) (q (w 0x6b2422c13b0c12 0xb82426c4cb0302 0x177415f85f70f22 0x214626f81c4909f) (w 0x214e2e3818104e1 0x174418b84dd097d 0x32c143485588ea 0x13641bc832e90af))) (q (q (w 0xdac00f830a90b3 0x216e0e484970932 0x19a242ec84102e2 0xc1424c485f8efe) (w 0x19b637e866c90c3 0x19061a686410d8d 0x1622363c1890505 0x137c24b486389da)) (q (w 0x219e01c80e690cb 0xa12434c2eb0751 0xbbc1d4486b8196 0x147c243486d87da) (w 0x10cc436486f88d6 0x21ce235848490e3 0xd32341c7030d05 0x33c14346c58d8a)))) (q (q (q (w 0x21de1bc846690eb 0x119a3bfc77f0d09 0x27443348798f72 0x21f626d849690f7) (w 0x6ca342c7350d09 0x74c1d8477f8efe 0x22060c8828290ff 0x172441c1ff03c5)) (q (w 0x192c33746578cae 0x19a639a86688c97 0x1c1a337c3f310cd 0xc4c25447078fe6) (w 0x2ec2e482728fe7 0x22160c487be90cf 0xeaa443c7b10ac9 0xbbc4394889905a))) (q (q (w 0x2dc059863e90e7 0x22362ce83aa9117 0x8dc16f878710cd 0xeaa447c291057e) (w 0xec2448c5c10862 0xd1a238c47108e6 0x1fb42424893809a 0xe2c1f182ef075a)) (q (w 0x224441685f8912b 0xa1410687e6905b 0x110421047e7850e 0x21343418486912f) (w 0xba2341c46b0996 0xb8a426c0e510be 0x167a42fc8670f0e 0x1b241a6459f8b22))))) (q (q (q (q (w 0x177421c85f88d93 0xefc1ca84009133 0x153425c489b877a 0x1ccc328489d8b96) (w 0x227e05883c88ca3 0x1aca450c04d0395 0x18dc00046b38e66 0x112c1e146378e6e)) (q (w 0x12c0e543918722 0x782451c22d0e67 0x17542de48a58a12 0x2c422483d6914f) (w 0x22ae23a889c9153 0x1252022c0451095 0xe2c1e4484b89ce 0xe9a457c311115b))) (q (q (w 0x17fa458c5f90b3a 0x188a36ec6dd0fd6 0x3ca2d4c6250b52 0xb5c03246238196) (w 0x6442ac462585aa 0x18842da85070506 0xeba283c5cf0b52 0xd941a047eb8712)) (q (w 0x31407648b386d2 0xa0c064880e916b 0xe2c1d5480f850a 0x16841d2848a916f) (w 0x22e62a68586874b 0x105415948bb89c2 0x1c8432d48bd8826 0xf542d683da8cb7)))) (q (q (q (w 0xf6e29f856287ab 0x16f21d2c3a5074d 0xdb42c24721829e 0x32c1ea48bf86ca) (w 0x104c20786209183 0x175406882848827 0x1e763a4879c9187 0xa1225ac4b50515)) (q (w 0x11e40aa48c5819e 0x1fa603d87e8918f 0x189a34dc7490d35 0x6040d748c98892) (w 0x18ee31d80009197 0xd361a687c10dd9 0x1f062e785ef0c4d 0x20de00088370cc1))) (q (q (w 0x224a32dc65b00b9 0xc5c25c4893862e 0x82c45248cd8ba2 0x1e6610387988417) (w 0x1f223e0c2cf0f81 0x18cc41f47c9809a 0x225e1cb8896907f 0x1dd2451c4ed1145)) (q (w 0x18c441a47758b8e 0x22562e18894914b 0x1dca43dc3ed10f5 0xa6c40747738b92) (w 0x63218000901f 0x17200cc6490031 0x195402e46438cb2 0x1c632f807080bb))))))) (q (q (q (q (q (q (w 0x482324c67b0241 0x1a040a141218cfa 0x50e33f81428cab 0xd820fec68f03f9) (w 0x1bac20643618d96 0x196638c84fa881b 0x13ea32fc71709f5 0x1cc42d344fb8e36)) (q (w 0x50e3a481428b4f 0x1af232fc7490cbd 0x1ca4388467b8e52 0x19fe39487268cfb) (w 0x7f232ac7290ca9 0x1ca41b041fd8e52 0x1966394865886c3 0x1b9a340c6fd0d7d))) (q (q (w 0x1bf4038468f8dfa 0x192637e864880e3 0x1aea206c6fd0819 0x1cd42d346bb8e6a) (w 0x1a36356868c8b4f 0x48200cc6ad0031 0x1cdc34341218d5a 0x17639b805c8d0f)) (q (w 0x18ea356c7390d61 0x1ce4361463b8e72 0x194e34f86528d63 0x2339c69f0ce5) (w 0x179c44b40018d3e 0x1af611b87888d3f 0x130235fc1070011 0xef225ec4bd0b56)))) (q (q (q (w 0x11b43ce44c18b76 0x1b2e01f80808d87 0x1b9e2f886bf0565 0x1bae1b6836b0779) (w 0x1bf612482cf0ff9 0x1bca388c4770b79 0x23406c47178c8a 0x10e408747198256)) (q (w 0x172c2a984b88e37 0x1ca60b081b28e4f 0x1c6029837b00e1 0x126424b836b0615) (w 0x1cd611185648e63 0x1cde0b085c310dd 0x6be0bc8159035d 0x216239cc21f0ac9))) (q (q (w 0xb823a4c03907e6 0x16dc1e947898436 0x1f0a3cec3170972 0x19ec33547fd86ee) (w 0x87402981ee8cd7 0x74c239814290b3 0x21be37d846688e7 0x87c28f83790fc9)) (q (w 0x225e106819a8fcb 0xfbc04e84330755 0x234637d872a919f 0x352469c69d0cc9) (w 0xa0c14381310116 0x235e27e855891ab 0x21b246cc161090d 0x122a46dc6670dae))))) (q (q (q (q (w 0x236c43d48dd8e16 0x1b3243dc09d0866 0xaaa46dc37f0c72 0x14bc30642ab81f6) (w 0x137424a48df8bca 0xbf442548e185fa 0xe3421283aa9097 0x1444236848691c7)) (q (w 0x123c17986b08a23 0x20dc06048e58a22 0x239e08e80e2906f 0xd6e1ad83590751) (w 0x9841318241053d 0x1096212846091d3 0x3e0d6800f0361 0x39a475c15b090d))) (q (q (w 0x8740d948ed8066 0x23c6298860691df 0x1444472851d0d61 0x6cc09f81b08a3b) (w 0xbc0b181b2827f 0x23ce273830a91cb 0x9ca47ac4790935 0x150425148f7846e)) (q (w 0x23ee1cd85bc91f3 0x23f623a84dd092d 0xba2475c46f11d5 0x8dc4294225844a) (w 0x11f40ca84ba91ff 0x1872480c4e10ba6 0x12a2481c54b0bd6 0x17743cf49058b42)))) (q (q (q (w 0x242608e8460920f 0xe9a236c46d11b1 0xea2485c7410db2 0x16f2486c7410db2) (w 0x22421cfc39f048e 0xddc3e2490f87de 0x1f162b2855f06fa 0x22da488c0f9021d)) (q (w 0x91400448b787ca 0x17d248ac2471227 0x17041f78431121a 0x10ac48585f88beb) (w 0xe9a486c5c1071a 0x66248bc4850b42 0x149446c4919841e 0x1ef63de85fe9237))) (q (q (w 0x126448ec5b70775 0x8ec31d491f8602 0x2d431f42398472 0x93400449218172) (w 0x32c3d949238496 0xa6414349258baa 0x145c23649278482 0xbc04d80e688db)) (q (w 0x24ae013830c9253 0x1182496c67d0d29 0x19b437d80e31152 0x20f6116883c925f) (w 0x24c6106820f0c3d 0x148417287910bed 0x222448349338446 0x22262e0809d087e)))))) (q (q (q (q (q (w 0x159449ac67f0d4d 0xb1c171493785ca 0x24ee2d387409273 0x202a49ec3fb0775) (w 0x124c306480b89d2 0x178c478493f877a 0x1dfe3bf82e89283 0x18fa4a1c475097d)) (q (w 0x23442b24945858e 0x1a9416f48d188ce 0x25263478712928f 0x252e429878705cd) (w 0x182442285b10929 0xa5c44248458a62 0xe542de494d848a 0x25463ba888a929f))) (q (q (w 0xf1e1e388d301c5 0xde41f6863111a1 0x1fb41d348d18866 0x157a469c4850fdb) (w 0x13642b149538a3e 0x1ee4173495586f2 0x187c22482bd08ca 0x1c3425149578c3a)) (q (w 0x256e2d0848c92b3 0x20e23fec37d0ff9 0x11041dc495d8606 0x258623d85bc92bf) (w 0xeda4b1c5a10945 0xe2c1e14965872a 0x259e1b4830e8787 0xf4c099808b01a5)))) (q (q (q (w 0xde4232496987b2 0x25b64a483ca92d7 0x24be2118095125d 0x7224b7c79305c9) (w 0x7224b8c01f0052 0x17e24b9c01b004a 0x10c441647b78f6e 0x221c2ff482d8716)) (q (w 0x19f436d48878872 0x113c22587c292eb 0x25e63c786e292ef 0xba24bdc13301b1) (w 0x176c2fc497d8d56 0x11d423c819c92ff 0x260e2d283c89303 0x11824c2c20d0331))) (q (q (w 0x12a24c3c3ef0862 0x1a6433e82750b46 0x168e2e386e90dca 0x168413a892d0951) (w 0xc4c2d183c90b4a 0x168e2e380bb07d6 0x18fa1e5c69d0795 0x243a0bcc17d02f2)) (q (w 0x1b5c218862f0fea 0x1bc4228463f8f1e 0x18bc17446418c82 0x176c29487c28d33) (w 0x1fd62fc85ff0bb2 0x243e2ec85190bed 0x1fd421384350d92 0x18bc16282c70c8a))))) (q (q (q (q (w 0x10d60bb81c8884f 0x1b5c1d3859d0bf9 0xdcc2c347f58f1e 0x187409a861e925b) (w 0x22aa4c4c54d0b96 0x262436048ab89b6 0xc441e146c19176 0x152423d84ba9177)) (q (w 0x152423d88cc9317 0x263e26d873e931b 0x200631985cb1001 0x264607a812501e1) (w 0x20124c9c177038d 0x1abc17b48058536 0x10b44bf49958c6e 0x25fe0bb81c2885b))) (q (q (w 0x14562ec85150bed 0x23ea3f0c16b0fc1 0xd5247dc5ed0b9a 0x211a4cbc5350a5a) (w 0x14dc1aa48478246 0xa2414049998a5e 0x5c40b480088503 0x21d612688748513)) (q (w 0x7224cdc4390f6d 0x3ca4cec1c500ee 0xa1a4cfc0ef0036 0x190a4d0c24b032a) (w 0x3520edc6c503b6 0x12c0e640d58256 0x18ec37684508257 0x269602681cc9347)))) (q (q (q (w 0x269e23584c70949 0x20b24d4c5c1120d 0x131c243482d8b82 0x16fc28d89ab88d6) (w 0x26be34e8832935b 0x8240f049b18dea 0xee405380089367 0x26de1b5830e936b)) (q (w 0x26e63a087050919 0xaca4ddc4230c15 0x26f62f482430572 0x27421f86dd0755) (w 0x9143f146dd8b82 0x26fe0b881cc8fc7 0x352066c0cd1011 0x64414340d5811a))) (q (q (w 0x17fc2c585fa9383 0x17fe48283c88bf7 0x24161cc808b0779 0x2212363c24b0d8d) (w 0x740e548858496 0x25241e449c3838a 0x17142cd859d0952 0x63416a82828b37)) (q (w 0x7144ce82329293 0x119c39e85fa938b 0xda4186473d8872 0x17ea4e3c3bb0772) (w 0x1e3c45847078e0e 0x5b400448b18dae 0x16ec12f49c982ce 0x21ca4e5c3991392)))))))) (q (q (q (q (q (q (q (w 0x1c1e2df84310e0e 0x245a439c5c310e5 0x17f43a086d90e0a 0x2ec4b684a28bfb) (w 0x24da251c5c70626 0x1c2248bc63106f2 0x147c48b49378d1e 0x273e00f81c2939b)) (q (w 0xd4c27e84450c0d 0x1874108855906a2 0xa0a27ec5e30c42 0x122a4e8c2870262) (w 0x1fca4e9c2ef0b86 0x119a3f9c4c908d6 0x33c1ee49d586f6 0x75c32f49d7873a))) (q (q (w 0x221600388848cbf 0x7324ecc09d10e1 0x22c00449db807e 0x27761db83b9004e) (w 0x9240c682cb0505 0x277e29786088597 0x1124a1c4df1285 0xce41eb404589d6)) (q (w 0x275c004433987ba 0x2786025803f0636 0x250e0c885d31285 0x1a7438689630791) (w 0x1b9c4d982b492c7 0x93c003800306a6 0x24943ae4003820e 0xf9c1f6874b0ec6)))) (q (q (q (w 0x121a083c3df07e6 0x1d8a15ac46b0992 0x3ca373c75d072a 0x249602f804701b2) (w 0x26ce1bc84cd0655 0x278e05d83e901c5 0x21ba4f2c62b0bf5 0xc041dd486f86e6)) (q (w 0x3664c880d893cf 0xdec197866b01c9 0xdee0b6825e865f 0x8040ce466b8152) (w 0x25407849e9839a 0xcb41d680b1005a 0x1a7434086470792 0xbbc24587010e12))) (q (q (w 0xe2c2e1846b0992 0xeb2196c3e30626 0xf8c17784a912ea 0x11ac2e1838b0626) (w 0x133c11381ac8d03 0x1b2418a88f892eb 0x5340cd43158d6e 0xe3c00083148d6f)) (q (w 0x11ec3934001871a 0x1c9e298898e862b 0x275a47cc4e11319 0x175443a498d8baa) (w 0x212e299884a90eb 0x21f2470c47511c1 0x173c4a4487d88ea 0x21ce26488729293))))) (q (q (q (q (w 0xa28ac5bf0a29 0x8f423940038be2 0x24362ed890c88e7 0x217248dc5bf1235) (w 0x1c4a64045808a 0x18fe2e0863e90bb 0x20b23fac5c10fe9 0x1704458482d87c2)) (q (w 0x25362db89dc9163 0x24ca4b1c5c512c5 0xa3c4a549338c5a 0x1c1e26487069297) (w 0xcba1f5c3eb0945 0x1714196432f87e6 0x128e26c87e4865b 0x17f228ec5c30a39))) (q (q (w 0x17544f045fd8b82 0x8c403082348fcb 0x8d6317873c8463 0x128a197c035065d) (w 0x110430344a382c2 0xfec48e473d8bc6 0x1d5a4c7c8290602 0x135c39442b38566)) (q (w 0x18842f787568e53 0x251a4ebc2bd057e 0x1a4413949478d0a 0x14cc29583548d23) (w 0x196c33180c093bb 0x278629686088cc7 0x23ca295c52b092d 0x23ce24d849706d2)))) (q (q (q (w 0x17f629282ef0bf9 0x160245cc4db1171 0x13021b3c58706ce 0xbbc25149eb8612) (w 0xdb430544a38b86 0x146c24749ed8c12 0x9dc2cc826e93df 0x58c17a89ee84df)) (q (w 0x1ef213bc4d50b7e 0x195a4f7c5c10862 0x27c635882170442 0x9d24f9c2210f85) (w 0x1e2c43949f5810a 0x1e8a3c5c46b0626 0xcf418649f787ee 0xef41dc84910052))) (q (q (w 0x124610d8698867b 0x21aa34cc2b904b9 0xa6412e486b8baa 0x31414349f98482) (w 0x90414c825e93f7 0x202e0b7880a93fb 0x50a0a6c14d0331 0xe6400449ff88de)) (q (w 0x280e0b581731403 0x17ea502c22705c1 0xdf4233482f905e 0x1d6c42a8764940f) (w 0x121a42ac7670ec6 0xfd43b64a0989aa 0x106620c85bc8edb 0x1e8c459840f06a9)))))) (q (q (q (q (q (w 0x22ce47c84e1062e 0x282e03c807f0395 0xedc1dc88071255 0x283622183549257) (w 0x9c1dc4a0f8882 0x22a44b54a11876e 0xa2442848a981c6 0x1db61ca876c90a3)) (q (w 0x1d823a7c5c50e9d 0x1d7a3a9c7530b92 0x1d3a3a8c7510b92 0x12ea3a7c7510b8e) (w 0x18c417447518a9a 0x21da3b0c2230ebf 0x154403248778c62 0x1894310861f08ae))) (q (q (w 0x28561cb83549427 0x285e29a83810afd 0x16f250cc63311e1 0xefa50dc5ef0492) (w 0x138444e4a1d8606 0x1534270857e913b 0x28861248818943f 0x182c4f6844106a9)) (q (w 0x289623c85bc9447 0x16f2513c30706a9 0x28341dc4a29873a 0xf4c4b4831508a6) (w 0x2836513849892d3 0x18cc3054a2b8bda 0x210449185bc945b 0xef2517c4df08ea)))) (q (q (q (w 0x1c42518c3b90662 0x270c4914a338bd6 0x17143b34a358322 0x14bc24d4a378ec6) (w 0x154c23d84c29473 0x28f631687689477 0x28fe271854d0979 0x231649188c50011)) (q (w 0x3c43f480250385 0x112520c041133e 0x1fa4076404589be 0xa041438a3512e6) (w 0x25ce020829b0322 0x1924aac22712a9 0x3240324a358092 0x18941418285032e))) (q (q (w 0x29163dc82e89487 0x230a407c625101d 0x1602523c0650c4a 0xd52524c57f00fe) (w 0x18f40ed47c78f8e 0xa9c07d80fd01f2 0x76e2c985990552 0x201c2ccc07f070d)) (q (w 0x1c9c466857f0b02 0x1872525c47509b6 0x21fa526c5ed08a6 0x654141487f83ae) (w 0x189a527c9230012 0x22528c5ed08a6 0x3244044025804a 0x20e618488389013))))) (q (q (q (q (w 0x6444b98923050d 0x14c452549738536 0x17ac2f683549497 0x2956013849894a7) (w 0x16e40c880451245 0x29c0578008808b 0x74014834494af 0x25862f2896094b3)) (q (w 0x1f8c12e802504b5 0x97c0b689c6804b 0x28c054800894b7 0xc2c014887c94bb) (w 0x21b252fc7270a62 0xbbc38186d7074a 0x21b62e989a0874b 0x1ada4d0c36914bd))) (q (q (w 0x170c3b246b7840e 0xbbc3f6848a94bf 0x225c49347ed88d6 0x25e64bc88ac912f) (w 0xf22530c0a904bd 0x263a1c9c393010a 0x1d43f3498f89ce 0x32c03ac0f101de)) (q (w 0xae412d40ef8baa 0x11ac265891a8fcf 0x298e20e83a09237 0x32c077886d14b9) (w 0xd22436c2990482 0xc4c4b64a65870a 0x1eb24b6c7f307ce 0x11dc2864a6787c2)))) (q (q (q (w 0x29ae055800894d3 0x2012532c4ed14c9 0x3c2402c4df0512 0x1d72536c0a3018a) (w 0x59c0044a6f87c2 0x29c6056825f0cd6 0x59c0b78a01138d 0x13402080ad04be)) (q (w 0x29cc5368a7094e7 0x1d72539c2410536 0x5ac0044a5f94be 0xbd42454a7582e6) (w 0x12e40a289188917 0x13443ad4a77897e 0x1a66121869894f3 0xef253dc28f0ea9))) (q (q (w 0x16ce2d985e7144e 0x122a53ec06f08cd 0x93c3c6416382c6 0x122e1f68876849f) (w 0x289a182c3050939 0x16642c0478d8882 0x12242c6848e8b33 0x123e2cf88528913)) (q (w 0x21dc429c7b905c9 0x91c4e44a7f8446 0x1f8c52e826304ba 0x2a0648a825e8fc7) (w 0x1cd2541c31b07a9 0x1cd6269851f06f2 0xe9a542c0c71391 0x256e38286d912b6))))))) (q (q (q (q (q (q (w 0xe6412f816f14b5 0x126252dc0ad14e2 0xe5c4af4a7189be 0x28e623b8a3892bf) (w 0x2a1e12380a304bd 0x1f42544c5b904bd 0xf2c35047d18156 0xf2e49c80bf089e)) (q (w 0xeea545c35706fd 0x2a3618088431406 0x27c649c89f105d1 0x119a547c19d038d) (w 0x11121bbc42f06ee 0x22f64f6842f917a 0x23c647889a10e4d 0x27ca017c02f01cd))) (q (q (w 0x135c1d249a1921e 0x162e2c5888c874b 0x1f5617487d5021d 0x8a41be887905cd) (w 0x1bec53e80e68453 0xb9e35286a90cd2 0x21e64e8883d0385 0xf5a446c6750ccd)) (q (w 0xba4f9c39d019e 0x170c1d2402f813e 0xe9612187e6813f 0x4023f3c16b1049) (w 0x2202205c40b071e 0x132c46c48258ba6 0x27243a6488188d6 0x1a06264868094fb)))) (q (q (q (w 0x1e7a2fcc42b0bf1 0x13443a6479f8b82 0x2a4e52e825c9523 0xe9a54ac22105c9) (w 0x29d221ec43d05e6 0x2a5e15c83a50fae 0x1d3254cc22312a5 0x27a44b84a9b94f6)) (q (w 0x1e762e8879c93d3 0x2a762ea86c71189 0x13b441e812b00c9 0x4ac0c681c48257) (w 0x237254fc4ed107a 0x1540b280310032 0xc3e403830e8033 0x120246ec0390361))) (q (q (w 0x175442b4aa189fe 0x2a8e04e80e290af 0x192552c23904e5 0x16841d740d181a2) (w 0x2aa602381c2954f 0x28ea0a6c2070299 0x173c5104a3b8b96 0x29362e68a4c9443)) (q (w 0x27ca528c5cd14a1 0x173c50d49f38baa 0x28b62f18a2c9437 0x29b2335c29d0cd5) (w 0x17143f94a6d8532 0x29960258a648fe7 0x29c24aec3fb12b9 0x17143404a7188ea))))) (q (q (q (q (w 0x224e1fc88928d03 0x290a4aac63112a9 0x170c0b14a438ba6 0x1f8e14e87e282c7) (w 0x1e2a555c62f05c5 0x137c4b9478b8992 0x284e2e78a1292e7 0x293a517c5d3145d)) (q (w 0x17544624a4f8ba6 0x266e317899a918b 0x296a4b6c5c512d9 0x170c4ad4a5b853a) (w 0x22ce2e888b292b7 0x12d2556c62f13dd 0x170c3f644b58b9e 0x8a631882288fdb))) (q (q (w 0xf2a53fc63114fd 0xbc400c43cb8b92 0x62cb80008033 0x203a449c4e51125) (w 0x17143c5480f8b9e 0x25ce2e989728f17 0x1fb2459c3f51165 0x26c00c47ed8992)) (q (w 0x2abe10b89a08033 0x1d2a000c38b0001 0x1032558c74d0fc6 0x28d41a1440d871a) (w 0xb943dc848a9567 0x295439847b98866 0x2460488a6294ab 0x1a4614886911545)))) (q (q (q (w 0x298e37786510079 0x1202413c297104d 0x270255ac50b02a6 0x20924e0c2970ba6) (w 0x2243314825852e 0x5cc12f4ab7822e 0xc942b24ab98152 0x1a1433f84890366)) (q (w 0x1a8c35286a70e06 0x12220d9c51f02c2 0xa400447938f26 0x2af61cb89969577) (w 0x2042055c0ab1439 0x247a50ec4ed107a 0x29aa3e8c7f10fa2 0x11dc29540a5814a))) (q (q (w 0x26d650889b48a57 0x1e1434e898310cd 0x14cc24a48678176 0x34453e899c9307) (w 0x27040c884e3019e 0x92068c297033e 0x2bc12f40258f5e 0x14a428c86c88f5f)) (q (w 0xa5c3d78a9c94d7 0x1ea421047af82de 0x251c3944abf87ba 0x6fc13047298436) (w 0x90414b8024837f 0x1ca601c8728804b 0x1984153823d0c75 0x30633180c103a2)))))) (q (q (q (q (q (w 0x19862db847d1369 0x13c00e801b123d 0xc041a3834100f2 0x198e17d83548037) (w 0x1f6c0f643b7876e 0x167c13947db8ebe 0x29d41828008928f 0x62400443058fce)) (q (w 0x247c23c8a569583 0xc04275816f0932 0x22ce4598766923f 0x86c2c484ed0e99) (w 0xae43064ac38426 0x12c3a64ac58bd2 0xbec40a87c6958f 0x283a3e3c965136a))) (q (q (w 0x86c3a648159472 0x61c0c2888a9593 0x21aa565c27104e6 0x161a435c2410532) (w 0xa5c54f4acd89da 0x17042ed85f8953f 0x176c215840c8bf3 0x10ec29185fa881b)) (q (w 0x10ae2fc85150f86 0x145631f86f7130d 0x189c291c5cd0ec5 0x2b3e29485fa930f) (w 0x26862e085f91342 0x37c13689ff1115 0xebc1f882f9007a 0x8e4326840b0dba)))) (q (q (q (w 0x17416486b50ce2 0x15402b86450cae 0x4640f281e903ce 0x19e436c810f0226) (w 0x1cec3a387410c96 0x7c421f809d0b82 0x8840f8821b1342 0x1454351811f05d2)) (q (w 0x10fc04e82a10c7e 0x7c614887548233 0x1964228835b0699 0x16742d0838d0db2) (w 0x17ec36e87410e86 0x29aa1a6c43f013a 0x2244471840b0ce6 0x1d0433c86d90e36))) (q (q (w 0x19021adc5c10e8e 0x14a428c835b0bf2 0xd361f7809d069a 0x44c19080550079) (w 0x29ac33c88ad0ca6 0x112c36e86df0b26 0xd341c588b7105a 0x1bc37185150b82)) (q (w 0x1bdc233866701c2 0x10fc1f7809d0c7e 0x1bc16481fb03ea 0x119c14280b101c2) (w 0x199c37b811f0b9e 0x10fc1f7863f0a2a 0xa4414a81f1013a 0xa8415e8119051a))))) (q (q (q (q (w 0x10ec567406f8486 0x1be317806e8233 0x84c10d8ac70101 0x291c0b689da8643) (w 0xd361208297153a 0x1d6a1adc2950921 0xe9c18982eb0682 0x28dc058838b0792)) (q (w 0xa143b183ff063a 0x9041d18297069a 0x1c5a1a0c7670b9e 0x1454233845100d6) (w 0x43c45b80fd07de 0x19e436c86fb0226 0x10fc3a387410e8a 0x1d5c2e0809d1352))) (q (q (w 0xfc62828480875f 0x1d5c16182c1075d 0x202037c62f00de 0xe0c02c803f026e) (w 0xd543b48a9d107a 0x197201fc2971186 0x17bc3ac4059801a 0xae44f643838bc6)) (q (w 0x1daa205c633075f 0x102c3b5443b80de 0xae4217813a8817 0x90c205876b0c66) (w 0x102e03782bd0746 0x114c3b583af06a9 0x18a430f854b0c42 0x102c3ab43af8b9a)))) (q (q (q (w 0xe0e3b4806f0706 0x274205c433021d 0x88c3af86a30cea 0x10be15e89bd01ee) (w 0xe0e3ab83830876 0x1246319856f0c3d 0x233a01fc241007d 0x297c33b83890db2)) (q (w 0x544479877d0b7a 0x9540cd8005027a 0x9041d182850516 0x11ca2b7c09d0846) (w 0x1df40bdc15902f6 0x2a8c33286670cea 0xfc3a6856f0162 0x18244018423013a))) (q (q (w 0x184229854b132e 0x188430f876700ce 0x1da431988011426 0x178c2e680db0eaa) (w 0x209c0588aa28adf 0x11243d645a18482 0x5840d646418c42 0x23b455b465389aa)) (q (w 0x2742198aa3021e 0x19d433485a10e9a 0x88c3af86a30d4a 0xafc160856f0eaa) (w 0x1d8c21d8383057a 0x2ec3aa438387de 0x1d3c40087528adf 0x112404e83c68b43))))))))) (q (q (q (q (q (q (q (q (w 0xaf43198621078f 0x1da42f183e50716 0x168615e83c10b42 0x1d5c15c88bd1459) (w 0x1d543b482bf0c66 0xe8c2b785a10b5e 0xe822d0c5e3057a 0x1c0a885bd082e)) (q (w 0x1884498819b0ce3 0x1da414b86331002 0x9042e782850516 0x188451b83c68d6b) (w 0xe2c1e086331002 0x1da42e785e307ca 0xe8c2d086b50162 0xf1e2f183c1057a))) (q (q (w 0x2a8c2d0c88d0815 0x26f407b874f813a 0x15bc3aa82bf0eae 0x50a2b7c3e5057a) (w 0xa8c152858d02b2 0x102c46788ed0efa 0x1d5c160809d0866 0xa5c0bb874d085e)) (q (w 0xe2c05882850516 0x19d435082410b9e 0x1a9433486a30dae 0x15bc1f282230ebe) (w 0x19a455182bd078e 0xf1c111875f0d4a 0x105c2de42a387ca 0xe0c151843a854b)))) (q (q (q (w 0xe0e38b84508547 0x158c232853f1191 0x10be26387c4878f 0x97412d808b14f9) (w 0xd3424886ca84bb 0x38221dc5cf107a 0x114432e84090b42 0xfbc04e87ad0916)) (q (w 0x7ac46844918866 0xea432e832708e6 0x1b5c07081130efa 0x1bfc37b864b0cf2) (w 0x10ec3b484910dea 0x97c32280210de6 0x291c005816d00ce 0x178c3b188c51186))) (q (q (w 0x2740bb82850162 0x173c14181891292 0x9043a688250ece 0x26ba010c43307de) (w 0x190431086f50892 0x189c27b8558864f 0x1dbc23384490ffa 0x197221dc4330f5a)) (q (w 0xea4189801100a6 0x1b5c45680e10226 0x1bdc34e864b0cf2 0x1da421d86f50dfe) (w 0x842e283270c66 0x1d9c1f78433026e 0x1d3404e88251292 0xa1405885e301b6))))) (q (q (q (q (w 0xb0c008c5cf0482 0x97415c87570582 0xa3415e8241050a 0x7c42e782dd05b6) (w 0x1bc15182950ed6 0x25ac01a83828043 0x201c29b873e806b 0x1b410d865c80df)) (q (w 0x44c0348ab680db 0x192c33c8aa3021e 0x27432580e7013a 0xa8e04e810e84bb) (w 0x2aba16dc63f0ed5 0x9ba16ec1190bf2 0x1e542fb41f383e6 0xc9e167828284df))) (q (q (w 0x1cda1c1c62d1409 0x12c1a2443b899e 0x158e2e488668923 0x2afa2b7c8cd0ec5) (w 0x16122c6c39b08a6 0xb5c22c45a1870e 0x1b2e02a8aca8c7f 0x22da2c6c31b0b19)) (q (w 0x1d5c36b82b91376 0x2a8c2c882370cce 0xf9405d85c90d22 0x27401087550ec6) (w 0xce418d43e58bc6 0x297c45b433987ba 0x18942ab861e8d23 0x2aaa379c5cf00ca)))) (q (q (q (w 0x843b582db0d46 0x40c16c46ff813a 0x108431082af0c1e 0x29341cd84530aa2) (w 0x17343058803132e 0x1d5c11b8aca8207 0xea41d780150e2f 0x1e1433a86d70226)) (q (w 0xb407386650cce 0xb7c17182130102 0x4dc1f7809d0042 0x178c2f9843301b6) (w 0x1cde03385c70dfe 0x118400683af0e2d 0x19a437d811301ce 0x1a9435487850cea))) (q (q (w 0x19c39b86a10d46 0x8430f855100ca 0x17cc21983ef013a 0x171c2e686ff0bc6) (w 0xae416c43af8eaa 0xebc30d85850406 0x1114304836506de 0x11242298457132e)) (q (w 0x178c1f281030746 0x100c54143af8dfe 0xae416c81311586 0x154431080db0746) (w 0x173437f85e30c3a 0x1a415c87168e6f 0x19a408980e7001a 0x1a8c35287850cea)))))) (q (q (q (q (q (w 0xd9439b82df0d42 0x27401089ed0a6a 0xf94081843307de 0x1d542e386ff0bc6) (w 0x182238bc767075e 0x1bfc39bc5e30572 0x140118a8e8ea7 0xc6c19d832100b6)) (q (w 0x34c3a683dd07ae 0x15ac2b380030436 0x207c16987530c0a 0x188408180db026e) (w 0xe6c2f1861d0aa2 0xebc481871706aa 0x1bfc1f285cd0ece 0x256c33b40038426))) (q (q (w 0x6140b282f50efa 0x171c04e82711596 0x61425540d3846e 0x1a5433a867d0efa) (w 0x88423580d30d26 0x143c2988765042e 0xc4418d83370b12 0x4c41ee833907ae)) (q (w 0x84c001875705b2 0x10cc1f7809d0042 0x14fc31087550b8e 0xe6c2f1861d0aa2) (w 0xebc481871706aa 0x1bfc1f285cd0ece 0x16442d288ce8007 0x39c00680691596)))) (q (q (q (w 0x19d436b86690226 0x1a8435186a50f0a 0x1d9c2e3800305be 0x10cc1f7809d0042) (w 0x21ec3a640038eaa 0x22fc50f883d0eb6 0x1d944cb844506ca 0x15344c48a4b149a)) (q (w 0x178c1d181030006 0x27fa001c6ff07ca 0xf40ec818302b6 0x8e4358865b05f2) (w 0x1bc435986510c7a 0x1144034c6ef0dda 0x1dc400680b30812 0x39c43b84611212))) (q (q (w 0x102c08983a91546 0x19d436b86690df6 0x1a8435186a50d52 0x1da4318822905c6) (w 0x1d541f283c10006 0x10cc1f7809d0042 0x120447d40038dfe 0xabc3078007049a)) (q (w 0xe6c22984210c42 0x200c4a0852d132e 0x2b22069c5cf0c16 0xd4445f861b007e) (w 0x36c1d18453088a 0x178c3b480031426 0x1f0a0adc2130dfe 0x85c0f481e509f6))))) (q (q (q (q (w 0x3ec00a847103d3 0x24442c583a901fa 0x19d436b840b0226 0xb407386670cda) (w 0xd5c1b2836f0102 0x84c0338433013a 0x100c19b85888453 0xabe3ee83dd0672)) (q (w 0x162c1d4835f03d1 0x11a433a86d70226 0x23ec333866d01f2 0x2c413d8aa30e9e) (w 0xd54202839b055e 0xfbc04e83a30452 0x1d9c21980db026e 0x84c0698a1300ce))) (q (q (w 0x1d5c30e853f1206 0x1bfc2f18621059e 0x12aa0f4c0030b9e 0x16c18880231326) (w 0x1d6c0258321068a 0x233c4ec82eb0b2e 0x97436f87150752 0x86c10b846b0e9a)) (q (w 0x15ac2b38a5f0eca 0x14fc0f485350a62 0xe8c109815b0c3a 0x36c09b83ef013a) (w 0x1d9c2e782650866 0x1da40698a130782 0x16e37f85e30006 0x3043ab82cf1379)))) (q (q (q (w 0x3dc08b8089002a 0x44c2c583a91546 0x19d436b86690816 0x1a8435186a50d36) (w 0x284c033805b05be 0xfbc04e80210782 0x99437f85e30866 0x16202dc7690006)) (q (w 0x39c08988730172 0x192c33c877b1546 0x85c11086df0db6 0x297c3b288b70436) (w 0xe8c40189410a1e 0x1bfc21983ef013a 0xb5c09986b480b3 0x45e1d1840f08b2))) (q (q (w 0x217414b87830901 0x10442de821b0e9a 0x1d5c11483550482 0x187416786250a7e) (w 0xfbc08b89030c42 0x1bfc2f180db026e 0x1d8c02c80030b9e 0x45e3b4876700b6)) (q (w 0x29943bd88730eb5 0x22dc312874d0db6 0x297c3b284130436 0x45c2878531132e) (w 0x1bfc219809d00b2 0x1d9c3b480030b9e 0x1d8c1d180db07fe 0xa9a02cc05b063a))))))) (q (q (q (q (q (q (w 0xb3c3ab80fd10fe 0x542c880b10d6a 0xea4551808906be 0x102c08988b70b16) (w 0x1a6c33a86d70cd2 0xb7c35086a30d4a 0xe8c02d876300b2 0x10cc1f7809d0042)) (q (w 0x16600186ff0bc6 0x1be4271892d08bd 0x276443d86d90e9a 0x1b043ad88f10eca) (w 0x16e2a684330746 0xbac06087270d21 0xea4551802f0112 0x19a420589110b16))) (q (q (w 0x1a9434d86750dae 0xb7c3a686a10d46 0x112402d8213107a 0x189430e875700ce) (w 0x15344c482d5059e 0xe8c3b480591002 0x10cc1f7809d0042 0x173c13286ff0bc6)) (q (w 0x2704118402f8006 0xdcc31284fd0102 0x1904058802d0892 0x1eb423380510482) (w 0x1bec0898aa301ce 0x1a9435486750cd2 0x156c31882e30d46 0x178c00185cf005e)))) (q (q (q (w 0x841d184330dfe 0x36c09b83ef013a 0x103c45f84448007 0x1774499402f8c36) (w 0x1663b480210b82 0x1d6c3b285250e0d 0x16e3a684ed09d2 0x2044d1813d0fc9)) (q (w 0x44c08d8051002a 0x1d8c33c8a470e36 0xe3c1c587470bea 0x1b742fd859d071a) (w 0x252402d85890a1e 0x1d340f8828d0482 0x14542248767026e 0x8435182e50426))) (q (q (w 0xb6c37b846706e6 0xa543b5862f013a 0x16e001843301b6 0x141c16780590ead) (w 0x18bc28a844900b6 0x9044a4809d0ed6 0xa543a681f1051a 0xfc22c40598006)) (q (w 0x187c099854b00ca 0x173c20982850c42 0xfe2ad82411292 0x16dc43c81550fc9) (w 0xf541e98a7d04fe 0x1d34201831b13e6 0xe14431405b8482 0x1b541898958822f))))) (q (q (q (q (w 0x13244ec8763146e 0x11ac08b875b00b6 0x14fc0f187830eca 0x20f4017861d1206) (w 0xae401f82d70c4a 0xe8c06d86090c0e 0x1d9c12089490b9e 0x2a84152402f8e9a)) (q (w 0x4ce2e786c70c42 0x105c4428aa10b79 0x2a7a0adc5cf08a6 0x1d3402d88fb0f02) (w 0x189416b82410b9e 0x1d6c264889480b7 0xffc3b1831d14ca 0x18940f1815b00b6))) (q (q (w 0x1d942358133059e 0x143c298852d132e 0x2741d180db005e 0x1d343b382411292) (w 0x11244298460805f 0x1da427e86310446 0xe8c02c85e3005e 0x173c14a828d0042)) (q (w 0xbe001843303e2 0x138c41e8a0b0b0d 0x33c1ff40598a9a 0x282c17589c90696) (w 0x12c27283a9138a 0x1ee4351875b0dae 0x1da4318822305ca 0x27044e8862500b2)))) (q (q (q (w 0x10cc0178191104a 0x27401083a301b6 0xa3412089490b9e 0xc14a874d03e2) (w 0x18cc16d400387de 0x114400a8068805f 0x44c43b83a90812 0xb9c2058089023a)) (q (w 0x1eb43b8843313c6 0x1da41f78aa301ce 0x1b5c33486fb005e 0x1a8c35286a90cea) (w 0x7c43aa82e30d42 0x166314809d0042 0x5dc17c815d08e5 0xa1c356863b0eae))) (q (q (w 0xf414b864f1442 0x16e12085cf0e9a 0x12940cd813d03b5 0x26f40bb820f0eae) (w 0x9042e7828b0c4e 0x1894118808080d3 0x1f142ae80690103 0x11c402d819f099e)) (q (w 0x1a84386869b0ece 0x14401686a70cfe 0x1a8c33a8113001a 0x1da4111837305c6) (w 0x12d42578344801b 0x2042e7828b0c4e 0xbac120800d1382 0x1024028875b06e6)))))) (q (q (q (q (q (w 0x21dc23383a901ee 0x47401684490226 0x102c2f180b10112 0x1eb43b8843305ce) (w 0x4dc37f8aa301ce 0x19a437d876907de 0x1aa433a86d7005e 0x36c17186a30d4a)) (q (w 0x164314809d0042 0x1d0422782dc801b 0xd041a686d90ec6 0xa34120894901b6) (w 0x10cc1f782950e9a 0x84c04e85150b82 0xa9c0f28112805f 0x1d1c2d2869b0cf2))) (q (q (w 0x26a42ee88890e76 0x15b40174051813a 0x1d5c16787c1104a 0xb94233837300a2) (w 0x1a8c37186f70892 0x1dac31a82db0a2a 0x1d34314809d0042 0x1640068241052a)) (q (w 0x7f2017c43307de 0x5dc29f801103a2 0x26f414186270eae 0x1a9c2f182410b9e) (w 0x382008c02105ca 0x146060845114c6 0xffc1a588130685 0x12c07d80510782)))) (q (q (q (w 0x4416786250eae 0x54175844906e6 0x3dc08d840900a6 0xea42c587ad08ce) (w 0x19a437d82a30226 0x1aa434d86750dae 0x1d6c35086a30d4a 0x1da41118a7f05ca)) (q (w 0xfbc219802f0c66 0x3414682950e9a 0xe8c06d805904ca 0xc314809d0042) (w 0x363dd82e28007 0x2482008c51b0f79 0x8609f81b102fe 0xfaa017c69d1175))) (q (q (w 0x275c30f84490a7e 0x178c50c4051857a 0x16e200892a80b3 0x11e42998a150b79) (w 0x28aa034c2450fce 0x247c3ad40818b62 0x258a044c3df07e6 0x2ec18980e50652)) (q (w 0x17343f887630eb6 0x275c3b3853f0b56 0xc3ae88b90b0e 0x1afc513409d86e6) (w 0x15a415b849d0612 0x20403486270416 0x168a034c2430a56 0x71c0bb806d0652))))) (q (q (q (q (w 0x278c072809b005a 0x172c3b187670176 0x112404e80690b9a 0x1d5c044823508c2) (w 0xaf416282bf0426 0x1bec55582e91272 0x1d1c3a286ab0c96 0x18bc21c85fb0e76)) (q (w 0xc3ae876909d2 0x17ea016c16f0eaa 0x1a8c3c780698872 0x18b4111808185d2) (w 0x61431e402d805a 0x2c407182750136 0x19a435f859f0f9e 0x1a9415d87850f1e))) (q (q (w 0x27c413086a10d46 0x20c05380890d8a 0x242dc85c7080a 0x125c3b38309144e) (w 0x18bc21c849d0fce 0x1da4274852b10fa 0x143c29085190a52 0x1dac3aa816f005a)) (q (w 0x2a02016c0030eba 0x25c08940898376 0xbc40ae81e70c7a 0x13b424284870eb6) (w 0x222c072409d898a 0x1214060c15d064a 0x132415a8019046a 0x1ef410b822107e6)))) (q (q (q (w 0x1c143a3864b0b7e 0x10e431785fb0e82 0xd52070c46b0a4a 0x114c2a584631516) (w 0x1da4310861f0892 0x13fc29e411b8b9a 0xdcc1bf858306ae 0x476224861308c6)) (q (w 0x1ea42408153056d 0x4744c383d70a96 0x17341fa85bd0236 0x1da43ae87630dce) (w 0x46e3ad82430bde 0x278c072809b00d9 0x38408d80bb07d2 0x36c24f846b013a))) (q (q (w 0x192c10987690006 0x1bec3a087050cf2 0x1b3415e86430e8a 0x85c110893900ba) (w 0xafc3ab85bf0f7a 0x17ec3a386ab1556 0x1d9429284390c5e 0x2763aa876b005a)) (q (w 0xfa43ad811d0add 0x189c224879b07e6 0x172c2a684e30c3e 0x1d5c2f7809d0ece) (w 0x17415e82bf0d9a 0x1aac37d89391556 0x1d141098221042e 0x10e42fd87bd0e8e)))))))) (q (q (q (q (q (q (q (w 0x14943aa87690c5e 0x1dac01687650b7e 0x38621c87bc813b 0x16fc292862d0446) (w 0x1dac0168765013a 0x1d843c889e4805b 0xfcc454409d8a42 0x4761b6853a8237)) (q (w 0xae43bb883d0b41 0x240c304861f08ae 0x110450789970a96 0x178c2e681030886) (w 0x116448141338c66 0x190c4018115141e 0x25c4af863d132e 0x19944f180950136))) (q (q (w 0x1d742f180510ac6 0x61c1f986330006 0xc4c19785a3030a 0x25da028c7630176) (w 0xdcc22f832b05da 0x158c2c286b90dea 0x1d5c44782bf0426 0x13dc2a586090572)) (q (w 0x108c2208a0f132e 0xcbc02885ad00b6 0x2ec2d18313030e 0xfcc09987630802) (w 0x1d943b3875b08d6 0x131427484e309da 0x1d743aa85e301b6 0x20f2028c6330006)))) (q (q (q (w 0x152c481858108ae 0x40c2208a0f132e 0x40e31985e30b9a 0x5bc02c852b141d) (w 0x181c55e805a80b3 0x20fc2a5859880b7 0x110c2208a0f132e 0x16e31985e300b6)) (q (w 0x1b422780f90c91 0x19b44f180e50136 0x8dc10b82730d2e 0x2ec2e4888f057e) (w 0x2784511406d87d2 0x16c18f806c822b 0x40c02c87570ec6 0x1d5406d80510572))) (q (q (w 0x1d743b48633022a 0x712028c5e30006 0x23dc3ab405982d2 0x143c1ee8ac50162) (w 0x15942118449057a 0x21dc2e3896b078e 0xc6c3b383f306f2 0x178c27584df0eb6)) (q (w 0x1d741ca84c50c62 0x44a02dc5cd0006 0x1b6136826b0d96 0x10a423084a901ba) (w 0x1ecc3e284490622 0x131405880b70672 0x193a06ec5c7072a 0x197401e82c7154a))))) (q (q (q (q (w 0x38c22e811300aa 0x2514139403d81be 0x12242c8815d01bf 0x25c1dd82eb090a) (w 0x37401e80950136 0x1d9c2e3846b0a8a 0x22943ad84e507ea 0x147c39a8a990aca)) (q (w 0xe542e6805b0eca 0x18c411180030eba 0x19d4350870d0f0a 0x1a9433486a30e06) (w 0x1aa437d86a70cfe 0x1a6202dc4c50ec2 0x1d5c15c8243037e 0x1d8c4f1888f012a))) (q (q (w 0x1a94334822300b6 0x150c0fe405b8ec2 0x18f4358818303aa 0x114416286ef0dda) (w 0x239c01a80310166 0x25ac11180e701c6 0xd52018c63107e6 0x16f438884750b1a)) (q (w 0x226c1838309122a 0x108c2148031012a 0x1d6c1f988770ee2 0x1a9c318875501b6) (w 0x1aa437d86a50cd2 0x1d741ca83c10ec2 0x2052018c5cd0006 0x5bc018876d0602)))) (q (q (q (w 0xc6001875d0bc6 0x12a4452842900d9 0x171c263846b0f8a 0x1ecc3fd83110ece) (w 0x1e1411180b1016e 0x1a8c33a86a10e1a 0x1d6c1fa851f072a 0x1a9c33f86310e6a)) (q (w 0xd6001875d0ec2 0x15943ba88a50079 0x88c2e384c708d6 0x19d4350870d0f0a) (w 0x147c35286690d46 0x1a9c33f86310e6a 0xc5c4b4403d8ec2 0x1b61fa85cd072a))) (q (q (w 0x37a01ac0350079 0x12140ae859112a2 0x25c1dd82eb0912 0x229401a80950136) (w 0x171c263846b0eea 0x1d6c1fa806d0ece 0xc43b2851f0e6a 0x1d7406d83950b9a)) (q (w 0x1c343c286310006 0x19fc35187030d42 0x1d5402d87610d4e 0x197415e81f28063) (w 0x7bc0e780530562 0x1d9428f87350fb6 0x90c130815702de 0x25404d87570572)))))) (q (q (q (q (q (w 0x278c4478773109a 0xc43b180bb07d2 0x18c411187550bc6 0x1a2c350869d0f0a) (w 0x19fc35286690d46 0xb402887610d4e 0xfcc1ed8956805b 0x1d32018c63106f2)) (q (w 0x1b1c1f8402d805a 0x286c068861f0f5e 0xaec4a485ef059e 0x173c0128241052e) (w 0xc3ae8769072a 0x18b42908080806b 0xd63b580350446 0x6dc01eca5704bd))) (q (q (w 0x8b414186c7069a 0xaec4a48a47059e 0x173c0128241052e 0x146001875d0ed2) (w 0xd4028855b0c69 0x27240db8874806b 0x11fc2c08a5704be 0x34c50786050a96)) (q (w 0x90414b85bd01a2 0x18408a83950b9e 0x1462f18a13045a 0x19843e388d71499) (w 0xe542f185bd1006 0x3f4217876680b7 0x283c3ea891112c2 0x1d9428f805b0846)))) (q (q (q (w 0xe5408d875b123e 0x18c411180030eba 0x1a9433486a30cea 0x1aa437d86a70cfe) (w 0x1f3a02dc7690ec2 0x97c08689c9019e 0x173c02d809512be 0x1d7401282b90eae)) (q (w 0x2524523805f0006 0x1d9a02dc241052e 0x1d94266806d945e 0xfd43ad87350062) (w 0x1d84353867f00b6 0x178c1ca85cf0c62 0xd402887690446 0xb43a680030eba))) (q (q (w 0x1d6c19987a28063 0x62408d8617138a 0x26d404a8259153a 0x173c4b283b91422) (w 0x943b48629072a 0x14612082971292 0x1d940b784790079 0x1441fa875b0e6a)) (q (w 0x90414b86030b7a 0x178c1ca85cf004a 0x1da431480030eba 0x19a433f86fb0c66) (w 0x1d8435286a70d52 0xd401886330ed2 0x28fa018c74d005a 0x289c4c140358322))))) (q (q (q (q (w 0x7842858a1a807b 0x35452b86fd1396 0x217415d82cb1442 0x36c2e78025052e) (w 0xc3ae874d005a 0x18fc48140518062 0x257c01fca0f007e 0x295c14b89cb0772)) (q (w 0x16e2f185cf10ba 0x200c51880351541 0x204220803e8103 0x272c2de805b0802) (w 0x217452b825f02de 0x90414b85e30b9e 0x16e02a83b0807f 0x1bec0f7876f0ee2))) (q (q (w 0x1aa40e981d70d16 0x1d841f487db0d46 0x1da4111851f0c62 0x5bc0418765007e) (w 0x295c12f81571392 0xa5c15c885d0eae 0x173c06d80250482 0xfe001875d0ec6)) (q (w 0x7bc0e981d700b5 0x20c3b2851f0fb6 0x97c0ab89c902de 0xae442e875714ae) (w 0x36c0128241052e 0x1a2c11180030eba 0x1dbc3b887610d46 0xfa43b086a90df6)))) (q (q (q (w 0xfc31486330ed2 0x1d34018876300a2 0x2aaa016c02d0b9e 0x18bc15f88990f22) (w 0xfe229869e8063 0x146162821705c1 0x2060a281490505 0x2ce0b784e90399)) (q (w 0xdea05bca751085 0x23fa068c241052e 0x36407840d3857e 0x7e00f89e881ab) (w 0x3b206cc21f0ca5 0x182a06ec0c30146 0xd4c29c40df8bd2 0x172c3a840e7869e))) (q (q (w 0xab410481de8207 0xa0c45186248237 0xa5c41041338b9e 0x173c193413f8482) (w 0x54e0f181548293 0x17ea0adc3850b0d 0x134446e417f8a42 0x61e27388448307)) (q (w 0x16ec1c4889f050d 0x7bc1af8488836f 0x11fc1db41bf8a4e 0x179450741c78b6e) (w 0x126a08ac13b022a 0x4ee18481731512 0x5fe21c862b02fd 0x76e1ce80c707b1))))))) (q (q (q (q (q (q (w 0x7860ac815f0761 0x243c08c85f90d89 0x7a623a886483cb 0x7ce02684e50391) (w 0x92c0c48aa9101d 0xfb42fe41fd8536 0x31444b8284841f 0x8a614c8241000e)) (q (w 0x8c628782eb0911 0x18f212ec0a31169 0x3e4154427585ea 0x96c2dc8a5484f7) (w 0x148439c428784c6 0xa8e12387d88517 0x200a152c4e71051 0x86c3de42ad8c66))) (q (q (w 0xfec3e842af8a4a 0xfdc1dc42b18602 0x62402c42db872a 0xb7602089be80b3) (w 0x21da173c3f90c45 0x232a178c631148a 0x127c27a43218072 0xc9e26d8766864b)) (q (w 0x13ba18dc49f0635 0x127c2784329893e 0xc7624f831c8657 0x1d9a197c4750ecd) (w 0x127c240433988f6 0xd0624f87808677 0x1d9a1a6c4ad0ecd 0x12cc3b3435f8962)))) (q (q (q (w 0xdbe2a6876686db 0x1d9a1bdc4b90ecd 0x12ec3b3438d897e 0xede25e8766875f) (w 0x6721dcc4c30ecd 0x127c2ac419d893e 0x66e24f819a878f 0x1d9a1e9c49f0f31)) (q (w 0x13743b343d789c2 0xf762e9876687b7 0x1d9a1f2c49f09e5 0x137c3b343eb89ca) (w 0xfc6271876687df 0x1d9a1ffc5d10ecd 0x12dc3b344038b96 0x6460c887668813))) (q (q (w 0x1d9a209c47d0ecd 0x154c3b3442f8a92 0x11762ab876688a3 0x1d9a231c54f0ecd) (w 0x6543b34317862e 0x62e0c58766832b 0x1d9a0c7c18f0ecd 0x1fec3b34197832e)) (q (w 0x11d6421876688e3 0x1d9a18ac3150ecd 0x23f43b3447b9202 0x1206470876688fb) (w 0x1d9a252c8ab0ecd 0x1c9c3b344a99312 0x12b643e87668957 0x1d9a257c98b0ecd))))) (q (q (q (q (w 0x1cfc3b344b191f2 0x12d646687668967 0x1ada25bc8510ecd 0x25cc3b344b9893e) (w 0x12f644987668977 0x1d9a25fc89d0ecd 0x293c3b344c39476 0x137650f876689b7)) (q (w 0x1d9a022c0450ecd 0x127c51b44df8f56 0x138e521876689c3 0x1d9a272c9610ecd) (w 0x29dc3b344ef90da 0x13ce402876689e3 0x1d9a27ac8f10ecd 0x2a343b344fb94e2))) (q (q (w 0x13fe4a1876689fb 0x1d9a283c8250ecd 0x127c550450b9382 0x146e3ce87668a2b) (w 0x1d9a037c06f0ecd 0x1bcc3b34035806a 0x7e24f801e8a67 0x1d9a081c1030ecd)) (q (w 0x7cc3b340b7816e 0x7a60f4876683e7 0x8a229ec49f1569 0xe142484229893e) (w 0xae406f449189da 0x127e100819881bf 0x150e1ca83ff0b79 0x151634e870d0bfd)))) (q (q (q (w 0x1922a4c0ad05b5 0x189416c454d831e 0x292409a881f0406 0x153e30f861d0b02) (w 0x6440368399096d 0xce4217850c896f 0xfd423843398bca 0x154e1b7861c88e3)) (q (w 0x2ae22abc3f701dd 0x12b22acc2990482 0xc5c0ed44ad8a62 0x2dc05384fc83b7) (w 0xe6453a83b28abb 0x159633280e48767 0x16f21c1c28f0705 0xdbc30f4569865e))) (q (q (w 0xcbc081456d8806 0x11e4004456f864e 0xda41b2834a8b17 0x1636124814886d3) (w 0x21822c8c0470399 0x6540aa459789d6 0x167627387f082ab 0x167e120829704bd)) (q (w 0x97a2d0c24d13f5 0x13b44d245a3815a 0x16ae0628a208b4b 0x16ca2e5c38109b9) (w 0xc5c1c645b38bca 0x14dc24045d187fe 0x174e29788288903 0x76a055c3fb0155)))))) (q (q (q (q (q (w 0x18c439a41db87f2 0x17d614889388bd3 0xc8201ec34f0079 0x18c43dc432189a2) (w 0x6ce26981b2869f 0x20a22fcc2950e51 0x97a2fec3db065e 0x2a1a2ffc157051a)) (q (w 0x107c2de460b82de 0x105c20c441d883a 0x107e06284da8833 0x66a26fc19109bd) (w 0x1e8406a460f828a 0x1acc36240d585b6 0x1b841aa461385ee 0x174e18085d30c47))) (q (q (w 0x16f22a9c4030aa5 0x2832315c24107ba 0xf7426f463f8a56 0x162430a858289bf) (w 0x85410e888a8b13 0xc840c181af02be 0x216a0d7c1810072 0xcbc0b783ef0f92)) (q (w 0x3ec07e83b0842b 0x190649a82e48643 0x90440446498bd2 0x154c25484588ca3) (w 0x20f42c880648ca7 0x196e29887368b23 0xafc06987870f11 0x31427940d3851e)))) (q (q (q (w 0xb1417044bb8976 0x24e411286430432 0x182e14e860a89e7 0x15640e4822b0339) (w 0xa74002804105ba 0x5741d8465d82de 0x199629385170cc3 0x217a333c18f1019)) (q (w 0x17ea336c2bf046e 0xa244e246778a4a 0x27441cc8205107a 0x137c1f784b7008a) (w 0x1161ee819100da 0x20e2102c4eb0fe1 0x2a9c0b144b787ee 0x28a20b1c0a105ea))) (q (q (w 0x7443e144df848e 0xfec07a467d83ae 0x5c3324691809a 0x5c60b88596802f) (w 0x165e209818b0ba1 0x174611082170c85 0x6da118c2310c0d 0xa6c02281890626)) (q (w 0x2943ae41b78b5a 0x1a4e20784588ccb 0x274a34ac7cb0eb5 0x24dc34bc46b0992) (w 0x78a356c313115a 0x32414082cd0a56 0x231c02c81ff107a 0xa6c125818902d2))))) (q (q (q (w 0x7fe05480d080b3 0x22166c4e905b9 0x124c2c442dd83fe 0x18942da861e8a57) (w 0x8b443c85710af6 0x15ee0e481c30b9e 0x4b420d8a210219 0x32c1ce8093131a)) (q (w 0x21ac3b1412d8536 0x4d418d88c0873b 0x215c0c6819100ca 0x267c02680471246) (w 0x1d8c065829b01e6 0x290449146b5873a 0x1d8c065829b04f2 0x2a40774279873a))) (q (q (w 0x2a63b1829b04f2 0x3ac3f78a6d0011 0x1ad42ea80cb01de 0x2a43b1829b04f2) (w 0xa6c3f782dc8153 0x3ae3b180cb0baa 0x3ac12680a30259 0x249a051c763073a)) (q (w 0xfe4051831b0322 0x1d8c06585d50152 0xe1441e852a8147 0x241a054c4910256) (w 0x3ae2e0862f1216 0x3be31e80a10ef9 0x4ae24880290255 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,487303126885849985665942617435662641807364),(1,696345),(6,4722789871818059006008),(7,89464347826477860678582277),(8,316950433269073894925905887280),(11,4021845121111553122322),(12,35062686146509020986548229),(13,574473397201542202150809305240),(15,4706006832039969056498352718389351),(16,3300651863962746489378189649695631449555795972),(18,117110606323881),(22,3758424089),(23,124828933210828237672472661),(24,563013729055604791),(26,1085476374129746022),(30,72846414752968926645887181),(31,1139531116678127770),(34,75566313294067970375753830),(40,1441222253261283375),(44,72846340952456540332515481),(45,3911115109376611991565),(46,213858098855952),(52,208915800236140),(54,75566313294082264026914918),(55,77380587633865029775368294),(56,1932084375537721352),(58,609131788111892360949530804372),(64,9076653869361651818659),(68,6789199049177825353860),(72,117661972979867),(78,68727060791352),(79,1032472521535549691716440498212),(81,100616656592982),(82,117108861247637),(84,328070753968831952319908137841704165425297),(85,990909029500002437),(89,8892362069009554022536),(91,1031441426146279526),(96,25577404960716179935447547257612881513630042030084),(102,828762948696793235),(104,100616656552069),(105,576517381112127529),(106,544758907138968248728580948104),(108,10920981453923043057702),(110,6789122482486937542792),(111,140754468700347),(112,4722929496601989152816),(115,131957302001883),(117,37782326460230226223333435),(119,8052819790400457317669872169271312),(129,1085495068713074790),(131,108863932801097),(138,1153060609002741948),(139,77380144848939819975647377),(140,1711438235534270541),(141,105016045428898),(142,1135039063399416029),(144,15975303740284385574934),(149,4888558426224462551504320770220165),(153,72845197051661987712671910),(155,1319064),(157,8707894644215913808005),(159,125906363687060),(161,124825206662251983023669283),(164,842274297670418598),(166,100067035119783),(169,579424249557356727023439216803),(170,68311061118291729234288742),(173,77380144857964063338397841),(177,7221379653189394876017876119396357),(184,1031448572972048517),(186,125355601207443),(188,16624242828372074685399044),(189,1860043274912604195),(191,25502392433),(193,732891635790277062173288349721),(195,9445872508951535886524),(197,92919941062758),(199,96218610196582),(200,100616656707686),(202,100616522457190),(203,100617059360870),(205,783718705347706983),(206,819750800901554279),(215,6003850765341599136528846695899159),(217,794796195016860868975484338217),(219,31242385402831909279505424689672949896028577521737),(223,107605466460576114031329316),(227,68614657812426118185689251),(237,9076766468696171503718),(240,3911115109377081909266),(242,14611532744613499404373),(244,1062975417483559014),(248,12214280217),(249,60755311598653848641806438),(254,6752301057431852834969),(255,100616656593029),(258,8449626716386238996644),(261,16040419490),(263,37783433336941039598608457),(266,69218825421180024411856998),(274,1441222253261168657),(276,9076622335366153789543),(280,7221171720673891239188346782392356),(282,68726725214288),(284,216057726263300),(295,9224480046622621261971),(302,6789226065828122878088),(311,38690238463189494440378424),(314,14647169704821623373842),(315,107599010140682712871411717),(317,11585104751532957909023),(320,855785096552431766),(323,70126147101307335890895012),(324,125905424130194),(325,111225898334040836526440489),(337,117108324352147),(338,8892393618949313044681),(341,11585104749883086422035),(342,139104396083420),(343,38690238436159649265156137),(344,8560320691627378376857),(345,9224227824150015852602),(346,107598678076772488548261924),(356,2324550991755692195856),(357,9076640358562769789097),(358,72846230069326266552754309),(365,990910129816936596),(371,64987179224166896868991112),(376,4169378540207487778864),(386,1062977070777835666),(391,77380587633862829611196548),(394,129208187142246),(395,118210990497894),(397,13423403111),(398,14362927207),(400,3911052049635980042244),(402,1080992017096704103),(403,132506789388390),(404,1080992018976014439),(405,1080992018975752295),(406,4381456082568430915963916080717860),(407,15369789542),(412,9335137998565373460582),(413,1053967672365301863),(414,70428046519326764671738004),(416,1053967672365326439),(422,128108339716198),(423,508953492036501552),(429,175930249388057),(431,131406874599526),(432,128452353245149422426816524),(433,574473094970082794893887996036),(435,9445818464106941358256),(436,8560284664479895593096),(438,124807925784678),(439,16175194214),(443,12987084350772141006925),(445,9076870068534930620518),(449,11806479219254102515753),(454,9076843043636752203878),(456,12618104421207048380486),(457,103367511405016790553763859),(463,1126035161941237907),(466,139100771778724),(468,12544200349672429617172),(471,9076870068534930358374),(472,3911115109376611991556),(473,1044961022195704019),(475,1071984267951915110),(476,9076870065234516426854),(481,103367511432038939215175750),(483,1080995317913337959),(485,38688873246476760718434335),(489,100067035111527),(490,999917878962077846),(491,132506789159014),(493,128108474212454),(494,16577388646),(498,1049464070926041191),(501,128106594902118),(503,128108473950310),(504,132506788896870),(511,16577650790),(513,2023526),(516,135803042062438),(517,156136355610644),(518,15827869416879370706970),(521,15235047526),(524,1108009768114151602),(526,1108009767845380251),(527,57430765657756865496383590),(530,12987084340326981894229),(531,14020088509748583260176),(533,940873120095257605779008765968),(534,1711438235534524507),(535,132507192090726),(538,8560118005452407636007),(541,13134590743870721138729),(542,102762974766780527046967373),(552,16040943718),(558,16040452198),(561,132507191599206),(566,13134604256868827963433),(568,7933059333877948137574),(569,15237474508083852247075),(570,1031441426146426982),(573,8892402610752518905958),(574,1062975419631042662),(576,1139536613565079654),(580,13134568226422339960868),(581,1585329197416095817),(583,63144617663711068770126210985605128233),(584,8892235975917911220369),(591,819752450236145826),(593,4722875445158580133929),(594,132506520698982),(596,1153058959734857830),(597,1139543212245418086),(598,1139543212245155942),(599,9076883580983482564710),(600,1085496717242605670),(601,1062977070777794662),(602,8781695138458540515430),(603,8449577176790941769861),(604,94019519832167),(605,8449433037409784758374),(606,7933005282983690838118),(607,1085491768500732006),(608,990909029164671124),(609,129205905178726),(621,7010591510956178702438),(622,9445818463005819084902),(623,1126035161941205139),(624,14362271847),(625,6789226075723727503462),(626,9335160516012076843110),(631,972895729294188646),(632,609136625364764877852272533606),(633,14611262528631226163241),(634,633901773896662856316933963878),(637,1031432078150107238),(638,8449581680389965119590),(639,1031433178601300070),(643,855784546461098086),(645,824256599686299750),(648,107598678099292685909925924),(650,1067478471247413351),(653,71939646556238516089069670),(654,973128469445687188618243383332),(657,2023510),(665,9445858966262051373158),(670,125359560679527),(673,9224389968582357172326),(674,8376927351593282970459234346778646),(676,120960709206169),(678,761200156850913382),(679,77380476935391137415135464),(681,1153058959735373926),(683,64987621946024667106189460),(684,125906363555973),(686,1031443076219478118),(689,1022565072027804383796517068825),(690,15200513464291882614792),(692,9224480048271284650086),(694,1153058959735111782),(695,132506520436838),(701,72844569857852184573804680),(708,8892393620597372346544),(709,125909316288644),(710,102816686727334),(712,596757223422276479373527990425),(715,8560257634633377931366),(716,633898146676459638311309902024),(717,304564685535939171768556896278),(718,8892362092101781495972),(719,100616656683156),(720,9076626847212990832787),(721,959367887646392473),(722,72845197051658138817953945),(723,127243944051482240049889330),(724,140753462083774),(725,842274297670213779),(729,9335183030712350187668),(741,9445818463005617758310),(744,26575511582),(745,626467786025566783977530400916),(756,202317723639881),(762,1441222253193977881),(764,454903698699919385),(765,1711438235534458972),(766,1062975420436652134),(767,97866467450917),(773,125905424031891),(775,783718705347731559),(777,32039855012065095822385156),(785,9335106460721517985940),(786,12819292304),(789,1126024165750923366),(795,213857293451268),(796,213862125879372),(797,216056316706820),(798,218255339962372),(799,72846340952480183121256612),(800,202868485767216),(801,217706389553168),(802,224853215133712),(803,3514709),(804,4722875445157774737456),(805,3547417),(808,101167351980185),(809,9445858998151915683942),(810,128451984121095870547787811),(811,215507366297616),(812,128452869835063674763231274),(813,1153060609002873019),(814,72846340952448842677133415),(815,124826092376219787239112763),(816,32040260867456312847515652),(817,1053962173867958469),(818,89070710726740),(819,72846340749790159054110822),(820,3449113),(821,97867877523589),(822,4722758328476578013209),(823,10330505474839224197140),(824,619044376808808180898703138979),(825,3350811),(826,3416349),(827,1711438235534401628),(828,3547421),(829,3481929),(830,3320756239277878394896),(831,3481969),(832,31133566489239492302782484),(833,2353026940205645760928668862193700),(834,3449129),(835,3186987),(836,3219755),(837,3416365),(838,3547437),(839,3514711),(840,64382716314351885700243604),(841,122610379309214),(842,119307279974472),(843,13134545706773861965860),(844,139100771778708),(845,3383611),(846,3383639),(847,1139532766214004890),(853,3547457),(854,2393579379407613862448666138411030),(856,216061149134924),(857,3252549),(861,3449161),(862,56628808704041),(865,1022575349041176431039385059378),(868,224307486343244),(875,3416405),(876,3449173),(880,1139531116543770772),(883,14160674900),(885,1067470223769706644),(893,3514721),(894,102816619511962),(897,3416421),(898,3449189),(902,3383655),(904,9224480051571094864050),(908,117659959255191),(909,156139039965204),(912,9224480046622017118371),(914,3023205),(919,2596457951153826611652997247811634),(920,70126147164364328548991108),(921,70125113957525223174881425),(923,140754468831419),(926,1153060608667246805),(932,12101573059248231096345),(944,21475762232),(950,1031445275377049801),(951,1585337443686219863),(952,1585337445162614861),(954,108203030288100962167349295),(955,105015844192401),(956,97020577083078641820778516),(957,3481957),(958,85837127659285903025799184),(959,38689463402663435340906504),(962,3383607),(964,1441222253663944745),(965,32644797613785568709779494),(966,9335106469518751998149),(967,3416445),(968,3121473),(969,11843296141262671347748),(971,72846340749786860318040209),(973,1585337445967970392),(975,1711438235534573653),(978,9224480046622621474994),(979,230906032226352),(982,1585337443887546453),(984,3121521),(986,228707008970800),(987,38690238463189493501100120),(990,38690238436163497555853360),(991,609131183648982553635815882898),(993,3911115109377417396240),(994,7464243680950011142627150233206814),(996,1031434826929193113),(997,119310501748822),(998,12416393256),(999,7859114700806403817619),(1001,119310501748820),(1003,103366442295443),(1007,990912329042010260),(1008,125906699354275),(1009,12617851033),(1011,129757943210147),(1012,12819243169),(1013,102766479715710725295472660),(1014,255046176864330879080394727460),(1015,9076626847213192241302),(1016,8560320698775009566884),(1017,13208332683068834390054),(1018,126035128867282862048190532),(1019,9224214307853038731327),(1020,14020102025499227619429),(1022,4169441591702319382558),(1023,1441184320110125104),(1027,1153060609606656197),(1029,1139543212245663913),(1031,824256599686324368),(1032,8560118009301034098824),(1033,128107467563177),(1035,1022438076189417620),(1036,9076640358562769813654),(1037,846779546229489727),(1038,105015911235728),(1039,12819325072),(1041,1414197357163503642),(1045,70124745022643749386526856),(1047,4722929492202868949040),(1048,38690238436154699248230448),(1049,103367511432038939215175702),(1050,13577380161132188991505),(1051,25993897523213369436422148),(1052,8449581680390569140357),(1053,1085496718383685828),(1054,132503030800542),(1056,8560320698775009304709),(1059,97318457319579),(1060,122607426191521),(1061,1085493419445952713),(1062,38688873106853075561398280),(1063,316950433269051353835608924208),(1066,747653619948109896),(1067,7932928714643804045465),(1068,1351139264590807057),(1072,8560320698774203957381),(1076,12544673229832528240660),(1077,118210252169369),(1079,1932159147697733720),(1080,1531279404348022804),(1081,13134568225872584286281),(1082,968375087236694163),(1084,4990069505214586489921098472521864),(1088,13134604257418516668457),(1089,128655344148651),(1091,316950433269073898775002087472),(1095,391845606865633305),(1100,1711438235534524475),(1104,70125113957525223174881433),(1105,8892235968219517862033),(1106,1657386792527921169),(1107,9224389968582155886770),(1110,103367511405016791560798230),(1111,103370499912665271219429398),(1112,126035239624308497970798660),(1113,8892326057257448579174),(1123,8449410519962276364451),(1128,4169450606598424174640),(1129,19275996696640531701791573239889805380),(1130,609131183648982553635815882901),(1132,107598678076773038304280617),(1133,33853834064321745101848592),(1135,1139539913710731452),(1138,732891939054749633958316810245),(1140,846769099929485460),(1141,107598678076773038303813667),(1143,89464347826474012052168712),(1145,596758434008537276407709204612),(1146,1062975419295498403),(1153,1153056760712224990),(1154,990909029164441747),(1155,14020102025498824712251),(1156,12987084339227268472855),(1158,4722929482856751865924),(1159,1711438235534524523),(1160,1279072875667775508),(1161,12013682820),(1162,1466500),(1163,4169450606597618778160),(1164,1076460377775333538),(1165,1603350193733673001),(1166,1022435876964696212),(1169,12282388612),(1170,4381530368342878032642343640907921),(1172,10330573028833634754565),(1175,583965419880148166957744174295112107884569),(1181,115154685855335948302827570),(1182,7859258841836089974932),(1183,5132068668962636007108238560764052),(1184,1153060609002873052),(1187,63144617663711069323528533196891676694),(1188,828762948696924329),(1189,38689426536200734580801577),(1190,8375812720143709257879),(1191,9224480046622353039538),(1193,111225898279995991730724912),(1194,1657386792661884969),(1197,1042378157802076468892043608100),(1198,959382182840967301),(1199,1139531116745236628),(1203,1026942225304035460),(1206,31133566520765789206003734),(1207,196271416000560),(1208,8560176560494236450949),(1210,89464680079544767983435812),(1212,115154538146259426014183446),(1213,1004420376862843026),(1214,238052857806896),(1215,6789194545579271716903),(1216,1031449121452834983),(1218,860287595661549730),(1223,72846488526425624830746772),(1224,7969822189595405746312),(1226,25390246441303525124358148),(1227,139104396091610),(1228,139104127590618),(1229,563017031416004696),(1230,8560118005452542083217),(1235,108203214796077944535818278),(1237,107598678099293235598630948),(1238,13134644792563942072356),(1240,106692057435979169445617686),(1241,99136086636479395714875460),(1243,1067478470241067140),(1244,115154464449362821177180196),(1249,8560118009301034123397),(1250,72544109294885952004866212),(1251,68916741670855888258367620),(1252,11342749842),(1253,959382731456061588),(1254,4169432590549841854512),(1255,59546385810566066260443269),(1256,9076626847213796245663),(1258,12987084339227268816913),(1262,132507057823962),(1263,9445872513899741094076),(1266,1711436585461710940),(1267,8449581680390569533588),(1269,8449599694786998206597),(1271,4722929492202399137840),(1274,767558489734897463723427012627),(1275,9076798001594171441305),(1276,103366375186580),(1278,100616321048724),(1280,117112149655684),(1281,125908377297061),(1283,12987084350772409466897),(1284,881448370989410184924271812644),(1285,8560230603689764896913),(1287,139103926198485),(1291,77380587593335931865243849),(1293,124258908332215),(1294,72845197051654290124554376),(1296,102816686727318),(1298,9224480048271284650147),(1299,1053968221517553861),(1304,8117526774615044055188),(1305,1108014716319056050),(1306,905319193217540233),(1308,1139539913710534820),(1310,16107184253),(1316,9445818464107210014865),(1318,140753462059223),(1320,130856582308030),(1321,2056396),(1323,14295515285),(1324,8560226109437932511365),(1325,7969952816526265753753),(1326,10872889493),(1328,828760198978150533),(1330,8892303531561723437201),(1331,1585337443887538261),(1332,9224444023324234522794),(1333,224308761567322),(1334,972878135094829192),(1335,14227808343),(1337,972894629782691993),(1338,15369281682),(1340,109958210052137),(1341,12214280233),(1342,11074158632),(1343,508957341333921854),(1346,968366839691419799),(1347,101166076862611),(1352,92366024007753),(1353,846777896962113689),(1354,175930450886673),(1355,1139536612356980889),(1356,13577380161132323209317),(1357,12215189561),(1359,8892235967669762031774),(1365,175930249560120),(1366,563009332753924144),(1368,12616794136),(1369,534852968530387177594783252633),(1373,108312969625746),(1376,824251651749724292),(1378,139104060407995),(1382,77380144857950869198864553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2487347,get4 s2487347 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2487347 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c0b4899d101d 0x1c9454c412d8536 0x25fa13cc51f1356 0xb76196868102ae) (w 0x1d2196c2990ca1 0xee203ac2990482 0x9c07a439d8632 0x7fe0ff874c8a57)) (q (w 0xca428f84350f15 0x10d63ad855b0eca 0x17560c486650b3d 0x1b94175867b1365) (w 0x28cc28181b70936 0x138418988830bd6 0x173c25d8479118e 0x204c083858d0386))) (q (q (w 0x203c023829b0392 0x54a0dbc0a30782 0xca20a9c4130986 0x54c2ad875b036e) (w 0x203c02381c91026 0x25242c680a30782 0x1f4c53941b78536 0x17542d08009036e)) (q (w 0x248c14d85cf0eba 0x16ac5608148836f 0x2225dc9230536 0x97a261c29b150e) (w 0xf841d645d58536 0xbac24287090c8e 0x175404a80e90686 0x130c3f781fd00fe)))) (q (q (q (w 0x11ac26385c3086a 0x173c14d84830a3e 0xe2c491880f008e 0x28c1e0831d036e) (w 0x140c18588f481d3 0x231c275888306a2 0x248c0c481fd025a 0x1d9425d81b70746)) (q (w 0x22074c4c301d2 0x7cc2d0831902a6 0x252425d80e90322 0xf0414d81ff1246) (w 0x3a63a685cf0146 0x150402d412d94fa 0x269c0f781bf0ede 0x11cc34587030df6))) (q (q (w 0x1a8435186a90e1a 0x29b41ef863105ca 0x55c111851f098e 0x173c2d081770106) (w 0x1d9202dc3c109c2 0x64415e805b02de 0x4b406285a1050a 0xa6c051880f008e)) (q (w 0x1d343ab80e90b9e 0x16ac53e405b8482 0x1d3414d80e900b6 0x1dac2c787f880b7) (w 0x188431983c90c52 0x166c2a284490e76 0x13842e7810712da 0x132418983c1063a))))) (q (q (q (q (w 0x20e3f987130d1e 0x1d6c04182cd0ec9 0x644116831d0256 0x203c05880c902ee) (w 0x17bc0a482cf0976 0xa6c1248a210596 0x1da42e780a30782 0x31414481cc8107)) (q (w 0x203c1428047045a 0x3a627485cf0536 0xff424c802701e1 0x9f442082890082) (w 0xa6c2dc824d1246 0x2ca095c0a30782 0x4ac4078047045a 0x15ea059c4e90536))) (q (q (w 0x168414480090082 0x13a402c85cf0536 0x16e40b8892280b3 0x3a402f80a88257) (w 0x13a414d812b101e 0x1640598059031a 0x270c064883c80b3 0x203c31289230502)) (q (w 0x21e2054c29b0f2e 0x1da4407804714fa 0xa6c2e785a100b6 0xd02059c2410e9a) (w 0x178c08685bd06a6 0x2415d80c50f9e 0x34401289cb0b3e 0xa6c32885cf014a)))) (q (q (q (w 0xe4c00b40a58482 0xff416e878b0d2e 0x19405280470eba 0x1a3c1c88651107a) (w 0x1fcc38787130e06 0x2cc0bb818d0312 0xa6c18f81070626 0xc7402c876509c2)) (q (w 0x1da404180a30782 0xa1200bc74d00b6 0x124406289b70b12 0x19453e816d070a) (w 0x90454f80a5107a 0x1642e7829b0ca2 0x20c05183c1063a 0x13b40548189031a))) (q (q (w 0x16c3b480170eb6 0xfc405440178e9a 0x16c3b480170322 0x4cc18c40178e9a) (w 0x71453e8875006a 0x90414b89d1107a 0x1da41f883dd0322 0xa44e740358e9a)) (q (w 0x16e269891680b3 0x178c02287650a3e 0x141c15e82970446 0x1d2c001875d0482) (w 0x64414b81490576 0xc3ae80250482 0xfac39940838e96 0xa5c0c880830eb6)))))) (q (q (q (q (q (w 0x20e12085070c4a 0x198c30a85390e79 0x28c448283b705f6 0x96404784e5141e) (w 0x1d341f589c514fa 0x28c02d875a8147 0x178c02287650a3e 0xaf404182130576)) (q (w 0x141c01289490292 0x1d7412082970a16 0xf7401a855b0006 0x5c3a5874d0322) (w 0x13344e68764806b 0x173c14182bd006a 0x116120874d052e 0x235452b83951449))) (q (q (w 0xaec2f18045027e 0x9042e782130292 0x1d743a68025052e 0x11600b874b0006) (w 0x6240da8a570b3d 0x11441e876880b7 0x90414b805b13a2 0x1d34001875d0b9e)) (q (w 0x2712022c0170e96 0x71a041c4eb02de 0xfc2de847f141e 0x295c08483f5072a) (w 0x173c4e880a711aa 0x28e2f182410292 0xbac244863112dd 0x29f443a831d068a)))) (q (q (q (w 0x28c12f8157037a 0x20c3b2851f098e 0xaf415d807700fe 0xa0c0a4876900ca) (w 0x94099894913a2 0x173c120829700b6 0x1143ad80030eba 0x5c3a5874d0426)) (q (w 0x116430e4045806a 0xd4c282833d0c06 0x178c2de834106a2 0x96415d88750732) (w 0x70c0e5816f14fa 0x16344e880650096 0x942e78045006a 0x9044a480030eba))) (q (q (w 0x1d3400b874b052e 0x33c22c86268097 0x141408682a304fe 0x1a642de834106a6) (w 0xe6412085cf0bc6 0x23429e86fc80b7 0x16c15d8a211436 0x5bc53e82590732)) (q (w 0x1d740128297006a 0x1d3400b874b0006 0x34412f8009019a 0xc3ae818914ae) (w 0x5c3a582970482 0x10044e3405b8e9a 0x9640b688750732 0x1d74012816f14fa))))) (q (q (q (q (w 0x5c3a582970006 0x1de02d804b0e9a 0xca450789970559 0xfc2de847908fe) (w 0x42415d83950bc6 0x167c05388d514ae 0x27440258077038a 0xa5c012805b0b1a)) (q (w 0xc3ae85cf0482 0xd400b874b0e9a 0x15c1904025808a 0xd6089810f00aa) (w 0xfe1a583f50639 0x732022c5ed08b1 0x4d4349404b89d6 0x1de23c820480b7))) (q (q (w 0x255203fc3eb0b2d 0x92c51240838942 0x29609280648147 0x27d2053c5e30ad1) (w 0xdbc31340a98476 0x187c09a84588167 0x33653a82608193 0x12a068c5090771)) (q (w 0x1a42025c29d009a 0x9ca074c0ad053a 0x4bc22c410d858e 0x2bc1dd41258836) (w 0x10e4233412b8606 0x4be0128754825b 0x277a099c3f30e95 0x5a403b413f8bca)))) (q (q (q (w 0xf7423d839c8293 0x231a0a9c413032a 0xc64192819501a2 0x289c18083090012) (w 0xe5c53a84970936 0x16dc2d683950732 0x32448140d18482 0x101c23240c98a96)) (q (w 0xbcc000416988ce 0xeba000c46b05de 0x5c610581df040e 0x187a0c4c3e1074d) (w 0x6362a885870406 0x6464f287910705 0xd8c1a3807d0a55 0x1e3c247407d8692))) (q (q (w 0x65635086a30f0a 0x1162d480450c3d 0x189a0dac5e309e9 0x17ea0dbc5ef103e) (w 0x6f6290828b0f62 0x1e40e2c8110339 0xd9c1c38a0b00c2 0x104c00440798b0e)) (q (w 0x1e3c112842a838f 0x73637486e30d56 0x19c351878f0855 0x112413681b705c2) (w 0x1d5c0e683c3115a 0x5f41e5872f0bba 0x11a420181a3034a 0x170c2e483110206))))))) (q (q (q (q (q (q (w 0x1d8c1f086290716 0x13141b783b7062e 0x60426b875b02ee 0x1da4319876b0862) (w 0x22b20efc76509aa 0xf2c0ef81cd04d6 0x18a431983e10ed6 0x172418881a502fa)) (q (w 0xdbc1db83170ec6 0x13543b484d70eb6 0x6040bb84c50eca 0x68c0d282de839b) (w 0xf841e186e90d56 0x187c30e82bd0892 0x40c2d88403039a 0xc5c3b185c90622))) (q (q (w 0x13543b4836f076e 0x135c3ad8177098a 0x251a0e6c1810eca 0x1a8435187850f1e) (w 0x18a415e80b11556 0x10542a980b30f9e 0x24331876b081e 0x257448e8423141e)) (q (w 0x1d7433287d31462 0x100c25781a5039a 0x104c2dc85b70b62 0xc5c3b185c90206) (w 0x13543b4836f076e 0x135c3ad8177098a 0x21320e6c1810eca 0x1d2c31481df87d2)))) (q (q (q (w 0xfa42b1856483e7 0x7cc30f82bd0176 0x1d8c0e6874b0176 0x16c41db8311062e) (w 0x1da43ad810306de 0x5dc3b284d509ae 0x69c0d181a5098a 0xc120e6c1810806)) (q (w 0x29d413141f3873e 0x17ec136897883fb 0x6461f084310322 0x7b420e81d70565) (w 0x1a8c005868b122a 0xdf43fe82e102f2 0x22b42b0826d017a 0xf2c4be86e90e5a))) (q (q (w 0x68c0d081a502fa 0x172429f838d0622 0x1854318848310aa 0x7cc300850f080a) (w 0x114424083550c22 0x1314201832f075e 0x1da426c875b0c6a 0x5dc0c081cd0ade)) (q (w 0x15743ae8a6f02fb 0x13643ad848310aa 0x5dc0e6856f0ed2 0xf7c0be41f38302) (w 0x2ec072417d83e6 0x5f433487d30e96 0x7cc1ef82e90d4a 0x21540d381a3034a))))) (q (q (q (q (w 0x18c426c875b0906 0x6040e6856f0ed2 0x2ec0ef40e582ee 0x5f61fd855c8177) (w 0x24520efc0bb0e96 0x7ce20885bd02e6 0x7bc00a80130751 0xba40bc86a30d16)) (q (w 0x158422d80bd06fa 0x1ba439683c3115a 0x181c287897d0dbe 0x178c037835503e6) (w 0x1d742e4853f0342 0x3940ef8a6f0796 0x69c1d784510eb6 0x136442a81a50346))) (q (q (w 0xcbc1c683110906 0x1da43188403098a 0x5dc0c081cd0ade 0xc4429081908027) (w 0x18c40ef875d0b92 0x68c0d3838d0eb6 0x1da426c8855034a 0x5dc19784830ade)) (q (w 0x60426281cd0806 0xea40508178802b 0x158422d80bd06fa 0x1ba439683c3115a) (w 0x143c175897d0dbe 0x1dac009847d0932 0x1d7453783cb002a 0x68c0d2863103be)))) (q (q (q (w 0x14fc1c68311034e 0x1314201832f075e 0x136442a85c90eb6 0x120c0c0856f0ed2) (w 0x2532009c177039a 0x16dc1fa84711166 0x104c54940158826 0x1e340da40bd8b72)) (q (w 0xd2a072c4ab1282 0x6520bcc3850092 0x64621c8aab0c5e 0x280418c828900ed) (w 0x218203bc3950732 0x241a0cac17307b6 0xd0420c41a18c5e 0x69e10f8952834b))) (q (q (w 0x157a0dac6450da5 0x3d20e6c50f043e 0x97a045c0f30116 0xf1a0efc16f0486) (w 0xcc47741f38422 0x7fe14787fe8067 0x420bac175150d 0x2008c5bf044e)) (q (w 0x2641d5400185ea 0x9c4b34203871e 0x17ac0644027876a 0x7140e540c986a6) (w 0x2fe05f810c838b 0x1ac2067c0cf07b1 0xb0432b805703ae 0x21640f781ed0586)))))) (q (q (q (q (q (w 0x1aac34682df021b 0x2d404b80e2840b 0x7e002801e816b 0x1092105c29904b9) (w 0x177c36142118896 0x1fc0ed8008844b 0x92603381b68477 0x2892125c3fb14e5)) (q (w 0x13b40ad424d848a 0x10a448881dc84bb 0x184c343805d012e 0x50427c86af132a) (w 0x7b442c82f703f2 0x6fc24480d9034e 0x135428f85e911ca 0x1a2c33a800302c2))) (q (q (w 0x1a9434286a30e06 0x18c417486a70cfe 0x6f20fcc21f052a 0x210403b426386f2) (w 0x13fc1f7832f00da 0x11c045892480db 0x1de53a825e808f 0x9ae3fa86f70f59)) (q (w 0x279a136c09510e1 0xac2139c39507ea 0x9f605689e71406 0x3d407683cf12f5) (w 0xa140cb80a484ff 0x75c1d840a58506 0xa260cb83ae8503 0xa2e1cb85e70c55)))) (q (q (q (w 0xa5e3ad84d70ec9 0xa3414985a30e95 0x15c33e42938eaa 0x143214dc1ef03da) (w 0x13643b4414d829a 0xfa43cd42ad8eb6 0x5600a85428563 0xace23c816b0fe1)) (q (w 0x197a01fc03f0689 0x6d41bf42c18a2e 0x118c10683b6836b 0xb363f08a928597) (w 0x1d0412686d90fd5 0x170421f85fb14a6 0x143c17582fd012a 0x1f9c24c825f0eba))) (q (q (w 0x1d7216ec16b0566 0x16f453d839913de 0x148415d85ef0b56 0x131416682dd0012) (w 0x65448a85f30806 0x28f426a8765065e 0x38216ec769044e 0xbee2e082270a42)) (q (w 0xbec3ae87d309f9 0x1da426a876514ba 0xbee16e828d147a 0x1f9c3ae850f13dd) (w 0xb7414682fb0566 0x13543b28a3d044e 0x382113c4c50ed2 0x154c53d86290436))))) (q (q (q (q (w 0x143c4ee8a530832 0x100c26287e71096 0xdbc23d82450826 0x256c101827485bb) (w 0x3840d48a6f09e6 0x1d1c3a086ab0db2 0x1d8c3aa813d0bf6 0xe8c2628413096a)) (q (w 0x11ec53d843f0b82 0x22c43da41a986de 0x9d621f83a314de 0xb743b285250351) (w 0x6a631782270b82 0x18bc157c439055d 0x1d9417dc5bf05bb 0x6a43ae82b30526))) (q (q (w 0x91423d8103028a 0x89c1b784c50826 0x138c55d81788353 0x1d414c89fd018a) (w 0xbea149c4030482 0x9f417dc76514f6 0x29743e9875d0526 0xa4e26282270352)) (q (w 0x9d454d80c500e9 0x76c31482130ec6 0xbfc00485cb0b06 0xdbc201838106d6) (w 0x236a03ac2eb14ba 0x46422482498492 0x1d5c3a087ad08ce 0x243407586d90dee)))) (q (q (q (w 0x18a453783a71162 0xe8c1b7855b0806 0xe2c27b843f0b82 0xd5425887630192) (w 0x326175831f0806 0x143c2248a6f04d5 0x153c2a9862f0ec6 0xe8c1b78403149a)) (q (w 0x922135c5ed087e 0x17ec22485d906ba 0x1d043d684670f3e 0x3ac36c86f70eae) (w 0xe2c53783a71162 0x3ae21f85c10746 0x1d8c124c4530a35 0x1014135862901d6))) (q (q (w 0x100c17580750192 0x1d61b7855b063e 0xadc1888207076d 0x1a743ab83c30486) (w 0x19437a85930bba 0x185c22a87ad0f6e 0x10fc2e08449024a 0xc2064c6290bda)) (q (w 0x1d5c103c75514f6 0x2ce05981b70c4a 0x100c2628a6f0192 0x17b42e083a306de) (w 0x29ec00640c98ec6 0x29bc29982bd0892 0x12a42b685530c5e 0x17b412487630192)))))))) (q (q (q (q (q (q (q (w 0x10fc1d1836f098a 0x29bc2eb87b6801b 0x926224862f0ca6 0x1d8a135c49f06cd) (w 0xbc1db42498492 0x1eb42c981990dea 0x11644cd8063065a 0x1124124862914de)) (q (w 0x10fc2e083a306de 0xa64271402f8ec6 0x10c48a82070333 0x1bec23383730696) (w 0x18a444c8a6f0e8a 0x1d8c21f85c10746 0x3401781b70eae 0xa4c03a81790806))) (q (q (w 0xdbc262819f0352 0x9ac0814249844e 0x16a42d883550c4a 0xbc12485531206) (w 0x5e4006836f0806 0x13140cf81a900ea 0x22006c2270526 0xc5c0ed83470086)) (q (w 0x13140cf8075001a 0xa4c0d482270806 0x8d4287854e801b 0xe141c083550192) (w 0xc541a285b106e6 0xdbc20184c5097e 0x12a40c6806480eb 0x66424f41798806)))) (q (q (q (w 0x5e42d885b50206 0x20ba0bcc36f0b0e 0x17c02282bd0c5e 0x1374109850f02f2) (w 0x1161b784030b0e 0x47c0fa829b0591 0xb940f687ad0ede 0x6ac355868d0df6)) (q (w 0x1ef43a38745051e 0x47e21f85c10bf6 0x47c29284b30ec9 0x18a426282130aee) (w 0x7ec172411f80ce 0x11bc0ec82190cb2 0x1acc31e805d05f2 0xdfc2ec86d10d9a))) (q (q (w 0xd64050844f11b6 0xeac10187ad0ede 0x1aac36c86fb074e 0x1d1c3a087430e8a) (w 0x160c28785fb046a 0x156c2628067023e 0xe2c21f85c106de 0x9040cc411f8c52)) (q (w 0xbc0db8757040e 0xcc4022811f0192 0x100c262819f066e 0x6a4113836f063e) (w 0xf7c149843f0b82 0x47e00683f90f96 0x67c064802f0165 0x6a41b78403098a))))) (q (q (q (q (w 0x341fc82930b82 0x89c08f84bf0b62 0x18bc48680ea805f 0x12401780448167) (w 0x2cc1758075067e 0xf7c3e583f9023e 0x6a4149843f001a 0x67c113855b06de)) (q (w 0x3618f8403098a 0xbe2017c5c10341 0x1161d383ab0142 0x44c08880990201) (w 0x119c227837f00d6 0x1b6433c86f90f5a 0x19cc36780450dbe 0x46435986c90d62))) (q (q (w 0x10b40bf890f03ca 0x18bc21885c10716 0x3842ff81ec808b 0x18dc2e8851903aa) (w 0xbe435786b30c72 0x28422783590486 0x1eb4233876f012a 0x1bec1d383ab0406)) (q (w 0x1d043a2868d0db2 0xe2c31780450e8e 0x11615084310b82 0x1262e482370b4d) (w 0x5c48d800d11b1 0x1f4c2e087050a4a 0x1d9415d82cc801b 0xa6412085f3001a)))) (q (q (q (w 0x17041c580490eaa 0x363ab85dd0fa6 0x86c31881b305d1 0x1262cc857e802f) (w 0x120c3ad8297041d 0xaaa035c4310bba 0x1f0c31e81d7047e 0x68c0f640758c86)) (q (w 0x74c11e88eb0286 0x25c2050c16108de 0x264403e823b0a9a 0x13414e87cb097a) (w 0xc5c1ff83eb14ba 0x17da03ec76300fe 0xafc138407f9276 0xf61a8803c8167))) (q (q (w 0x3261d187d304f9 0x1bac2e98a330a75 0x17f45008a57122a 0xacc1978403032a) (w 0x13143b482ad099e 0x15ac2ba85a881d7 0x17c098804f007e 0xa8c2e7840301ae)) (q (w 0x167453a8173073e 0x103c2f68273054a 0xc041cb83bd082a 0x13a01fc2b314ae) (w 0x29641a288db00ce 0x14a41b9844b093a 0x119c230850f0a32 0x1aa43c786fb0bf6)))))) (q (q (q (q (q (w 0x67c1ad862f0d46 0xf7c2118a0f0ed6 0x279c3b1831d077a 0x2a4453c82730602) (w 0xcbc23c847714ae 0x1d2c262819f0b6e 0x2772027c0eb0ab6 0x29d201fc2a5007e)) (q (w 0xd5431f85eb09be 0x18ac4c240d7807a 0x35c2f68a51049a 0xdbc2528319072a) (w 0x29e406bc1030806 0x67c075804f007e 0xcbc06b403f898a 0x324262819f14f2))) (q (q (w 0xfe26280eb007e 0x143c29286090ed5 0x44c02a8320809f 0xb0c13d40d7821e) (w 0x40e1f186ac81d7 0x46614e83eb1141 0x1baa08fc52f14d1 0x20f41f2414394ae)) (q (w 0xce20bcc5850afe 0x179408f418d8a5a 0x45e1168116823f 0x199a057c0af0275) (w 0x5bc025413b87e2 0x65619781948097 0x93a0ccc22d04b9 0xa7410a41a18be2)))) (q (q (q (w 0x6a6274865c8347 0x40a066c5bb0199 0x10cc24541038b8a 0x69e26a81a68357) (w 0x2fa0d9c5c30879 0xf8410840bf8b92 0x2961ee80a4836f 0x2ca0eac5df0581)) (q (w 0x16cc49f40b3846e 0x27e1f6809e83b3 0x19b20a7c14f0ce1 0xa3c0c841db8522) (w 0x58e2e181628323 0x2ea0f2c4c704f1 0x18b400840bb8522 0x7ee2e188d28023))) (q (q (w 0x16120d7c4d1035d 0x20f456642078a96 0x18740f98620841f 0x6261c5818883e7) (w 0x8462f782cf0c4d 0x56a10ac3f90639 0x8c4370415b87ae 0x10bc02442198882)) (q (w 0x394298832700de 0x265c30340498bc6 0x15c176836080df 0x1c2072c527086e) (w 0x1c8201bc037043a 0xcbc31540718826 0x89e0f8874a843b 0x229a116c0030e95))))) (q (q (q (q (w 0xbbc0fd42318482 0x173c16a861e8477 0x926001875c847b 0xee2127c2450339) (w 0x100c22885eb029a 0x1d94269875a829b 0x17e43ad425d8ed2 0x7c415f802d0eca)) (q (w 0x130418189eb0482 0x914123800914ae 0x9043aa80030eba 0xc2135c2430eae) (w 0xc63aa876b0b7e 0x1da415f813314fd 0x18cc138c7550eb6 0x187c08d850c84eb))) (q (q (w 0x16e44cb81150a96 0x9c408dc5b50b5e 0xd54211824104ea 0x110c06d82450882) (w 0x1d5c001875d04d6 0x46c3b442718486 0x1d8c0ed86290c62 0x9c409583f50eaa)) (q (w 0x11041aa82410b76 0x110c12282470012 0x1d5c001875d04d6 0x13a408e411b8486) (w 0x50c22388e906a6 0xc240b9849b0932 0xaec12285bb0b72 0x2743b4411d8486)))) (q (q (q (w 0x1d7452b811c813b 0x91412380090006 0x47608d826b01b6 0x1d9204ec09d0ed5) (w 0x9040f8811d0062 0xc608d82430eae 0xec419085e10551 0x3961ba80e48237)) (q (w 0x189a08ec0b50761 0x28d20b9c36f0806 0xa642d0820b032e 0x76e2e78818832f) (w 0x16f430f854b0675 0x2aac11084268417 0x9ae352874105d2 0x161a138c5550479))) (q (q (w 0x1f8a13ac36f07e2 0x187a13cc5ef0576 0x9ee20185eb08a2 0x42090c0f90241) (w 0x1d343ae876b0862 0xaf417040118eca 0xdbc35585ef0c3e 0x1a0c3a387570806)) (q (w 0x5842928677109e 0x10c431787550436 0x1dac3b4875d0b86 0x2a6c3b280110e9a) (w 0x9f647583b08023 0xaba147c52501c1 0x1d943ae876b0b86 0x2a6c00886290e9a))))))) (q (q (q (q (q (q (w 0x170c317828e8023 0x1d743b2876b0436 0xa4e0088025051f 0x14fc1b781a70ed1) (w 0xadc43581248547 0x173c2f782cf0422 0x113420641258482 0x18f428e864501fe)) (q (w 0x151c38f871d0e46 0x135413b88a5034e 0x22043a1867f0e8a 0x1c1439d85c30142) (w 0x7b40e881d70e82 0x10c433b87470d1a 0x584292821b0c5e 0x1654457837a81ff))) (q (q (w 0x1d8c1ef800d08d2 0x3b417380f50162 0x11ec52e80090086 0x65c07f876907ae) (w 0xcb4092875700d6 0x73c39d869d0b9e 0x86c3a3868d03da 0x1c1444082a302c2)) (q (w 0x19fc29285c30e82 0x18bc21886770e86 0xa343ae874b0eca 0x943b582930022) (w 0x29ec147400d8022 0x1d8c0db80748023 0x15c2ee80a10586 0x21ac092875700aa)))) (q (q (q (w 0x1d1437d873b0d36 0x73c15e85c303de 0x149434681ed03ea 0x1d1c35582e502c2) (w 0x1c1448d82a30436 0x19dc3a1867f0e82 0x19c3b2862f0862 0x246c15e80a5026e)) (q (w 0x1d04355870505ca 0x10c431786770e8e 0x904146800d0eba 0x1d94008828f0436) (w 0x16f2006c74d0ed6 0x46234846b0806 0xadc1af841d0215 0x7b444081cf024a))) (q (q (w 0x1d1c3a0868d0e0a 0xb3c14184390cee 0x173c31785bf0bde 0x149410d82990482) (w 0xcb43b281750576 0x27f40ab829913f2 0x1d2c17d800d015a 0x1d8a006c74d0ed6)) (q (w 0x189c00a84490562 0x16fc14a82dc8087 0x1d343b5800d0eca 0x16f41a88340801b) (w 0x16f2035c3a1088a 0xd4c20880758682 0x1b8422c406b80d6 0x18740a982d71576))))) (q (q (q (q (w 0x173c2f1836f0c3e 0x3fe1a087a4814b 0x285a085c6330ed1 0x1602092c36f07ae) (w 0xf5c11e8a49045e 0x4c059413786de 0x8fc2f080ea8027 0x18ec358805d03ba)) (q (w 0xec327864d0d12 0x7dc27c80550282 0x7bc0df80d90abe 0x1a1433f885903da) (w 0x1a9c34d868b0e06 0x1dfc35086a30d4a 0x58410d82e9002e 0x5e28f84d50c62))) (q (q (w 0x13ba02ec4110741 0x19040d340b387f2 0x1874310853f057a 0x28d41b440d98436) (w 0x2cc22282d50656 0x1a4c207886b07f2 0x1d6c2e7832d01b2 0x1d2c2ad85e31536)) (q (w 0x1d74251800d002e 0x10ea0a0c7650c62 0x21ac05982bd12de 0x173c19680d908b2) (w 0x181c0738a9b0eb6 0x156c10d85e30282 0x128c00680170e96 0x5063b286310eba)))) (q (q (q (w 0x52c42b805d0b79 0x27e412d8a5d028a 0xdc202ec2410c06 0xa4011870910de) (w 0xd54504860114c2 0x139400880bd038e 0x17412083a10c56 0xb92011c5e30b9e)) (q (w 0x86c355868d021a 0x6cc288827c8053 0x1b7c38581630406 0x39c56287570052) (w 0xf841c58023080a 0x156c0b080b30ec6 0x10cc2e1851f09aa 0x1d9431884a30eb6))) (q (q (w 0x8e2f185cf00ba 0x21ac2248a670ec5 0x1bec17282bd0c4e 0x1c2c384853f0d56) (w 0x173c011843b03ca 0x1d742e181411536 0x18c40b0821b0bc6 0x5c3a5828d02ea)) (q (w 0x181a011c00d0eca 0x364349845901ce 0x18c42ad85e30eca 0xa437d816880bb) (w 0xde4083872d0e56 0x5843ad83190bd2 0x202014c51f0c62 0x198c0a3850d0c2a)))))) (q (q (q (q (q (w 0xefc3ef88170012 0x180c01483fb0156 0x155c3ab805d0c02 0x27f42e78241065a) (w 0x2b454d869913f2 0xa343a581750046 0x342f18765002e 0x15b402d861c802f)) (q (w 0xae4027402386de 0x86c35e86830eae 0xb2c16c402982c2 0x17241e180df0622) (w 0x1d543b1802307c2 0x1874224856d026a 0x13e20185e306de 0x13c22984b106a9))) (q (q (w 0x27c3ad83d7024a 0xb7c35086a30d3a 0xdbc2b6861d057a 0x178c3aa80290806) (w 0xa62e181610436 0xaf404a877905bd 0x1a4c035862113fa 0x10cc3b285c30046)) (q (w 0xa02027c2410b9e 0x7b410181b30142 0x1a8c34586d70e06 0x2416f800b0d42) (w 0xdbc2b68153057a 0xe2c2e181610436 0x814385400b8ec6 0x1014005888100b7)))) (q (q (q (w 0x181c3ab850f132e 0xf841c5804f01be 0x58410d85e30ec6 0x2e21987650b86) (w 0x1d6c0d684cb0165 0x1a8c352809f0d0a 0x215c15e817705be 0xa640ba800b10d6)) (q (w 0x10cc0148241065a 0x58410d875d0ed2 0x5c085874b0eca 0x2fc14d400b801a) (w 0x265c3b18859080a 0x283c30385490a1e 0x1e143458209031a 0x1a8c30e813505b2))) (q (q (w 0x100c1b7856d0d42 0x1d5435e823703fe 0xae43ab821b0bc6 0x152c30e4029822a) (w 0x13e2f18a0f0d26 0x265c29681a50d3d 0x294084804f0c0e 0xa642ab89fd02ea)) (q (w 0xa42e78241065a 0x2b43b481150572 0x1d940b085e30016 0x3400b810b0e96) (w 0x1dec0df80d68017 0x1b6c0ea86790d1a 0xeac09e86d50dbe 0x14fc04a8a5d0eae))))) (q (q (q (q (w 0x1ac30e89fd074a 0x8c349846b0996 0x1d942e181610bc6 0xf8412085cf0866) (w 0x1d6a011c7630716 0xa63b282970476 0x1ba434681210535 0x3b418880b1078a)) (q (w 0xf5c1c287e914b2 0x27f400e802902b6 0x2974004801100ce 0xaf4224841700ca) (w 0x15b430e823d02a6 0x10cc3b2816106de 0xe2c1f082410b9e 0xa0200ec4050ec6))) (q (q (w 0x1a3432381ed0406 0x1c2417982f502f6 0x22040fd87010e16 0x101400e846b0996) (w 0x181c3ab850f132e 0xf841c5802301be 0x170c0b085e30ec6 0x292200ec4330eca)) (q (w 0x114c1188997069a 0xdbc277861d079a 0x5e2011c5cf0bc6 0x186c1e683d11566) (w 0x1761f687ec8053 0x19e4381846d01ad 0xc4425387150e1e 0xa430e853f07aa)))) (q (q (q (w 0x1044222835706ca 0x11ac2f180270c0a 0x9e04a87650996 0x1a54013839b00dd) (w 0x5442de838900ba 0x66c4fe825b027a 0x1943ab80230c1e 0x32c16a82cf02ee)) (q (w 0x741e0886b10ae 0x2a6c2e78241065a 0x1d742e187690866 0x1d940b0821b0bc6) (w 0x2c14681750216 0x7600b874b001a 0x181c4cb852d01fd 0x155c4fe804f014a))) (q (q (w 0x1da42e78241065a 0x5d400e80ad1536 0x1d2c085800b051a 0x2e00685e3002e) (w 0x5e00581f90ec9 0x1d8c2fc80150eb5 0xc444782bf0d7a 0x47200ec7690436)) (q (w 0x15402b81d703a6 0x7bc0f6840507d2 0x19a428789970ec6 0x1a9409b80150d16) (w 0x17e416f875b0d46 0xa54018856d057a 0x743aa81610436 0x1da408a82b90eae))))))))) (q (q (q (q (q (q (q (q (w 0x178c001875d0216 0x152c16b861e802b 0x173c2f18a0f009e 0x95c02d82188047) (w 0x145400381510f7e 0x265c20283970b7a 0x86c01186070a1e 0xae43ab85e302c2)) (q (w 0x1d9426585cf022a 0xccc0678008804f 0x29241fa83bb0256 0x4d42fc80650eb6) (w 0x187c30e8a57057a 0x18142a5827108fe 0x42c3b48115141e 0x178c1ca82310b9e))) (q (q (w 0x108416b81088053 0x145422980070c42 0x8c40148607132e 0x173c00a8027072a) (w 0xae43ab801d0eaa 0x5c0858769022a 0xc01882950eba 0x36c00685e30eca)) (q (w 0x1a2003c74d0016 0x21c080400b8c5e 0x20ca006c1130222 0x116200ac909089e) (w 0x5e30f85a90b9a 0x9ba00ec2d3056d 0x1882013c2bf0bba 0x4a409380930b5a)))) (q (q (q (w 0x272412880dd0246 0x72c0e4883d04b2 0x1c14e804d09da 0x1fa42b8861e8053) (w 0x1040e480ed0386 0x178c12f85af122a 0x13e0858769053a 0xd9c0c78119070d)) (q (w 0x4d441e806504ea 0xdbc2b6861d0eee 0x71202dc40307e2 0xe1c10340679056) (w 0x178c3038443141e 0x1ddc2a5801680d3 0x1cf40348a0f00be 0x187a00bc5e30c0e))) (q (q (w 0x16bc2b3819d041a 0x5b4335801f00b2 0x265c370830d000a 0x16c14e80170a6a) (w 0x67c01287e30572 0x1c2f187690216 0x19e401a4017815a 0xeac36a86df044a)) (q (w 0x67404a838b027a 0xa407683df0f96 0x20f43f4813101e6 0x9414e80670456) (w 0x67c09785c7046e 0x170c00384ed009a 0x117a00fc4330eca 0xf7c3e580b11362))))) (q (q (q (q (w 0x22c07683730892 0x154409c820f0b52 0x9644e4806100c6 0x9414e85a5038a) (w 0x1340cf812f0b8e 0x272201ac43309da 0xa7401481c90186 0xa600384ed009a)) (q (w 0x1661a582150689 0x16a430384550889 0x1641c085730af2 0xa40ce8005061e) (w 0x7c01a822b107a 0xae402d87570746 0x42c0cf80250fc6 0x1da4276804d0bc6))) (q (q (w 0x45c09c4005800e 0x3a44af8991132e 0x143ae87d3015a 0x1c3b4829d009a) (w 0x49c07640058216 0x2a140e1401f8262 0x3b407a820d07fa 0xa7400f813905b2)) (q (w 0x17e0cf80250eee 0xe242a5861900e9 0x55c0e0805d00f2 0x17c020891504be) (w 0xae402d829d0eca 0x178c0cf80250fc6 0x17e21983a3000e 0x394439851701ad)))) (q (q (q (w 0x1b7c36d86790ef6 0x25452e826d027a 0x6ec02740698866 0x13e098801f0372) (w 0x1da414e805f107a 0x17e3ad810b000e 0xff42e684570c41 0x31c3b1406b9322)) (q (w 0x2c40ab89c90206 0x97c12781c280df 0x3c409c806100de 0x67c012829d01ea) (w 0x59c128820a80df 0xac48940758bc6 0x201c03a8a8704be 0x1941aa80ed00e6))) (q (q (w 0x152c22983cd079e 0x173430f86210aa2 0x1d94035806f07fa 0x1f8c15c805b053a) (w 0x1c2f1819f004a 0x148c03a402b8746 0x55c02e83890716 0x2124015405d8eca)) (q (w 0x1884020855104fe 0x97c2d789150c3e 0x1a402f805d150e 0x1d5c14e87650866) (w 0x943f182b900b6 0x178c3b4810b033e 0xae002875b000e 0x1da441e829d009d)))))) (q (q (q (q (q (w 0x30c0918092809f 0xa744e4825101ba 0x1884424827e80b7 0x16c543825f0b5e) (w 0x67c012829d0bc6 0x22202dc0070fc6 0x20f4027805b0082 0x2b44e580170456)) (q (w 0x42c002802b0eba 0x16003829d0ed2 0x15043be80990235 0x59454c883505e6) (w 0x131c3ba848502ba 0x170c28f846b1356 0x1c3434d82370866 0x1a8c38186750d42))) (q (q (w 0xafc17286a70cfe 0xa6a00bc2230c62 0x80c11282f50cc2 0x6240db8a0706ee) (w 0x1724537838b002a 0x1b5c37d801700fa 0x1a8c354869d0d16 0x8dc15f82e50d42)) (q (w 0x4bc3f182b90eae 0x67c1d185c30866 0x88c31887650a3e 0xb942638792802f) (w 0x1ddc15f815704f6 0x4e43ab82eb04be 0x24f43018a0f122a 0x4ac4c88699025e)))) (q (q (q (w 0x272c074824b01aa 0x1d743e980ad0fc6 0xa740cf804d002e 0x18c43b2851f000e) (w 0x1d6a00bc0050446 0x147c2ad825d11a2 0x5c00282230eca 0x1d5c15f86488057)) (q (w 0x2b434c812f0eb6 0x88c00b802b0eba 0x1d9414e80050c62 0xb2002c007033e) (w 0x67c3a5812f0522 0x160038005002f 0x20c417287f70ead 0x724109818b07a6))) (q (q (w 0x59c40880f704f2 0x25452e840b048a 0x67c012812f053a 0xae3b584390c5e) (w 0x74c07d80ef0ba1 0x208c07582170442 0x20c411b82bf054e 0x19c01a402d8bba)) (q (w 0x1da4276804d053a 0x3b201ac19f004a 0xfe415b8719108e 0xa400f899107a6) (w 0xa7401a822b107a 0x13b4355802b004a 0x90c2f7804d0ed2 0x1d1c33c802d0eae))))) (q (q (q (q (w 0x1494005873b0d36 0x1d942df862f0872 0x67c09780050ed6 0x66440e401f800e) (w 0x17bc1b7856d0276 0xa400f87e28053 0x1d5c0268769053a 0x1a6c3a38679005a)) (q (w 0x10e4292800b0e76 0x1dac3b285bf0c5e 0x1c0cf812f000a 0x4e404680ec803f) (w 0xf4c0308063056e 0x72c0e280671392 0x13b4026829d0b4a 0x90c0cf80250ed2))) (q (q (w 0x1f2c17581888053 0x20f42be899100b2 0x13b4026829d0052 0x85c0da40358ed2) (w 0x189c15e82e5152a 0x8d400a81b30892 0x1724537838b14ce 0xd4201836f00fa)) (q (w 0xb43ab85ef003e 0x13418f83a30056 0x67c097876909da 0x1a6c21c862f0b7e) (w 0x19e4355873b0d3a 0x1bec3a086d90e8e 0x1dac292800b0e8a 0x563b28005000e)))) (q (q (q (w 0x241b684090341 0x228c53284470052 0x20f450e895d0bde 0x272c15d813906d2) (w 0x1f8c07480d51322 0x543ae87d3015a 0x67c3b484ed004a 0x1c026829d000a)) (q (w 0x42ed807e802b 0x26b424287c502ba 0x170c28f846b098e 0x18842248a668003) (w 0xb1c000840300fa 0xb9415e826704d2 0x1c1433f86fb0bde 0x1d143ab870d0d56))) (q (q (w 0x1cec3a387410e86 0x18d400580e11062 0x170c219812f0ed6 0x14003819f0746) (w 0x18c43b2851f0ab6 0x26e2000c0150446 0x442df800b02ae 0x90c3b582eb04be)) (q (w 0x272c15d893d0bde 0x43ae80ad0fc6 0x1d9414e80150a3e 0x1232000c005000e) (w 0x15402b81e705ee 0x5740c28654802b 0xadc11c863d039e 0x44c07b809b012e))))))) (q (q (q (q (q (q (w 0x1acc23580150222 0x100c1b78042802b 0xaf43218657002a 0x1bec2f782e30bea) (w 0x1d5c38286ab0cf2 0x1d0c3a282170442 0x384013826b0e8e 0x18bc292800b0872)) (q (w 0xc40f8875d0b7e 0x8b409780250ed6 0xc7c0cf87690e96 0xa442df80e0802b) (w 0x88c097874b0ed6 0x400a851f0c62 0x14003819f0eca 0xb4c16885908003))) (q (q (w 0x11240ab85ef0c4e 0x100c1f8836f0eae 0x21cc016879b12b6 0x18bc2df83ed05de) (w 0x19e439d869b0872 0x1bec3a087050e8e 0x56292800b0e8a 0x8d424383230919)) (q (w 0x97c00883df02ae 0xaec2f7824314b6 0x1d7405687e31396 0x1d6c3b4829d002a) (w 0x1c142df819f025e 0x1dac292800b0e82 0x121400c80c08023 0x5cc23584c9056a)))) (q (q (q (w 0xaf422487570bde 0x1e6c4ea802700a2 0x4cc11382e3046a 0x1c1437d80110e96) (w 0x1d043a286ab0c96 0x149400584390e8e 0x943b585bf0c5e 0x67c3b4875b025e)) (q (w 0xde42df88868023 0x1d9412e875b0ed6 0x147c31882230ab6 0x1d9400280010022) (w 0x162418001800e 0xc1c1b784510a75 0x5bc0f4849906f6 0x4201832f07de))) (q (q (w 0xc1c5298542800f 0x1c24c84750632 0x419783ef02de 0x143c2fe8318800f) (w 0x294c1bd800b0a86 0xc9c1b7878f007a 0x10e41ad809d0d46 0x40188403065e)) (q (w 0x7c401880070e9a 0xc641cc80b6800f 0x294c1bd85430b7a 0xcbc193836f007a) (w 0x1daa008c0010806 0x1f5c0fe4007800e 0x244c12f40158002 0x210414e816f0c16))))) (q (q (q (q (w 0x4056832f07de 0xc6425b80088033 0xdec2dd8247048a 0xc9c1b780110192) (w 0x7e0008403065e 0x6f2013c17d0001 0xa651e83790872 0x1d6c3a6803f0ed2)) (q (w 0x1d2c00c801f004e 0x289a003c001000e 0x4197849b029a 0x1e003876a803f) (w 0x2015c4eb0001 0x5bc000402d8602 0xf62988000806b 0x2020c4e90001))) (q (q (w 0x11e4000404388ee 0x14624e8000809f 0x202cc4950001 0xc1c000405b8926) (w 0x17e29b800080bb 0x2030c4e70001 0x1264000406382d6 0x19e297800080cb)) (q (w 0x2034c7c90001 0x1c44000406b9082 0x1ce4a0800080df 0x203ac8df0001) (w 0x202c000407983b2 0x1fe4cc800080fb 0x2040c7e10001 0x1db4000408791e6)))) (q (q (q (w 0x22e51380008113 0x2046c8390001 0x263c00040939472 0x2663f38000812f) (w 0x204dca750001 0xc14000409f952e 0x6e00d80008143 0x2052c0b70001)) (q (w 0x13ec00040ab815e 0x2c61938000815f 0x2059c3db0001 0xa1c00040b788fa) (w 0x2fe2598000817b 0x2060c32f0001 0xfbc00040c383d2 0x3262568000818f))) (q (q (w 0x2067c4810001 0x167400040d5830e 0x3662ac800081af 0x206ec83b0001) (w 0x68c00040df8766 0x39e305800081cb 0x2074c1a90001 0x34400040eb8cb6)) (q (w 0x3b609f800081a3 0x2077c5fd0001 0x12c00040a7814e 0x3ce0a480008097) (w 0x2066c0cd0001 0x65400040a38146 0x3ee0ef800081eb 0x207fc9dd0001)))))) (q (q (q (q (q (w 0x9cc0004101849a 0x1b603680008207 0x203bc0770001 0x1402241078566) (w 0xfe01f8000800b 0x2022c9eb0001 0xb340004109823e 0x44610e8000821b)) (q (w 0x208ac7310001 0x12400041178b16 0x64c080008093 0x4440a185010a75) (w 0x2cc08380f51402 0xa43ad40ef81de 0x994097803f0ed2 0x1dac120801101de))) (q (q (w 0x4040044007800e 0xa602087688023 0x122020c5f3000d 0x91c05240498c66) (w 0x3d40838a01014e 0xe7c00840a58166 0x2bc033808b072e 0x31c03580350186)) (q (w 0x2ea008c5e30182 0xc42a187630c62 0x1d3401c8769043e 0x294008875b0092) (w 0x1d2c3aa84030182 0x46020876b0bc6 0xe64068809b0191 0x1fc2f1806d0222)))) (q (q (q (w 0x10600380c10516 0x24641bd40118022 0x111a035c0c1071a 0x1c4035405d80ba) (w 0xd52035c0c1071a 0x178c306807500be 0x304033814c80db 0x404022800880e3)) (q (w 0xe5c220839f014e 0x4405685e30182 0x26c02f801e80eb 0x2b41de86230732) (w 0x1c420180750116 0x245200fc0110032 0xfdc1ca8543011a 0x1c2f180110182))) (q (q (w 0x7c0388a0e80eb 0x9c00c80750632 0x1e02080070022 0x2cc18b84f1016d) (w 0x30a008c3ff0182 0x90c15d4019806a 0x2407a866b017a 0xa7407280e70316)) (q (w 0x7e0638035000e 0x9e31980d50091 0x443b183e10009 0x18bc2e080e10a1e) (w 0x1d3410d8a9b0ed6 0x1d74001874b003e 0x1e22002c31f000e 0x18bc15f802f0f22))))) (q (q (q (q (w 0x2c413187688023 0x1c3ae8431098a 0x22c41758058805f 0xba407086a30a1e) (w 0x143ad83ed005e 0x2a6c10d80110eae 0x18bc3a5801f0e9a 0x1dac21885c10006)) (q (w 0x1d54003875d0182 0xc5c1cd806a800b 0x92455840118166 0x2200fc007033e) (w 0xd3c0c5875b01ea 0x1d5c3a582bf01ca 0xae40018223073e 0x6400f876900fe))) (q (q (w 0x1c3ae80c100fa 0x100c00285e30eaa 0x7e20884448033 0x19404a83e110d1) (w 0x4404d80cd0ec6 0x1a8c36b806d073e 0x9c3b4863105d2 0x1d7421985e30182)) (q (w 0x643a6821b1536 0x2454053801f0166 0x14067840301ea 0xcc40784027800e) (w 0x13c412a808f066a 0x2dc05f80a104b2 0x64001874b0182 0x29c05980070eba)))) (q (q (q (w 0x100c00280f5122a 0x4c0e6402f804e 0x187431885c90a7e 0x4420c87690ec6) (w 0xbc03f803d0c02 0x1a8435387850cfe 0x9c15c875703fe 0x178c06080f5122a)) (q (w 0x1d3410d8a9b0806 0x4600c80050eaa 0x1241f682f10ed1 0x2a6c10d80110eb6) (w 0x1421980190e9a 0x1fa002c0070eba 0xa22008c5e3073e 0x4e1ee80c108ba))) (q (q (w 0x3143eb81db0575 0x42200cc2990482 0xe7c14283550c2a 0x2640b88009018a) (w 0x178c1ee80c10c02 0x3d406780b30482 0x26a013c2b90532 0xbe02c80650022)) (q (w 0x6415d82cf09b5 0x1d2c14c80d9021a 0x904003875d0006 0x78c0aa4019800a) (w 0x19c008805b0012 0x4c017801f0c0e 0x30405980cf004e 0x3641ee80a70bc6)))))))) (q (q (q (q (w 0xa64120810d0572 0x1c3ae80030e96 0xa12004c019000a 0xa6412083dd083e) (w 0x1d74001874b01b2 0x1da2001c005000e 0x243ad8049069e 0x1400c80250436)) (q (w 0xc15e80070eba 0x161cc80cc8007 0x40c2e683f5125d 0x1ba003c3950112) (w 0x1734507809304a6 0x178c1ca80890206 0x103c02e4009805a 0x173416d89f70776))) (q (q (w 0x20452e80148023 0x1440ab80328027 0xc7c030802d11b6 0xb40158050802b) (w 0x7e31980728033 0x9e14a8025044d 0x143c28c85290029 0x1bec005812d0ede)) (q (w 0x1a94354878f0d0a 0x1dac317835b0d46 0xfc06f83bd141e 0x1d8c00b874d0036) (w 0x37452b8103063a 0x9c2ad8061020e 0x1b8200ac003005a 0x64079807f14ae)))) (q (q (q (w 0x1d5a00cc02d006a 0x1d5414f80d30d32 0x283a00dc0030e9a 0x173c06883bd00de) (w 0x178c370807f0036 0xec428987c48037 0x295c071813d0172 0xfc494801b012a)) (q (w 0x2d43b780190e9a 0x5fc3b887630ed6 0x19a433f86fb000e 0x1a9435386a90f1e) (w 0x88c31887610d46 0xc401680150ed2 0x20da003c003004e 0x6bc4848021010a))) (q (w 0x1a1437d80370cde 0x1aa40ac815f0cd2 0xd6c426877f0d4a 0xe410d862f0872) (w 0x158006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,124806784991399),(1,102),(2,117112149868692),(3,959377231749775385),(4,139102651064521),(5,25502392428),(6,85844137570676891225145356),(7,89464347826477860678582277),(8,623987069727150182402339578004),(9,12617973913),(10,37782769182081396437753881),(11,1384600),(14,9224214307853038772378),(15,16980517084),(17,77380587593326584808513719),(18,1499176),(19,10201014297),(20,15637749872),(21,15638012073),(24,1466393),(26,1384613),(30,16980517101),(31,14295048233),(33,1925347),(34,990909028023566469),(35,534854781291855228594036088977),(37,110512731136153),(39,1859747),(47,16980484301),(49,1351843),(50,127558517031076),(51,16980484331),(52,110512261349529),(59,101167016345746),(60,76472675617399909471527060),(62,139104396001449),(65,111225344832617440990273575),(67,72846488512919224733433988),(68,120960709206217),(72,117661972979867),(75,8892393610151541809300),(76,15839592611),(77,1351826),(78,138554571980856),(79,139100771778713),(80,129757942980754),(81,1126035160867201187),(84,93696104703966974746730515),(85,129756667773061),(107,1085491769306063012),(108,12282175621),(115,11342651539),(116,1085460429197582439),(117,140754468872379),(118,140754468823228),(125,102816686612628),(127,16175177946),(129,118211795820692),(133,17249050736),(138,8560307180278673342596),(139,15234908292),(167,75566940528418967394771107),(191,25502392433),(193,732891635790277062173288349721),(200,563006582431342633),(206,819750800901554279),(213,193521630486601),(237,842274297670418582),(240,3911115109377081909266),(249,77380476935390587390771303),(276,9076622335366153789543),(284,216057726263300),(292,1736729),(397,13423403111),(400,3911052049635980042244),(423,508953492036501552),(468,12544200349672429617172),(483,1080995317913337959),(489,100067035111527),(534,1711438235534524507),(604,94019519832167),(825,3350811),(826,3416349),(828,3547421),(831,3481969),(834,3449129),(853,3547457),(861,3449161),(862,56628808704041),(875,3416405),(883,14160674900),(893,3514721),(909,156139039965204),(923,140754468831419),(932,12101573059248231096345),(944,21475762232),(951,1585337443686219863),(962,3383607),(967,3416445),(979,230906032226352),(993,3911115109377417396240),(994,7464243680950011142627150233206814),(998,12416393256),(1009,12617851033),(1037,846779546229489727),(1077,118210252169369),(1161,12013682820),(1162,1466500),(1189,38689426536200734580801577),(1191,9224480046622353039538),(1210,89464680079544767983435812),(1278,100616321048724),(1287,139103926198485),(1294,72845197051654290124554376),(1321,2056396),(1323,14295515285),(1326,10872889493),(1333,224308761567322),(1341,12214280233),(1352,92366024007753),(1366,563009332753924144),(1368,12616794136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2487347 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1d542e7894f0045 0x283c3ab80430d7a 0x18cc01e801f0e6e 0x6600185e30062) (w 0x19fc0c180830e91 0x1a9435386850d76 0x1dac00c87690ec2 0x1d34548821b002a)) (q (w 0x9c003875b002e 0x35c04e40078006 0x295c211804f00c6 0x1d8c00481030112) (w 0xfa41f980270eb6 0x1d2a003c74b000e 0x36c003c0070492 0x1b9c1fb80108013))) (q (q (w 0x4600383a30ec6 0x3a414e891300ed 0xc003876901ce 0x1f8c07d82ba802b) (w 0x1c056874d0f9a 0x173c114809a802f 0x66001800713fa 0x440f083e70edd)) (q (w 0x44c18d875b0152 0x146429481eb012e 0x2c0d687690a1e 0x1e3c34286fb02fe) (w 0x1a9435487850cea 0xba421c86a10d46 0x1d5453d85c70302 0x67c01f821b0032)))) (q (q (q (w 0x17cc056862f002e 0x2e3b580070006 0x245405586050089 0x1f3455880e700ee) (w 0x1c00580ad0e9a 0x18a43d340118012 0x283c0d680ed0d0a 0x984002807902ae)) (q (w 0x1af43ab82430572 0x643aa8a7b0302 0x440cf803f0436 0x1c00180ad0016) (w 0x1704005c75d000b 0x5e14c80068023 0xa00dc1810005 0x141d04021899e))) (q (q (w 0x9e1d4800a8047 0x1a004c0090075 0x32c003402d809a 0xc6219800a805f) (w 0x1a019c6bd0005 0x1a400340378f9a 0xee4a580028073 0xa01fc7c50005)) (q (w 0x14043404192ea 0x11625c80028087 0x1a024caad0015 0x1f8c003404d94ba) (w 0x14604f8006809f 0x24202cc34f0015 0x21ac003405b800a 0x186002814e80bb))))) (q (q (q (q (w 0xa031c3c70005 0x674001406987a6 0x1c114800280d7 0x1be06c800680db) (w 0xa038c0e7000d 0x1a039c00701d2 0x6ac005404b8096 0x1d60c880028017)) (q (w 0x1a001c1f30005 0x1408a4047808e 0x1e0098006800b 0x4e022805b056d) (w 0x1c4039811700f9 0xd542298002808b 0x1d32001c5cd14a6 0x41400e4015802a))) (q (q (w 0xe40168a1d00d2 0x45c04c800501fe 0xd40148073009a 0x1d3401b801500e2) (w 0x162f782430ed2 0x1f0c33980530019 0x19d43c7842d14d6 0xb1435185190a52)) (q (w 0x1d41748049058e 0x86c01880110c5e 0x1dac08580ea801b 0xa840028a7b001a) (w 0x13a002c7550ed2 0xcc3a680450576 0x1da43aa80050eae 0xbc0098282800b)))) (q (q (q (w 0x17bc0ed82cf0146 0x462e78241002e 0xaec00f803d0085 0x13412c81170022) (w 0x1c0cf801900da 0x5c012806f0b9e 0xe2002c769000a 0x3dc3ad82b700d2)) (q (w 0xb9438d800b057a 0x1d1435586790df6 0x1dac04a817f0e8e 0x1d3401b805101f6) (w 0x90c00282230c62 0x8e401d40138bde 0x3dc004881b0c9e 0x254089810f00a6))) (q (q (w 0x6c4005815704c2 0x1a1437d8041001e 0x1a9435482b90cea 0x34174876b0d46) (w 0x4c0108a7b0036 0x18c401882a10486 0x263aa80050446 0xbac1ef8095004d)) (q (w 0x19403d804700ee 0x41198003048a 0x19c02f860100d6 0x1b5c15d80a10402) (w 0x13c01580390096 0x1d6c3518071006a 0x164172874d006e 0x243ab82bf0066)))))) (q (q (q (w 0x18c42ad80310eaa 0xfa000c0050446 0x3e407e83210a26 0x44c087805500ae) (w 0x1a8c35386750cfe 0x8411186310062 0x1d5c09e8095000a 0x67c00c804d0022)) (q (w 0x189a001c001004a 0x1840c9835300c6 0xaf402e82830046 0x178c051800305ca) (w 0x1b402680110576 0x173c003819f0032 0x400b8241004a 0x142ad86310446))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h32 h48 h60 h63 h90 h122 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u16 := (R u48 (R u32 (R u14 Z774 14) 32) 48)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have good : Claims4 f s2487347 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1161 71),(R (R Z2274 u112 112) u124 124),Z3199⟩,⟨Z386,Z1388,(R Z2537 u97 97),Z3483⟩,⟨(R Z625 u5 5),Z1752,(R u101 Z2734 101),Z3775⟩,⟨Z926,Z2049,Z2907,Z926⟩⟩,⟨⟨(R u65 Z66 65),(R u32 (R u22 Z1196 22) 32),Z2325,(R u127 Z3260 127)⟩,⟨(R u14 Z458 14),Z1447,Z2613,Z3614⟩,⟨(R Z728 u16 16),Z1825,(R u22 Z2768 22),Z3823⟩,⟨Z974,(R Z2112 u97 97),(R u57 Z2926 57),Z974⟩⟩,⟨⟨Z181,(R u121 (R u90 Z1265 90) 121),Z2361,Z3324⟩,⟨(R Z519 u3 3),(R u32 Z1555 32),Z2645,Z3661⟩,⟨(R u1 Z823 1),Z1865,Z2807,Z3876⟩,⟨Z1012,Z2170,(R u57 Z2952 57),Z1012⟩⟩,⟨⟨(R u71 Z321 71),(R (R u90 Z1339 90) u122 122),(R u48 (R Z2458 u16 16) 48),Z3424⟩,⟨(R Z568 u16 16),(R u32 (R Z1628 u30 30) 32),Z2679,Z3716⟩,⟨(R u22 Z877 22),Z1931,Z2883,Z4143⟩,⟨(R (R Z1072 u69 69) u86 86),(R u48 Z2224 48),(R u57 Z3124 57),(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1169 71),(R u37 Z2291 37),(R Z3206 u122 122)⟩,⟨(R u1 Z398 1),Z1392,Z2564,Z3519⟩,⟨(R (R Z646 u69 69) u78 78),Z1758,(R u101 Z2742 101),Z3782⟩,⟨Z945,Z2064,Z2911,Z945⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1202 32),(R u48 (R u14 Z2333 14) 48),Z3264⟩,⟨(R u90 Z480 90),(R Z1470 u30 30),Z2618,Z3618⟩,⟨(R u71 Z740 71),Z1837,(R u22 Z2773 22),Z3830⟩,⟨Z983,Z2139,(R u121 Z2935 121),Z983⟩⟩,⟨⟨Z185,(R u121 Z1274 121),Z2382,Z3338⟩,⟨Z525,(R Z1579 u63 63),Z2650,Z3670⟩,⟨(R u65 Z845 65),Z1869,Z2833,Z3881⟩,⟨Z1020,Z2194,(R u57 Z3015 57),Z1020⟩⟩,⟨⟨(R u7 Z335 7),Z1348,Z2488,Z3434⟩,⟨Z576,(R u32 (R (R Z1632 u16 16) u30 30) 32),Z2686,Z3724⟩,⟨Z894,(R u101 Z1936 101),Z2887,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u22 Z1092 22),(R u48 Z2230 48),(R u121 Z3138 121),(R u22 Z1092 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1175 71),(R u101 Z2307 101),(R u127 Z3239 127)⟩,⟨(R u65 Z431 65),(R u32 Z1400 32),Z2583,Z3572⟩,⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z1765,Z2754,Z3789⟩,⟨Z952,(R u57 Z2076 57),(R u57 Z2918 57),Z952⟩⟩,⟨⟨Z156,(R (R Z1230 u86 86) u96 96),(R u48 Z2341 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨Z493,Z1495,Z2633,Z3633⟩,⟨(R u71 Z748 71),Z1846,Z2790,Z3837⟩,⟨Z995,Z2143,(R u121 Z2939 121),Z995⟩⟩,⟨⟨Z247,(R u90 Z1319 90),(R (R Z2408 u39 39) u63 63),Z3353⟩,⟨Z538,(R u127 Z1594 127),Z2657,Z3691⟩,⟨(R u65 Z853 65),(R u101 Z1892 101),(R u127 Z2841 127),Z4045⟩,⟨(R u22 Z1025 22),Z2207,(R u121 Z3039 121),(R u22 Z1025 22)⟩⟩,⟨⟨(R Z360 u16 16),Z1363,(R u57 Z2499 57),Z3443⟩,⟨Z596,Z1728,(R Z2695 u124 124),Z3754⟩,⟨Z906,Z1957,Z2892,Z906⟩,⟨(R u7 Z1137 7),Z2238,(R u121 Z3150 121),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨Z61,(R u32 Z1187 32),(R u101 Z2316 101),(R u127 Z3255 127)⟩,⟨(R u14 Z447 14),(R u90 Z1423 90),(R Z2591 u122 122),Z3579⟩,⟨(R u7 Z719 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u22 Z2762 22),Z3806⟩,⟨(R Z964 u67 67),(R u121 Z2100 121),(R u57 Z2922 57),(R Z964 u67 67)⟩⟩,⟨⟨Z161,(R u57 Z1250 57),(R u48 (R u14 Z2345 14) 48),Z3318⟩,⟨Z500,(R u90 Z1533 90),Z2641,Z3652⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z1852,(R Z2802 u86 86),Z3868⟩,⟨Z1002,(R Z2166 u122 122),(R u121 Z2943 121),Z1002⟩⟩,⟨⟨Z286,(R u90 Z1331 90),(R (R Z2430 u103 103) u112 112),Z3385⟩,⟨(R Z545 u67 67),(R Z1600 u96 96),Z2666,Z3710⟩,⟨(R u22 Z865 22),(R u37 Z1906 37),(R Z2855 u103 103),Z4063⟩,⟨Z1036,Z2220,(R u57 Z3110 57),Z1036⟩⟩,⟨⟨(R u71 Z367 71),Z1378,(R u121 Z2523 121),Z3458⟩,⟨(R u14 Z602 14),(R Z1735 u33 33),(R u37 Z2716 37),Z3760⟩,⟨Z919,(R u48 Z2028 48),Z2901,Z919⟩,⟨(R u7 Z1148 7),Z2258,(R Z3181 u30 30),(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1163 71),(R (R Z2275 u112 112) u124 124),Z3200⟩,⟨Z387,Z1389,Z2541,Z3509⟩,⟨Z638,Z1753,(R u101 Z2736 101),Z3776⟩,⟨Z928,Z2053,Z2908,Z928⟩⟩,⟨⟨(R u65 Z67 65),(R u32 (R u22 Z1197 22) 32),Z2329,(R u127 Z3261 127)⟩,⟨(R u90 Z469 90),Z1459,Z2615,Z3615⟩,⟨(R u71 Z733 71),Z1830,Z2770,Z3825⟩,⟨Z977,Z2117,(R u57 Z2927 57),Z977⟩⟩,⟨⟨Z182,(R u121 (R u90 Z1268 90) 121),Z2372,Z3327⟩,⟨Z520,(R u32 Z1556 32),Z2646,Z3663⟩,⟨Z833,Z1866,Z2810,Z3877⟩,⟨Z1017,Z2191,(R u57 Z2954 57),Z1017⟩⟩,⟨⟨(R u71 Z330 71),(R (R u90 Z1340 90) u122 122),(R u48 (R Z2459 u16 16) 48),Z3427⟩,⟨(R Z569 u16 16),(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2680,Z3718⟩,⟨Z880,(R u101 Z1932 101),Z2884,(R (R Z4144 u60 60) u124 124)⟩,⟨(R (R Z1073 u69 69) u86 86),Z2225,(R u127 (R u121 Z3132 121) 127),(R (R Z1073 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1171 71),(R u37 Z2294 37),(R Z3207 u122 122)⟩,⟨(R u65 Z415 65),Z1393,Z2565,Z3528⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1760 u97 97),(R u101 Z2745 101),Z3783⟩,⟨Z947,(R u57 Z2067 57),(R u57 Z2915 57),Z947⟩⟩,⟨⟨Z87,Z1215,Z2335,(R u48 Z3278 48)⟩,⟨Z481,(R Z1472 u30 30),Z2620,Z3619⟩,⟨(R u71 Z742 71),Z1839,Z2780,Z3831⟩,⟨Z985,Z2140,(R u121 Z2936 121),Z985⟩⟩,⟨⟨Z186,(R u121 Z1276 121),(R u48 Z2383 48),Z3339⟩,⟨Z529,Z1590,Z2651,Z3675⟩,⟨(R u65 Z847 65),Z1870,(R u127 Z2834 127),(R (R Z3957 u60 60) u124 124)⟩,⟨Z1021,Z2195,(R u127 (R u121 Z3036 121) 127),Z1021⟩⟩,⟨⟨(R u7 Z338 7),Z1355,(R u57 Z2490 57),Z3436⟩,⟨Z583,Z1712,Z2689,Z3739⟩,⟨(R u90 Z899 90),(R u101 Z1937 101),Z2888,(R (R Z4165 u60 60) u124 124)⟩,⟨(R u22 Z1095 22),Z2232,(R u127 (R u121 Z3142 121) 127),(R u22 Z1095 22)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1182,(R u101 Z2310 101),(R u127 Z3245 127)⟩,⟨Z436,Z1402,Z2586,Z3574⟩,⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z1773,(R u22 Z2757 22),Z3791⟩,⟨Z954,(R u57 Z2080 57),(R u57 Z2919 57),Z954⟩⟩,⟨⟨Z158,(R (R Z1232 u86 86) u96 96),(R u48 (R u14 Z2342 14) 48),(R u127 Z3292 127)⟩,⟨Z496,Z1496,Z2636,Z3635⟩,⟨(R u71 Z749 71),Z1847,Z2791,Z3854⟩,⟨Z996,Z2145,(R u121 Z2940 121),Z996⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u90 Z1322 90),(R u127 Z2420 127),Z3359⟩,⟨(R Z540 u67 67),(R u127 Z1595 127),Z2659,Z3696⟩,⟨(R u65 Z856 65),(R u101 Z1901 101),(R u127 Z2843 127),Z4046⟩,⟨(R u22 Z1028 22),Z2217,(R u121 Z3040 121),(R u22 Z1028 22)⟩⟩,⟨⟨(R u71 Z362 71),Z1364,(R u57 Z2503 57),Z3449⟩,⟨Z597,Z1729,(R Z2697 u124 124),Z3757⟩,⟨(R u90 Z910 90),Z2011,Z2895,(R u90 Z910 90)⟩,⟨(R u7 Z1141 7),(R u48 Z2241 48),Z3158,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u22 Z1193 22) 32),(R u101 Z2317 101),(R u127 Z3257 127)⟩,⟨(R u14 Z451 14),Z1428,(R Z2592 u122 122),Z3589⟩,⟨(R u7 Z720 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2764,Z3808⟩,⟨(R Z966 u67 67),(R u121 Z2102 121),(R u57 Z2923 57),(R Z966 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),(R u57 Z1251 57),Z2346,Z3319⟩,⟨Z503,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2642,Z3654⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z1853,(R Z2803 u86 86),Z3873⟩,⟨Z1008,(R Z2167 u122 122),(R u121 Z2944 121),Z1008⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R u90 Z1336 90) u122 122),(R u48 Z2437 48),Z3386⟩,⟨Z546,(R u32 Z1611 32),Z2674,Z3712⟩,⟨Z868,(R u37 Z1907 37),Z2859,(R (R Z4111 u60 60) u124 124)⟩,⟨Z1038,Z2221,(R u57 Z3111 57),Z1038⟩⟩,⟨⟨(R u71 Z368 71),Z1379,(R u121 Z2525 121),Z3465⟩,⟨(R u14 Z605 14),Z1749,Z2722,Z3762⟩,⟨Z921,(R u48 Z2029 48),Z2903,Z921⟩,⟨(R u7 Z1149 7),Z2264,(R Z3182 u30 30),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),Z2276,Z3204⟩,⟨(R u1 Z389 1),Z1390,Z2562,Z3510⟩,⟨Z641,Z1754,(R u101 Z2738 101),Z3778⟩,⟨Z932,Z2056,Z2909,Z932⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1199 32),(R u48 Z2330 48),(R u127 Z3262 127)⟩,⟨Z470,Z1461,Z2616,Z3616⟩,⟨(R u71 Z736 71),Z1831,(R u22 Z2771 22),Z3827⟩,⟨Z979,Z2126,(R u57 Z2928 57),Z979⟩⟩,⟨⟨Z183,(R u121 (R u90 Z1270 90) 121),(R (R Z2377 u78 78) u112 112),Z3328⟩,⟨Z522,(R u32 Z1558 32),Z2647,Z3665⟩,⟨(R u65 Z840 65),Z1867,Z2813,Z3878⟩,⟨Z1018,Z2192,(R u57 Z3013 57),Z1018⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1341,(R u48 (R Z2460 u16 16) 48),Z3432⟩,⟨(R Z571 u16 16),(R u32 (R (R Z1630 u16 16) u30 30) 32),Z2683,Z3721⟩,⟨(R u22 Z883 22),(R u101 Z1933 101),Z2885,(R (R Z4155 u60 60) u124 124)⟩,⟨(R u22 Z1079 22),Z2227,(R u121 Z3136 121),(R u22 Z1079 22)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1172 71),Z2299,(R Z3209 u122 122)⟩,⟨(R u65 Z424 65),Z1394,Z2566,Z3534⟩,⟨(R (R Z649 u69 69) u78 78),(R Z1761 u97 97),Z2748,Z3784⟩,⟨Z948,(R u57 Z2070 57),(R u57 Z2916 57),Z948⟩⟩,⟨⟨Z141,Z1227,(R u14 Z2339 14),(R u32 Z3279 32)⟩,⟨(R u90 Z482 90),Z1475,Z2624,Z3620⟩,⟨(R u71 Z745 71),Z1842,Z2781,Z3832⟩,⟨Z992,Z2141,(R u121 Z2937 121),Z992⟩⟩,⟨⟨Z187,(R u121 Z1277 121),(R u48 Z2386 48),Z3351⟩,⟨Z531,Z1591,Z2653,Z3689⟩,⟨(R u65 Z849 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u127 Z2837 127),(R (R Z3996 u60 60) u124 124)⟩,⟨Z1022,Z2197,(R u127 (R u121 Z3037 121) 127),Z1022⟩⟩,⟨⟨(R u7 Z340 7),Z1358,(R u57 Z2493 57),Z3437⟩,⟨Z593,Z1724,Z2692,Z3752⟩,⟨(R u90 Z904 90),(R u101 Z1939 101),Z2890,(R u90 Z904 90)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u48 Z2234 48),(R u127 (R u121 Z3143 121) 127),(R (R u22 Z1098 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u22 Z1183 22),(R u101 Z2311 101),(R u127 Z3246 127)⟩,⟨Z440,(R u32 Z1411 32),(R Z2588 u122 122),Z3577⟩,⟨Z705,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2758,Z3792⟩,⟨Z958,(R u121 Z2093 121),(R u57 Z2920 57),Z958⟩⟩,⟨⟨Z159,(R (R Z1234 u86 86) u96 96),(R u48 Z2343 48),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨Z497,Z1498,Z2639,Z3641⟩,⟨(R u71 Z751 71),Z1848,Z2793,Z3861⟩,⟨Z997,Z2161,(R u121 Z2941 121),Z997⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u90 Z1325 90),(R u127 Z2424 127),Z3382⟩,⟨(R Z541 u67 67),(R u127 Z1597 127),Z2660,Z3707⟩,⟨Z859,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u127 Z2847 127),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u22 Z1030 22),Z2218,(R u121 Z3041 121),(R u22 Z1030 22)⟩⟩,⟨⟨(R u71 Z365 71),Z1365,(R u121 Z2516 121),Z3452⟩,⟨Z598,Z1732,(R Z2698 u124 124),Z3758⟩,⟨(R Z913 u86 86),(R u48 Z2022 48),Z2899,(R Z913 u86 86)⟩,⟨(R u7 Z1143 7),Z2251,Z3179,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u22 Z1194 22),(R u101 Z2320 101),(R u127 Z3258 127)⟩,⟨(R u14 Z453 14),(R u90 Z1434 90),(R Z2593 u122 122),Z3610⟩,⟨(R u7 Z723 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2765,Z3820⟩,⟨(R Z969 u67 67),(R u121 Z2106 121),(R u57 Z2924 57),(R Z969 u67 67)⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1253 57),(R u14 Z2347 14),Z3321⟩,⟨Z509,Z1553,Z2643,Z3656⟩,⟨Z811,Z1858,(R Z2804 u86 86),Z3874⟩,⟨Z1009,(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122),Z1009⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u90 Z1337 90) u122 122),(R u48 Z2446 48),Z3390⟩,⟨Z550,(R u32 Z1613 32),Z2676,Z3713⟩,⟨(R u22 Z871 22),(R u37 Z1908 37),Z2862,(R (R Z4137 u60 60) u124 124)⟩,⟨(R Z1049 u5 5),Z2222,(R u57 Z3112 57),(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z369 71),Z1381,(R u121 Z2529 121),Z3467⟩,⟨(R u14 Z609 14),Z1750,(R u101 Z2729 101),Z3763⟩,⟨Z922,(R u48 Z2031 48),Z2905,Z922⟩,⟨Z1151,(R (R Z2270 u112 112) u124 124),(R Z3183 u30 30),Z1151⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨(R u1 Z392 1),Z1391,Z2563,Z3517⟩,⟨Z644,Z1755,(R u101 Z2740 101),Z3780⟩,⟨Z935,(R (R Z2059 u103 103) u112 112),Z2910,Z935⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1200 32),(R u48 Z2332 48),(R u127 Z3263 127)⟩,⟨(R u90 Z476 90),(R Z1469 u30 30),Z2617,Z3617⟩,⟨(R u71 Z739 71),Z1834,(R u22 Z2772 22),Z3829⟩,⟨Z980,Z2138,(R u57 Z2929 57),Z980⟩⟩,⟨⟨Z184,(R u121 (R u90 Z1271 90) 121),(R (R Z2379 u78 78) u112 112),Z3337⟩,⟨Z523,(R u32 Z1559 32),Z2648,Z3666⟩,⟨(R u65 Z843 65),Z1868,(R (R Z2832 u39 39) u63 63),Z3879⟩,⟨Z1019,Z2193,(R u57 Z3014 57),Z1019⟩⟩,⟨⟨Z334,Z1342,(R u48 (R Z2461 u16 16) 48),Z3433⟩,⟨(R Z572 u16 16),(R u32 (R Z1631 u16 16) 32),Z2685,Z3722⟩,⟨(R u90 Z892 90),(R u101 Z1934 101),Z2886,(R (R Z4159 u60 60) u124 124)⟩,⟨(R u22 Z1088 22),(R u48 Z2228 48),(R u121 Z3137 121),(R u22 Z1088 22)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1174 71),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨(R u65 Z428 65),(R u32 Z1399 32),Z2567,Z3540⟩,⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z1763 u97 97),Z2753,Z3786⟩,⟨Z950,(R u57 Z2074 57),(R u57 Z2917 57),Z950⟩⟩,⟨⟨Z155,(R (R Z1229 u86 86) u96 96),(R u48 Z2340 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨(R u90 Z486 90),Z1476,Z2627,Z3632⟩,⟨(R u71 Z746 71),Z1843,Z2784,Z3833⟩,⟨Z994,Z2142,(R u121 Z2938 121),Z994⟩⟩,⟨⟨(R Z188 u67 67),(R u121 Z1280 121),(R u48 Z2389 48),Z3352⟩,⟨Z535,(R u127 Z1592 127),Z2654,Z3690⟩,⟨(R u65 Z851 65),(R u101 Z1891 101),Z2839,Z4042⟩,⟨Z1023,Z2203,(R u127 (R u121 Z3038 121) 127),Z1023⟩⟩,⟨⟨(R u7 Z341 7),Z1362,(R u57 Z2497 57),Z3439⟩,⟨Z595,Z1726,(R Z2694 u124 124),Z3753⟩,⟨(R u90 Z905 90),(R u101 Z1940 101),Z2891,(R u90 Z905 90)⟩,⟨(R (R u22 Z1102 22) u30 30),(R u48 Z2236 48),(R u127 (R u121 Z3144 121) 127),(R (R u22 Z1102 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u22 Z1184 22) 32),(R u101 Z2313 101),(R u127 Z3247 127)⟩,⟨(R u14 Z441 14),(R u90 Z1422 90),(R Z2589 u122 122),Z3578⟩,⟨(R u7 Z716 7),Z1799,(R u22 Z2760 22),Z3801⟩,⟨Z961,(R u121 Z2096 121),(R u57 Z2921 57),Z961⟩⟩,⟨⟨Z160,(R u57 Z1248 57),(R u48 (R u14 Z2344 14) 48),Z3317⟩,⟨Z499,Z1499,Z2640,Z3651⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z1849,Z2796,Z3866⟩,⟨Z1000,(R Z2164 u122 122),(R u121 Z2942 121),Z1000⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u90 Z1326 90),(R u127 Z2427 127),Z3384⟩,⟨(R Z544 u67 67),(R u127 Z1598 127),Z2663,Z3708⟩,⟨Z864,Z1905,(R u127 Z2850 127),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u22 Z1032 22),Z2219,Z3105,(R u22 Z1032 22)⟩⟩,⟨⟨(R u71 Z366 71),Z1366,(R u121 Z2519 121),Z3454⟩,⟨Z599,(R Z1734 u33 33),Z2700,Z3759⟩,⟨Z917,(R u48 Z2025 48),Z2900,Z917⟩,⟨(R u7 Z1145 7),Z2253,(R Z3180 u30 30),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u22 Z1195 22),(R u101 Z2322 101),(R u127 Z3259 127)⟩,⟨Z455,(R (R Z1445 u96 96) u124 124),Z2594,Z3613⟩,⟨(R u7 Z725 7),Z1818,(R u22 Z2766 22),Z3821⟩,⟨Z970,(R u121 Z2109 121),(R u57 Z2925 57),Z970⟩⟩,⟨⟨Z179,(R u57 Z1254 57),(R u14 Z2348 14),Z3322⟩,⟨Z512,(R u32 Z1554 32),Z2644,Z3658⟩,⟨(R u1 Z814 1),Z1862,Z2806,Z3875⟩,⟨Z1011,(R Z2169 u122 122),(R u57 Z2951 57),Z1011⟩⟩,⟨⟨(R u71 Z320 71),(R (R u90 Z1338 90) u122 122),(R u48 (R Z2457 u16 16) 48),Z3397⟩,⟨(R Z567 u16 16),(R u32 (R (R Z1627 u16 16) u30 30) 32),Z2677,Z3715⟩,⟨(R u22 Z876 22),(R u37 Z1912 37),Z2881,Z4142⟩,⟨(R (R Z1070 u69 69) u86 86),Z2223,(R u57 Z3123 57),(R (R Z1070 u69 69) u86 86)⟩⟩,⟨⟨(R u71 Z370 71),Z1384,(R u121 Z2532 121),Z3477⟩,⟨Z618,Z1751,(R u101 Z2732 101),Z3764⟩,⟨Z924,(R Z2034 u39 39),Z2906,Z924⟩,⟨(R u71 Z1158 71),(R (R Z2272 u112 112) u124 124),(R Z3184 u30 30),(R u71 Z1158 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
