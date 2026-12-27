import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s40730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 1107982275423682582) (lf 57349)) (node (lf 7046766629) (lf 1008898681950502928) (lf 7046766629) (lf 7046766629)) (node (lf 4899512329) (lf 9150548926545760272430) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 22541129293829) (lf 92369915805712) (lf 9076897052742051069988) (lf 22541129293829)) (node (lf 855780697969082510) (lf 6420223629252828135454) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5839167571) (lf 8265060184905422045248) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028021) (lf 1153003977105915912) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 1008898686447255592) (lf 140753864360052) (lf 9346855575561)) (node (lf 4362526773) (lf 9150593953745941037086) (lf 4362526773) (lf 4362526773)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037)) (node (lf 141304224719037) (lf 882782497342275596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6241296397) (lf 900825489529700416) (lf 6241296397) (lf 6241296397)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 792716007721582612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3375457) (lf 9003056025554968707094) (lf 1335435)) (node (lf 11745468587) (lf 864786790262095888) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 9150449850652492824628) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598604) (lf 140754334302278) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1006739467) (lf 116559171977232) (lf 1107993268392067110) (lf 1006739467)) (node (lf 3691421747) (lf 7822194193255813709854) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 9150548940839411433544) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 140746615472136) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 954870334929666092) (lf 9076861041537218084932) (lf 3556941843)) (node (lf 499755) (lf 8264925063722461151272) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 738675560569667598) (lf 6510321749) (lf 6510321749)) (node (lf 141304224751809) (lf 1044949472155336716) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 122606218043535) (lf 963880284506996808) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 130852890828836) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 891794094777745428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 891809494249029668) (lf 9463472261)) (node (lf 97318390292621) (lf 900819985864507408) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 9298167918430513791028) (lf 130306155323595) (lf 130306155323595)) (node (lf 3014760) (lf 1130538761970434152) (lf 3014760) (lf 3014760))) (node (node (lf 42334217707533) (lf 810737553727979550) (lf 140753058463782) (lf 42334217707533)) (node (lf 7852171285) (lf 7896017198347805163550) (lf 7852171285) (lf 7852171285)) (node (lf 65426781003847) (lf 9150593984532266614870) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 8560181037701221892104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650327047) (lf 1008901980485607470) (lf 1153051260267364422) (lf 30238650327047)) (node (lf 1400987) (lf 9297978760649094119464) (lf 1400987) (lf 1400987)) (node (lf 1135030266232471756) (lf 1130485979774369812) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3318163) (lf 7305586271203111387150) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 1117009268907638868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 9298167914032467279916) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 138004547862566) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 1153030366190682132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 963880277192015888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 8265096208204882935862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867093) (lf 140754334695542) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25840603766799) (lf 1135014319085289502) (lf 1107994371796418630) (lf 25840603766799)) (node (lf 1499191) (lf 9298023791147809767454) (lf 1499191) (lf 1499191)) (node (lf 5839167561) (lf 1130512367248523272) (lf 5839167561) (lf 5839167561)) (node (lf 1153058410315284712) (lf 1153055654153191432) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100615985488019) (lf 1135006073083625524) (lf 140753998839926) (lf 100615985488019)) (node (lf 12953559213) (lf 9150503887250951602216) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 140747891441684) (lf 827427) (lf 827427)) (node (lf 3162383) (lf 1107982274886811662) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 819741997224149008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 7896071250339426730030) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 138004548419692) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 7305649325995941199894) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 8707745990788493377558) (lf 155659)) (node (lf 128104984289445) (lf 810742494416699408) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 9298276001523035996206) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 140750642962500) (lf 7315693613) (lf 7315693613))) (node (node (lf 9740205138888510980100) (lf 95668450738192) (lf 13960085542) (lf 9740205138888510980100)) (node (lf 1071961176731410574) (lf 7527028273677414498334) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16309215443) (lf 8265096213702441074752) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 8560027915313891016712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 149534722342920) (lf 1135014319756378152) (lf 1153030369411907652) (lf 149534722342920)) (node (lf 8120705079) (lf 6715389554328785485864) (lf 8120705079) (lf 8120705079)) (node (lf 1810587) (lf 138000521592844) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 882802293383659532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 156136825651212) (lf 954868685058244672) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292319) (lf 7379508371979579588652) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 137999715450916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 8559964871516177481748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1153055655092715542) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 1008901980485435408) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 7896107282434980642868) (lf 630859) (lf 630859)) (node (lf 9298226494919463764140) (lf 138004548681836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 123151745310736) (lf 130855171833894) (lf 13624254603)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 9298276015816687157320) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538391) (lf 1044931879700856840) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10182981059645083369476) (lf 1135001675037114412) (lf 1153055658179723332) (lf 10182981059645083369476)) (node (lf 1564861) (lf 7084360464600666636328) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 882790748645785614) (lf 6241820749) (lf 6241820749)) (node (lf 141304157634752) (lf 1107999866938638348) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 15101075615) (lf 1135017068199903304) (lf 15101075615) (lf 15101075615)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 140748495478820) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 1098959680723795988) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 1098975077108449316) (lf 10000375941)) (node (lf 130303739125901) (lf 1008906378532012048) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 7896071254737473241142) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679251) (lf 138004683128940) (lf 7852679251) (lf 7852679251))) (node (node (lf 112711552835717) (lf 900809546275553310) (lf 134156391448614) (lf 112711552835717)) (node (lf 134702322573477) (lf 7084369466302363254814) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 698139315229851656) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147509) (lf 1062963870396416008) (lf 8121147509) (lf 8121147509))) (node (node (lf 10256777044239291965458) (lf 819754099167117364) (lf 1062977069367787624) (lf 10256777044239291965458)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 137998641709076) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 936838891976294414) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 9297969756748374245422) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 138005219033126) (lf 16577847527) (lf 16577847527)) (node (lf 3309881) (lf 140751448211476) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 130855843692580) (lf 4764917767)) (node (lf 25841409253391) (lf 1008918473160097808) (lf 25841409253391) (lf 25841409253391)) (node (lf 22414966854) (lf 9150548930943806783542) (lf 22414966854) (lf 22414966854)) (node (lf 112434676557187077582389300) (lf 792711608869699592) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2080497675) (lf 878297596123529256) (lf 15973613744) (lf 2080497675)) (node (lf 3691307031) (lf 9298059819944828796958) (lf 3691307031) (lf 3691307031)) (node (lf 8120885321) (lf 1130531058946473992) (lf 8120885321) (lf 8120885321)) (node (lf 140754200477928) (lf 936830095748923404) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 118209782210711) (lf 900827140072210486) (lf 1153055660595642472) (lf 118209782210711)) (node (lf 16980091053) (lf 9150539916047970631720) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 85222217793558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1153029266276384782) (lf 3457297) (lf 3457297))) (node (node (lf 88858040197222780681601030) (lf 954849988058529808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 7527172397661583638574) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835670185) (lf 138005085290612) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260741) (lf 1153011674626949142) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8560181045397803286550) (lf 1204357)) (node (lf 127555161366692) (lf 918828887084204048) (lf 127555161366692) (lf 127555161366692)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1044943975603830854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152083120300036) (lf 105557411520528) (lf 135251742343206) (lf 9740205152083120300036)) (node (lf 106114751783081) (lf 9150341752166807830558) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 9150548936441364922432) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 1153011673687425032) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10109185075051545919507) (lf 810742501865848876) (lf 1098992671441977412) (lf 10109185075051545919507)) (node (lf 8120606761) (lf 7822194198753371848744) (lf 8120606761) (lf 8120606761)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 1098975075497836556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 157232243326990) (lf 1008911876090257472) (lf 157232243326990) (lf 157232243326990)) (node (lf 175926223028284) (lf 9297969755648862617644) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 1130511269615927332) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 7305649324896429572116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 891802890870767652) (lf 2483101701)) (node (lf 59926403964941) (lf 900818886352863248) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 7822338320538517733428) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 135253890130038) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7453250302387237781643) (lf 138549404860432) (lf 127557308317734) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 7527055295275178770462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 8265105227498765598796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775308983) (lf 140749300629512) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147925125) (lf 864786796906020910) (lf 130855843971142) (lf 12147925125)) (node (lf 2056381) (lf 8264952085320225423400) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 1130531059349127182) (lf 761933) (lf 761933)) (node (lf 1157563659344150720) (lf 9076861010750892507148) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 107762541953062) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 1044931880506163220) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 936856485638996004) (lf 13221666949)) (node (lf 103915728511117) (lf 918839882200645648) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 7822320307239519846454) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 1130538762238869612) (lf 16443662515) (lf 16443662515))) (node (node (lf 112161729912970) (lf 954870333990141982) (lf 140753863868454) (lf 112161729912970)) (node (lf 134702859460757) (lf 9150404802561591132190) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 8707908112678497615880) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 918833290969448500) (lf 140753059315816) (lf 12282159251)) (node (lf 8389140541) (lf 7822320299542938452008) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 1130512368053829652) (lf 17248821471) (lf 17248821471)) (node (lf 3178761) (lf 114358739058702) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 1135030262339436640) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 7822239238048180518958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 138001864065092) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 9076861015148939018260) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 8707908128071660404772) (lf 13355786375)) (node (lf 1360112928808026126) (lf 1117009263874179088) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 123709085556937) (lf 7527172407557188288576) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911371) (lf 900812295390167080) (lf 140753059053672) (lf 96217938911371)) (node (lf 65424633159703) (lf 9298077834343338311710) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967241) (lf 1130537656016338952) (lf 8120967241) (lf 8120967241)) (node (lf 2056427) (lf 1071939184081682444) (lf 2056427) (lf 2056427))) (node (node (lf 10134659209) (lf 963870386754863158) (lf 1153055660864077932) (lf 10134659209)) (node (lf 4362592287) (lf 9298122875837170237480) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3424531) (lf 1044949472289554446) (lf 3424531) (lf 3424531))) (node (node (lf 1384489) (lf 1134993975837704208) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 17181925552) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 114359275929622) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1044949472826425366) (lf 1204359)) (node (lf 1044931881915941000) (lf 1116987273641295888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035209) (lf 7527136372163099492404) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 138004682817606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004101) (lf 109962102112272) (lf 1044942872669356070) (lf 13490004101)) (node (lf 105564995961004) (lf 6715389548831227346974) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704818709) (lf 9298276011418640646208) (lf 5704818709) (lf 5704818709)) (node (lf 9298262528114529304756) (lf 1044909887320277000) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161207443) (lf 900814494413422636) (lf 9003056050843736145988) (lf 14161207443)) (node (lf 1405189058061565992) (lf 9297933724652820332584) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 25636552766) (lf 1153029266142167052) (lf 25636552766) (lf 25636552766))) (node (node (lf 12819095703) (lf 1135014321366990912) (lf 12819095703) (lf 12819095703)) (node (lf 17248559293) (lf 7822239236948668891180) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 138002669273124) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 9002749779680795328532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 130852889870372) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 1008905279020367888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124504285601153092) (lf 9150539922645040398388) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 24696946792) (lf 1062977065811017832) (lf 24696946792) (lf 24696946792))) (node (node (lf 5167489035) (lf 774708756708950046) (lf 17181573158) (lf 5167489035)) (node (lf 7852171315) (lf 9150368773764572102686) (lf 7852171315) (lf 7852171315)) (node (lf 5839151175) (lf 9298276018015710412876) (lf 5839151175) (lf 5839151175)) (node (lf 1117028513516142774) (lf 8707745983091911983112) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 954862087049461892) (lf 954870335063883822) (lf 9003056051943247773766) (lf 954862087049461892)) (node (lf 2056383) (lf 7379517376979811090472) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1130538755930636302) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 7305577264003856629774) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 963886881576763476) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 16846028838) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 936856484565254164) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1153029267752779812) (lf 1006706695)) (node (lf 130303739076749) (lf 1116998268757737488) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 9298059833138968330294) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 17181925614) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17043571204107) (lf 1008893184392585246) (lf 1044942877501489220) (lf 17043571204107)) (node (lf 1098981675319574676) (lf 7822284265248361283614) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 138000521560072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956300021) (lf 9076861008551869251592) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14429708439) (lf 963877534721294388) (lf 135255903830134) (lf 14429708439)) (node (lf 499757) (lf 9298059825442386935848) (lf 499757) (lf 499757)) (node (lf 1153045214564942032) (lf 1130533258775068692) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 140747018125326) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436549) (lf 756691601501437968) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839069255) (lf 9297978763947629002798) (lf 5839069255) (lf 5839069255)) (node (lf 7047028777) (lf 16846028976) (lf 7047028777) (lf 7047028777)) (node (lf 3375425) (lf 1153055654958497812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 891795199122014343) (lf 98966985793588) (lf 9076861023945032040484) (lf 891795199122014343)) (node (lf 105015240155279) (lf 1135024762163740688) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034097868) (lf 9150485886046581620800) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576181) (lf 7305586267904576503816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95667109314694) (lf 918841537642201128) (lf 134156391940212) (lf 95667109314694)) (node (lf 1107989974220161174) (lf 9298113863140357341214) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956272712) (lf 140754333794312) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1711436585662906428) (lf 936838891842076684) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1302683) (lf 1116992774085738550) (lf 1153056760912593012) (lf 1302683)) (node (lf 516151) (lf 6715398563727063498796) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1062934734277804054) (lf 1892547) (lf 1892547)) (node (lf 3211543) (lf 1153049057485979662) (lf 3211543) (lf 3211543))) (node (node (lf 2751782921) (lf 864783491727163408) (lf 2751782921) (lf 2751782921)) (node (lf 7047028807) (lf 8265096203806836424750) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 138002669535300) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 882802294054748182) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 140749300744214) (lf 155653)) (node (lf 57727112224777) (lf 1116985074618007568) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501035) (lf 138004682801220) (lf 8389501035) (lf 8389501035))) (node (node (lf 40133315338245) (lf 107213658325008) (lf 1153055656032239652) (lf 40133315338245)) (node (lf 1071961176731410602) (lf 6715371534432717832222) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14430150867) (lf 9150503900445091135552) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205973) (lf 738665108229881864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1224988445433233416) (lf 1008913530189774888) (lf 140753998577782) (lf 1224988445433233416)) (node (lf 3691421737) (lf 9298167906335885885470) (lf 3691421737) (lf 3691421737)) (node (lf 1810643) (lf 85221546704908) (lf 1810643) (lf 1810643)) (node (lf 141304224653533) (lf 114358604840972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 156134677839884) (lf 900827140743299136) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575599) (lf 9150368781461153497132) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 140747891458070) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 7231799298206673846292) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3408225) (lf 9076843001849941131286) (lf 1597579)) (node (lf 11611234443) (lf 918829986595848208) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 9298023803242437673012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 127557308735592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885787659) (lf 116561319460880) (lf 140750642249766) (lf 2885787659)) (node (lf 3691405331) (lf 7895981169550786134046) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 9298122893429356281928) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 882802293115224072) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704425491) (lf 1008900885470511148) (lf 1153051260133146692) (lf 5704425491)) (node (lf 516139) (lf 9150368779262130241576) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 85221680922638) (lf 6510321741) (lf 6510321741)) (node (lf 141304224555201) (lf 1062963870664851468) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140077751713934) (lf 1008916280780783688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 138004682539044) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 114359141711892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 114361021792292) (lf 10000343173)) (node (lf 130304007577771) (lf 918834384642424848) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 7379562420672666271798) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696946792) (lf 140753058881640) (lf 24696946792) (lf 24696946792))) (node (node (lf 5167751181) (lf 819744752982736926) (lf 130857722282022) (lf 5167751181)) (node (lf 64324987297813) (lf 8264952079822667284510) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9298167937122211463254) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 1071965572092706824) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371463) (lf 1008913530592428078) (lf 140753461887046) (lf 47830836371463)) (node (lf 2056363) (lf 7379562412976084877352) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 738675560972320788) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 9076473702282449567758) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044227608610) (lf 1135023665269669972) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 112713432342661) (lf 7084360467899201519662) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 15973179430) (lf 16040927463) (lf 16040927463)) (node (lf 3178809) (lf 1044949472692207636) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1153030367264423972) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1008916274136809488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9150539923744552026166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867061) (lf 792710509358055432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080514063) (lf 774711505823563816) (lf 140750777352262) (lf 2080514063)) (node (lf 3691405351) (lf 7896107270340352737310) (lf 3691405351) (lf 3691405351)) (node (lf 8120885333) (lf 114359612276744) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 1153056753664835592) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118208171532435) (lf 864791194952532022) (lf 9003074085033454960744) (lf 118208171532435)) (node (lf 16980123837) (lf 9298077839840896450600) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 140754333892628) (lf 942183) (lf 942183)) (node (lf 3244303) (lf 140749300678670) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 864777994168942608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 8265006131814288850990) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 15973351579) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 936838892513165334) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 9076680872263355498518) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 819749693805658128) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501005) (lf 140754334285892) (lf 8389501005) (lf 8389501005))) (node (node (lf 79791760605864921497911300) (lf 107214061027344) (lf 127555160834086) (lf 79791760605864921497911300)) (node (lf 1071961176664260750) (lf 7822176178857304195102) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 9150539929242110165056) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 8707601867903835865096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 149534722326536) (lf 783720896249823267) (lf 1044949475913433156) (lf 149534722326536)) (node (lf 8120623145) (lf 7084324435803647606824) (lf 8120623145) (lf 8120623145)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 114361021595660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279072875734794252) (lf 954870336271843392) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 96768030367780) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1153003977911222292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1153056754604359702) (lf 1089541)) (node (lf 15771984011) (lf 1116988373152940048) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 8265042163909842763828) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413527748780) (lf 15973613723) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476787339) (lf 123158389325840) (lf 1098987168514752550) (lf 11476787339)) (node (lf 12282388627) (lf 6641611579735509680158) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 8265096220299510841420) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 130853695979528) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147925139) (lf 1135014320024813612) (lf 1153056757691367492) (lf 12147925139)) (node (lf 1548467) (lf 7379508369780556333096) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1130511268139532302) (lf 8389369941) (lf 8389369941)) (node (lf 1157563659344150720) (lf 140751448145932) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1843393) (lf 1135017070347386952) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 140754334023716) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 140747420778516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3309941) (lf 1107982276363206692) (lf 11074117765)) (node (lf 103915728511141) (lf 1116992771199516688) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679219) (lf 1099008061853302892) (lf 7852679219) (lf 7852679219))) (node (node (lf 94567463469188) (lf 900827138461597726) (lf 135255903092774) (lf 94567463469188)) (node (lf 134702322573461) (lf 7379517371482252951582) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068487) (lf 1130484879457419272) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147497) (lf 130855843463176) (lf 8121147497) (lf 8121147497))) (node (node (lf 10256777044238822162438) (lf 864790095440904244) (lf 130857454665832) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 9150449844055423057960) (lf 4362575925) (lf 4362575925)) (node (lf 23623114844) (lf 96767426330644) (lf 23623114844) (lf 23623114844)) (node (lf 3514795) (lf 96766553014286) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 1135024764781297750) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 7084369475098456277038) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 17181138982) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 8707908119275567382548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1098992669294493732) (lf 4765048839)) (node (lf 34637770711055) (lf 1117004865827602448) (lf 34637770711055) (lf 34637770711055)) (node (lf 183623408467982) (lf 9150593966940080570422) (lf 183623408467982) (lf 183623408467982)) (node (lf 112434676557187077582258228) (lf 936826796945555464) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 25840603750407) (lf 810740302842593320) (lf 135253890302070) (lf 25840603750407)) (node (lf 7986405415) (lf 7896125284738862252062) (lf 7986405415) (lf 7986405415)) (node (lf 6510256201) (lf 1062934733338279944) (lf 6510256201) (lf 6510256201)) (node (lf 140754200461544) (lf 8559955859918876213260) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 118209782145159) (lf 918834390481076278) (lf 1153056760107286632) (lf 118209782145159)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 137998775926806) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 936857583674245134) (lf 3490065) (lf 3490065))) (node (node (lf 88859811084653856798556166) (lf 963857187447488528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 8265042160611307880494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 135251742646390) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293509) (lf 96767089885206) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 8707754997987748134934) (lf 1335429)) (node (lf 1044931881915941000) (lf 954857684640038928) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 1130531063107223622) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520455) (lf 105564055535632) (lf 17181311014) (lf 11342520455)) (node (lf 106114751766697) (lf 9297915704756752678942) (lf 106114751766697) (lf 106114751766697)) (node (lf 46734814781461) (lf 9298122889031309770816) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 96766150361096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 1107999870696734788) (lf 12013707411)) (node (lf 8120705065) (lf 7895981175048344272936) (lf 8120705065) (lf 8120705065)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 140749300662284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 157234323775510) (lf 1008913531800387648) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953575601) (lf 7084369473998944649260) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 891802896575283236) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 936838892378947604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 114360215453732) (lf 4630585349)) (node (lf 59926403915789) (lf 918833285130780688) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 8265060178308352278580) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040935598) (lf 138005219770486) (lf 16040935598) (lf 16040935598))) (node (node (lf 1155085) (lf 138551552344080) (lf 129756331606054) (lf 1155085)) (node (lf 1482805) (lf 7822203200455068467230) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 9298122895628379537484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805995245751) (lf 7305793433487435923464) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295408773) (lf 878307492130979886) (lf 1098992671576195142) (lf 14295408773)) (node (lf 1564851) (lf 9150395800859894513704) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 1062934733740933134) (lf 1024093) (lf 1024093)) (node (lf 3162371) (lf 1153051256375050252) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1117004870861127756) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 138001863180326) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 1098975076034707476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 130304812916909) (lf 954868679756480528) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 7896107283534492270646) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 140754334613612) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891447050372) (lf 963859941058854942) (lf 140753998102566) (lf 918828891447050372)) (node (lf 134702322458773) (lf 9297978755151535980574) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 85221278269448) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 9076842994153359736840) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642899) (lf 954862087988478004) (lf 1099008065410072684) (lf 14429642899)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 138002669142036) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 1044913185855160334) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 1135030264486920288) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 7896026214343152943150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 108863463579718) (lf 8121032807) (lf 8121032807)) (node (lf 3506491) (lf 1153051256911921172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 9003056033251550101540) (lf 10134610055)) (node (lf 1360121175480811534) (lf 1135023662652096528) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 123159329734856) (lf 7822320312737077985344) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320661) (lf 1153002877594271752) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 900827139132686376) (lf 1099008063262589036) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 7896161313535881281566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634376) (lf 1107970729612066824) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2072701) (lf 1153003977374351372) (lf 2072701) (lf 2072701))) (node (node (lf 1237129) (lf 963877534855512118) (lf 1153056760375722092) (lf 1237129)) (node (lf 532543) (lf 9150593959243499175976) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 130855843512334) (lf 3195157) (lf 3195157))) (node (node (lf 2751782949) (lf 783718697226534928) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 7896125293534955274286) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129196200) (lf 891820488761327684) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227975) (lf 1044917583901671446) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1107999867609726998) (lf 1335431)) (node (lf 1400875) (lf 1135001672419213328) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 7822284277342989189172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490266249) (lf 109955995164688) (lf 1062957271447273510) (lf 13490266249)) (node (lf 105564995961000) (lf 7084324430306089467934) (lf 105564995961000) (lf 105564995961000)) (node (lf 7852433429) (lf 7822338331533634011208) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040562678857908) (lf 1062924286098194440) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161436819) (lf 900827139401121836) (lf 9076843027138708570180) (lf 14161436819)) (node (lf 1405189058732671016) (lf 7379481348182792060968) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1663131) (lf 1130538755796418572) (lf 1663131) (lf 1663131)) (node (lf 3129406) (lf 936857583540027404) (lf 3129406) (lf 3129406))) (node (node (lf 14966579351) (lf 918844288233209928) (lf 14966579351) (lf 14966579351)) (node (lf 17248559281) (lf 8264961094718503436332) (lf 17248559281) (lf 17248559281)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 1153011674492731412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1098968476816818212) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 1116991671687872528) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249052438445024641036) (lf 9298113875234985246772) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 24696946792) (lf 1130533264412213352) (lf 24696946792) (lf 24696946792))) (node (node (lf 1140957189) (lf 878296495940796446) (lf 1062977062656868390) (lf 1140957189)) (node (lf 29140480991253) (lf 9297942726354516951070) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 9150548947436481200212) (lf 7986667591) (lf 7986667591)) (node (lf 1117028513516011702) (lf 9076680864566774104072) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1237015) (lf 963865983540641827) (lf 9076843028238220197958) (lf 1237015)) (node (lf 1466539) (lf 7822239234749645635624) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 140747891392526) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 8559955861018387841038) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1008922875703066708) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9150539918246993887276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 127553751547942) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 1153029266679037972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 936857585150640164) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 1135012667535654928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 7822338321638029361206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 17043571204103) (lf 1008913529518686238) (lf 140750643134532) (lf 17043571204103)) (node (lf 1098977826827436180) (lf 7896071241543333707806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553853078) (lf 882790748243132424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 1153051256106614792) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 1008905283517022260) (lf 17181819088) (lf 12282159239)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 138004682407956) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 114361021612046) (lf 3178765) (lf 3178765))) (node (node (lf 6641602578041397330052) (lf 774706000279355408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912794631) (lf 7379562416274619760686) (lf 6912794631) (lf 6912794631)) (node (lf 108807751456828358694338600) (lf 127555161251944) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 738672804811276310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 116561319460899) (lf 1153051257985663012) (lf 1122313)) (node (lf 131404458762415) (lf 1117015860944044048) (lf 131404458762415) (lf 131404458762415)) (node (lf 15034097864) (lf 9298059838636526469184) (lf 15034097864) (lf 15034097864)) (node (lf 134706483601589) (lf 936831194992132104) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95668115988618) (lf 954855485616750627) (lf 135255903567990) (lf 95668115988618)) (node (lf 135252212596886) (lf 8265105202209998159902) (lf 135252212596886) (lf 135252212596886)) (node (lf 1549304248956256328) (lf 698136016963354636) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1711436585126035516) (lf 8707601870102859120652) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1269907) (lf 1116992771199623222) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 7084333445201925619756) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 138004682424342) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 9076861011850404134926) (lf 3277079) (lf 3277079))) (node (node (lf 7046766631) (lf 918826688060915728) (lf 7046766631) (lf 7046766631)) (node (lf 4899528713) (lf 9150539919346505515054) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059)) (node (lf 3375437) (lf 891809493309505558) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 936856484699471894) (lf 155655)) (node (lf 7046766601) (lf 1134999473395925008) (lf 7046766601) (lf 7046766601)) (node (lf 7047028745) (lf 9150593962542034059310) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478797) (lf 1130537660042870852) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 40134926016521) (lf 94568939094032) (lf 107763951239206) (lf 40134926016521)) (node (lf 1071953480082866318) (lf 7084306415907579953182) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16309199059) (lf 9298077853035035983936) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205941) (lf 792723703497785352) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 1116985077504344104) (lf 936857587298123844) (lf 1224988445433233416)) (node (lf 8120623157) (lf 9298275992726942973982) (lf 8120623157) (lf 8120623157)) (node (lf 1810635) (lf 137998104838156) (lf 1810635) (lf 1810635)) (node (lf 141304224653501) (lf 130851279257612) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 156136825323532) (lf 918839888039215168) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575583) (lf 9297942734051098345516) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 140754333909014) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 7305586274501646270484) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1153049058022850582) (lf 1335443)) (node (lf 15772000427) (lf 954858784151683088) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 7527172400960118521908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 138004280246376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 123151745048592) (lf 114362497417254) (lf 9597722763)) (node (lf 12282405043) (lf 8264916051025648255006) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 9150593976835685220424) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 891809492369981448) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941829) (lf 1116987276527599660) (lf 1099009164116394052) (lf 3556941829)) (node (lf 417835) (lf 9297942731852075089960) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 137998239055886) (lf 8389402717) (lf 8389402717)) (node (lf 141303956119745) (lf 130855843495948) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1581215) (lf 1117002669690388552) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130537657895387172) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 1044916484390043668) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 1044931881579905060) (lf 11074084997)) (node (lf 95119232770189) (lf 954863182198259728) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 7527136373262611120182) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 140754334580840) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017446539126980612) (lf 864780749256523806) (lf 1108015258624950310) (lf 81000834017446539126980612)) (node (lf 93091568025196665124454420) (lf 9150395795362336374814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164807) (lf 1130480481410842632) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 1153030365385375752) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447049751) (lf 1116999921649516590) (lf 1153055658313941062) (lf 47832447049751)) (node (lf 2056347) (lf 7527136365566029725736) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 1130493676355878932) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 792723703900438542) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 7896017207143898185774) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 16846274598) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 1098992668220751892) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 1044949473765949476) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 1135017065582231568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9298113876334496874550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528305913909) (lf 936825697433911304) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154255887) (lf 878296496611885096) (lf 127557308907624) (lf 3154255887)) (node (lf 3691405335) (lf 8265042151815214858270) (lf 3691405335) (lf 3691405335)) (node (lf 6510272585) (lf 138002669043720) (lf 6510272585) (lf 6510272585)) (node (lf 140754200477940) (lf 936826797213990924) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118209782145171) (lf 878307492667850806) (lf 9076861061328427384936) (lf 118209782145171)) (node (lf 12685058221) (lf 7896161319033439420456) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 738675561106538518) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 936856484162600974) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 900806791724777488) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 9150449847353957941294) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 16846274736) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178821) (lf 8560027923010472411158) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1153029266813255702) (lf 1106053)) (node (lf 128104984289417) (lf 864785690750451728) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 7527091336166825705524) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389500973) (lf 114362498113606) (lf 8389500973) (lf 8389500973))) (node (node (lf 9740205152082650513412) (lf 98966985670672) (lf 15973351462) (lf 9740205152082650513412)) (node (lf 97318524526761) (lf 7895963155152276619294) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309182611) (lf 9298113881832055013440) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 9002749773083725561864) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1062963874422947908) (lf 1204243)) (node (lf 4362510377) (lf 7379472340983537303592) (lf 4362510377) (lf 4362510377)) (node (lf 1827019) (lf 114359612309516) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 1044931879969292300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 8264952087519248678956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315726437) (lf 138000521789476) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 792723704303091732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3162467) (lf 96768029409316) (lf 872488965)) (node (lf 1417261) (lf 1135002771930857488) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 9150485879449511854132) (lf 15772262603) (lf 15772262603)) (node (lf 16040935654) (lf 16846274768) (lf 16040935654) (lf 16040935654))) (node (node (lf 13624270987) (lf 136350381572112) (lf 1107994367903711270) (lf 13624270987)) (node (lf 16308953267) (lf 6715398556030482104350) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 9150539935839179931724) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440087) (lf 1098975075229401096) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14295408787) (lf 810743601377476654) (lf 1044949476047650886) (lf 14295408787)) (node (lf 1548459) (lf 7822230227550390878248) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 1130512367651176462) (lf 761941) (lf 761941)) (node (lf 141304157438144) (lf 9003056020057410568204) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 15033958558) (lf 954875284275494988) (lf 15033958558) (lf 15033958558)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 11812429862) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 891809493175287828) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 140749300858916) (lf 13221601413)) (node (lf 97318390243469) (lf 1135007169977434128) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 1130537662727225452) (lf 16577896691) (lf 16577896691))) (node (node (lf 112159649513604) (lf 918841536971112478) (lf 17181818918) (lf 112159649513604)) (node (lf 103915996881045) (lf 7896026205547059920926) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147497) (lf 1107999866670202888) (lf 8121147497) (lf 8121147497))) (node (node (lf 10256777044239291965446) (lf 878307492533633076) (lf 1099005866386817128) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 9298023796645367906344) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 138000521658388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 882783596853903374) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 1117015863829921888) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 7379517380278345973806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 17181925414) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 9003056024455457079316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1107999868549251108) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 1135019264605519888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 22414966798) (lf 9298167919530025418806) (lf 22414966798) (lf 22414966798)) (node (lf 112434528969722038816768052) (lf 1152999579059339272) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154370575) (lf 819747502097350696) (lf 17181573296) (lf 3154370575)) (node (lf 7986405399) (lf 8265060166213724373022) (lf 7986405399) (lf 7986405399)) (node (lf 8120967253) (lf 1130533257969762312) (lf 8120967253) (lf 8120967253)) (node (lf 2072827) (lf 7231799293808627335180) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551422750854) (lf 954863187500105782) (lf 1108016366055506028) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 8265105207707556298792) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 96767426347030) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 9076689875064563744782) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120682653817520134) (lf 1008893184392282128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 9150485876150976970798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 138005219508342) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342661) (lf 882787994900414486) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 9002902903167637831702) (lf 1597573)) (node (lf 127554691563656) (lf 963864884028997648) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912455598217) (lf 9150404814656219037748) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1062958374113345606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004103) (lf 107215269134352) (lf 891820483057057830) (lf 13490004103)) (node (lf 864788446912544936) (lf 6420241643651337650206) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241820693) (lf 9150593972437638709312) (lf 6241820693) (lf 6241820693)) (node (lf 9298276040563618382004) (lf 891787497707978760) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 140751448604740) (lf 14161191059)) (node (lf 1405158271735988264) (lf 8264916056523206393896) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 3129462) (lf 936856484028383244) (lf 3129462) (lf 3129462))) (node (node (lf 157234323775502) (lf 1116998271643877440) (lf 157234323775502) (lf 157234323775502)) (node (lf 17248559295) (lf 7379517379178834346028) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 1130512369127571492) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 8560027921910960783380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1044925280483065892) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 954862082686615568) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 9150503893848021368884) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 17181573275) (lf 16040902830) (lf 16040902830))) (node (node (lf 1140957195) (lf 756694358199435294) (lf 15973613606) (lf 1140957195)) (node (lf 3557187621) (lf 7895990176750040891422) (lf 3557187621) (lf 3557187621)) (node (lf 1098999269653250196) (lf 9150593979034708475980) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805189939383) (lf 936856483759947784) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295670933) (lf 918829992434565166) (lf 1107999870830952518) (lf 14295670933)) (node (lf 1564843) (lf 9297969753449839362088) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 130852286742542) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 1153055654421626892) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 8265060173910305767468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 108862053597222) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1107982275289464852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3309943) (lf 8707745998485074772004) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 963875879145439248) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 8265042165009354391606) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 138005085798516) (lf 16577880243) (lf 16577880243))) (node (node (lf 112161729912964) (lf 1008893184392323102) (lf 891820490170613828) (lf 112161729912964)) (node (lf 846776247694688404) (lf 7379562407478526738462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 137997836402696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 991349) (lf 1153049057083326472) (lf 991349) (lf 991349))) (node (node (lf 10671546503) (lf 954870335466537012) (lf 1108015264664830060) (lf 10671546503)) (node (lf 499765) (lf 8265042157312772997160) (lf 499765) (lf 499765)) (node (lf 17248821469) (lf 1130531059751780372) (lf 17248821469) (lf 17248821469)) (node (lf 3260681) (lf 130851413475342) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499013) (lf 1135043456478969976) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 8264961095818015064110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032777) (lf 138001998282822) (lf 8121032777) (lf 8121032777)) (node (lf 3522875) (lf 1108016360149925908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 9076843009546522525732) (lf 13355835527)) (node (lf 1360121175480778766) (lf 1008923970718318608) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 123159329734856) (lf 7896107289032050409536) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320629) (lf 675614713446580232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 783713206178758790) (lf 918826688060915747) (lf 1108015262517346412) (lf 783713206178758790)) (node (lf 104465887019158) (lf 8265096195010743402526) (lf 104465887019158) (lf 104465887019158)) (node (lf 1549304248956272724) (lf 1130538755527983112) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1711436585663037532) (lf 792723703766220812) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1220745) (lf 1008906383028650038) (lf 140753864867956) (lf 1220745)) (node (lf 4228309039) (lf 9298167911833444024360) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 138002669158422) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1107999867072856078) (lf 3277077) (lf 3277077))) (node (node (lf 22542605918217) (lf 810740295393411088) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 8265060175009817395246) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020815994978472) (lf 1130512371275055172) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260743) (lf 130851950346262) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 140751448227862) (lf 1597575)) (node (lf 3154485291) (lf 810743593928343568) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 7896071253637961613364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900812293645844612) (lf 109964249595920) (lf 130855037599782) (lf 900812293645844612)) (node (lf 105564995944616) (lf 7379472335485979164702) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327135043605) (lf 7896161336625625464904) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 130851010822152) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 1153049061109858372) (lf 7748434236364146507923)) (node (lf 1405189058732654632) (lf 7527055300772736909352) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9224371956932425629850) (lf 140747891376140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 25636552766) (lf 8560181039900245147660) (lf 25636552766) (lf 25636552766))) (node (node (lf 12819095695) (lf 954873083104755784) (lf 12819095695) (lf 12819095695)) (node (lf 1153027620231151792) (lf 9150404810258172526636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 96766955667476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 140748494520356) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 1135006070465789968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153036) (lf 8265105214304626065460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 24696946792) (lf 138004683096168) (lf 24696946792) (lf 24696946792))) (node (node (lf 3020038157) (lf 783715955963707422) (lf 1099005860212703270) (lf 3020038157)) (node (lf 3557072917) (lf 7084360459103108497438) (lf 3557072917) (lf 3557072917)) (node (lf 5839052823) (lf 9298122900026426048596) (lf 5839052823) (lf 5839052823)) (node (lf 9150697582724241866934) (lf 1153029265873731592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30238650327059) (lf 1008901980485435427) (lf 1153049061244076102) (lf 30238650327059)) (node (lf 1466523) (lf 8264961092519480180776) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 140754333843470) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 675618011981463566) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8265105209906579554348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 138004279394342) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 936857584076898324) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8560181053094384680996) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 918844280247222288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 8265060179407863906358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867123) (lf 140753864188020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 25839664226311) (lf 1116982328389730334) (lf 114362498285638) (lf 25839664226311)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956300009) (lf 140753461379080) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14429642887) (lf 1008913530995081268) (lf 1108019662711341172) (lf 14429642887)) (node (lf 1024061) (lf 7896125290236420390952) (lf 1024061) (lf 1024061)) (node (lf 942181) (lf 1130537656821645332) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 1044931880103510030) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855906) (lf 783713199668314128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 138004279984232) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473729) (lf 792723704437309462) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293831) (lf 89620801110032) (lf 1099009161968910372) (lf 22541129293831)) (node (lf 131403519221903) (lf 1135030259721961488) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329734856) (lf 7822338327135587500096) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028069) (lf 8559964864919107715080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95668115988614) (lf 954855490918711336) (lf 17181819056) (lf 95668115988614)) (node (lf 135252682399894) (lf 9150548917749667250206) (lf 135252682399894) (lf 135252682399894)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 14020088509751603462204) (lf 1153011673955860492) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1269899) (lf 1116999922186387510) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 7527055302971760164908) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1130537656955863062) (lf 1990891) (lf 1990891)) (node (lf 3293463) (lf 140753461428238) (lf 3293463) (lf 3293463))) (node (node (lf 57727112241161) (lf 954855485616750608) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9298113871936450363438) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1130531062973005892) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 114361021677590) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 8560172038198548529174) (lf 548871)) (node (lf 97318121808009) (lf 783720896249823248) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 9298167915131978907694) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 1130538759554515012) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740061023700435124228) (lf 107213926793232) (lf 108863462883366) (lf 9740061023700435124228)) (node (lf 8781505959783715651726) (lf 7379454321087469649950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 136905641074869) (lf 936838891573641224) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 149534722342924) (lf 1134999476013858856) (lf 8560181070686570725444) (lf 149534722342924)) (node (lf 4362526761) (lf 6641602578033813061672) (lf 4362526761) (lf 4362526761)) (node (lf 2056413) (lf 96767426265100) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 140746883907596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 156136825651220) (lf 918841539252813888) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292335) (lf 7084360466799689891884) (lf 12819292335) (lf 12819292335)) (node (lf 1597603) (lf 90170355662884) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 936831195797438484) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3490145) (lf 9076861016248450646038) (lf 1597587)) (node (lf 11745452171) (lf 963865983540641808) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 129756331991148) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11476770955) (lf 123156241842192) (lf 1044943972181000230) (lf 11476770955)) (node (lf 12148170899) (lf 9150359766565317345310) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 9298167929425630068808) (lf 121510330671253) (lf 121510330671253)) (node (lf 113038991888536552793096246) (lf 114361021562888) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5704687637) (lf 1116999921515298860) (lf 140753461870660) (lf 5704687637)) (node (lf 1414164371881738282) (lf 6715425583125804515368) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794717) (lf 96767426281486) (lf 794717) (lf 794717)) (node (lf 141304157634784) (lf 1098992667683880972) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1843359) (lf 1117002671837872200) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130538757407031332) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 130851816128532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 130853696208932) (lf 13221568645)) (node (lf 130303739125925) (lf 963870381587218448) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 130857722667116) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 864777994370547742) (lf 140753326932006) (lf 112711552835723)) (node (lf 99517816152213) (lf 9297969747952281223198) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1130481580922486792) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147509) (lf 1044949471886901256) (lf 8121147509) (lf 8121147509))) (node (node (lf 10256777031044682629126) (lf 1135002774548742190) (lf 1153056757825585222) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 7822284270745919422504) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 85222083575828) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 7231862345302922264590) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 1117010366271782998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 8264952088618760306734) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 138005084799014) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 1107999867475509268) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 1062963872275464228) (lf 2617434119)) (node (lf 1433647) (lf 954875276826345488) (lf 1433647) (lf 1433647)) (node (lf 5033746447) (lf 8265105215404137693238) (lf 5033746447) (lf 5033746447)) (node (lf 68727329169461) (lf 1152998479547695112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750411) (lf 783718705078321192) (lf 129756332163180) (lf 25840603750411)) (node (lf 4228309031) (lf 9150485867354883948574) (lf 4228309031) (lf 4228309031)) (node (lf 8120967255) (lf 1044920334828765192) (lf 8120967255) (lf 8120967255)) (node (lf 136905708437736) (lf 792714907673067532) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 100615985488007) (lf 900819991971561526) (lf 9076897090125446414440) (lf 100615985488007)) (node (lf 16980091061) (lf 8265096200508301541416) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 1130493676490096662) (lf 942147) (lf 942147)) (node (lf 3408145) (lf 1071964472983715854) (lf 3408145) (lf 3408145))) (node (node (lf 56628540153895) (lf 918821190502694928) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575462789314) (lf 9298023799943902789678) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108474212521) (lf 134152231018612) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195205) (lf 9076536757075279380502) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 936857584211116054) (lf 1138821)) (node (lf 96768365985928) (lf 900814488306286608) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912455614601) (lf 7822239241346715402292) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 138002669551686) (lf 7315497005) (lf 7315497005))) (node (node (lf 9740205152083120300038) (lf 100066497314832) (lf 134152230699046) (lf 9740205152083120300038)) (node (lf 106114751783085) (lf 8264898036627138740254) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 8265105220901695832128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 9076536749378697986056) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 130855843954756) (lf 1543675923)) (node (lf 8120705077) (lf 7527046293573482151976) (lf 8120705077) (lf 8120705077)) (node (lf 2056415) (lf 138002669076492) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 1062946278478807052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288063580368977934) (lf 1008911880586788928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 9150395803058917769260) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 7231862348601457147924) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 882795691481808932) (lf 1409359877)) (node (lf 24741897609229) (lf 864790088797028368) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 9298059832039456702516) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 138005085552756) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624500363) (lf 136352529055760) (lf 140750776483878) (lf 13624500363)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 9298113888429124780108) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775440055) (lf 1107982274484158472) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117110136283283) (lf 819750800632234030) (lf 1062963874557165638) (lf 117110136283283)) (node (lf 1548443) (lf 7896017203845363302440) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 114359612325902) (lf 8389369933) (lf 8389369933)) (node (lf 141303889002688) (lf 1153049057351761932) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1335331) (lf 1008918477656555596) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 7822320301741961707564) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 16845766694) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 114361021661204) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3162487) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 130304007577765) (lf 900825483422728208) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 9298023804341949300790) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 1108015261108060268) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891447050372) (lf 954852741804097566) (lf 1108019656671526950) (lf 918828891447050372)) (node (lf 134702859460773) (lf 8264961087021922041886) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068439) (lf 738675560167014408) (lf 135804653068439) (lf 135804653068439)) (node (lf 991351) (lf 140751448113160) (lf 991351) (lf 991351))) (node (node (lf 10671546515) (lf 900818892459933748) (lf 1108013065641574504) (lf 10671546515)) (node (lf 532541) (lf 7527172394363048755240) (lf 532541) (lf 532541)) (node (lf 15101321425) (lf 1130511268542185492) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 891790796242862094) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 1117015865977405536) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 7527091332868290822190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996358) (lf 107763951951940) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3440955) (lf 1153049057888632852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 140751448342564) (lf 10134560903)) (node (lf 1360121175480811558) (lf 1008922871206674448) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 22414934030) (lf 9298276005921082507318) (lf 22414934030) (lf 22414934030)) (node (lf 112434676557187076642734132) (lf 8707529810309797806088) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 81604190059559036492267526) (lf 864783498371137576) (lf 1108013063494090856) (lf 81604190059559036492267526)) (node (lf 65424633258007) (lf 9150503881753393463326) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120868937) (lf 138004682309640) (lf 8120868937) (lf 8120868937)) (node (lf 2056435) (lf 936831195260567564) (lf 2056435) (lf 2056435))) (node (node (lf 1237141) (lf 954870335600754742) (lf 9076897092324469669996) (lf 1237141)) (node (lf 4362592303) (lf 9150548923247225389096) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 138000521674774) (lf 1990885) (lf 1990885)) (node (lf 3358995) (lf 1153030365788028942) (lf 3358995) (lf 3358995))) (node (node (lf 88859811120685952352403462) (lf 1116979577059786768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 9298059828740921819182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 17181311131) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 891795194289373206) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1153030366324899862) (lf 1138823)) (node (lf 127555161366664) (lf 1008900880973791248) (lf 127555161366664) (lf 127555161366664)) (node (lf 128106595131529) (lf 7379562419573154644020) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1130533262130511942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342520453) (lf 109955994902544) (lf 114362363183142) (lf 11342520453)) (node (lf 97318457409704) (lf 6641602572536254922782) (lf 97318457409704) (lf 97318457409704)) (node (lf 7852433477) (lf 9298167925027583557696) (lf 7852433477) (lf 7852433477)) (node (lf 9150688575524852891828) (lf 114358336405512) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12013723795) (lf 878307491996762156) (lf 8707908145663846449220) (lf 12013723795)) (node (lf 1405189058732671028) (lf 9150359772062875484200) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1728667) (lf 138004682342412) (lf 1728667) (lf 1728667)) (node (lf 25636552766) (lf 8560172032700990390284) (lf 25636552766) (lf 25636552766))) (node (node (lf 10671546511) (lf 1135012670153392192) (lf 10671546511) (lf 10671546511)) (node (lf 12953559217) (lf 7527091331768779194412) (lf 12953559217) (lf 12953559217)) (node (lf 7315693637) (lf 114360216412196) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8707601874500905631764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 1062939679260983332) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 963869282075574288) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 8265096207105371308084) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 17181925584) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020005387) (lf 878294296917508126) (lf 135253889826854) (lf 3020005387)) (node (lf 3557187605) (lf 8264925058224903012382) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 1117028513516142806) (lf 8560172030501967134728) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 117110136283269) (lf 954858789453594670) (lf 140751448621126) (lf 117110136283269)) (node (lf 1564827) (lf 7084369471799921393704) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 138004682358798) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 666610812726706190) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 963886879429279828) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 9150503889449974857772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 138001997414438) (lf 7986815079) (lf 7986815079)) (node (lf 3408175) (lf 140749300727828) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3342711) (lf 1071964474460110884) (lf 1105927)) (node (lf 130304812884133) (lf 1008911876090232848) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9150485880549023481910) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 138005220016246) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 114362364067908) (lf 1171471)) (node (lf 1098981675319574692) (lf 7527136360068471586846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951382) (lf 96767426232328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991337) (lf 9003074032256896827400) (lf 991337) (lf 991337))) (node (node (lf 12282224791) (lf 963869287243235380) (lf 140753327751276) (lf 12282224791)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 1062934734143586324) (lf 17248821457) (lf 17248821457)) (node (lf 3293449) (lf 1107963581577871374) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1135043458626453624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9150404811357684154414) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 13960085659) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 9076897043945958047764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 1153049058962374692) (lf 13355901063)) (node (lf 97318524510351) (lf 1117010363385823248) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027423944) (lf 8265042170506912530496) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576213) (lf 7231799291609604079624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86871016292486) (lf 918826693899681832) (lf 140753327489132) (lf 86871016292486)) (node (lf 135252682399922) (lf 9150539910550412492830) (lf 135252682399922) (lf 135252682399922)) (node (lf 1549304248285167688) (lf 140747891343368) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1711436585663037500) (lf 7231862344203410636812) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10067542152) (lf 1008913531129298998) (lf 140753999085686) (lf 10067542152)) (node (lf 4228309023) (lf 9298275998224501112872) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1130531059885998102) (lf 1990887) (lf 1990887)) (node (lf 3162391) (lf 140751448162318) (lf 3162391) (lf 3162391))) (node (node (lf 57727112241189) (lf 819747494782369808) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9298077843139431333934) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 114362363895876) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 140747554996246) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 8707908120375079010326) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 819750793317302288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 8265006135112823734324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 140750777180230) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1138699) (lf 112163272884240) (lf 1098986069003108390) (lf 1138699)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 9298113886230101524552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147507) (lf 1098953083654029320) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 918841537910636588) (lf 9003074065242245660740) (lf 1220629)) (node (lf 516157) (lf 7822203205952626606120) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 140754333827084) (lf 1810525) (lf 1810525)) (node (lf 141304224751841) (lf 1153030365653811212) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14966579343) (lf 954873085252239432) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 9297978762848117375020) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1130533259848810532) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 882786895388786708) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 882802294994272292) (lf 4630814725)) (node (lf 97318390292645) (lf 864791188308672528) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 9150593965840568942644) (lf 114912724082885) (lf 114912724082885)) (node (lf 3014764) (lf 1130537662458789992) (lf 3014764) (lf 3014764))) (node (node (lf 5167521805) (lf 878297595452440606) (lf 1108013059601661990) (lf 5167521805)) (node (lf 7852171301) (lf 7822230222052832739358) (lf 7852171301) (lf 7852171301)) (node (lf 7986667543) (lf 9298276022413756923988) (lf 7986667543) (lf 7986667543)) (node (lf 1117028512710705334) (lf 936857583271591944) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47830836371475) (lf 1008901984982138926) (lf 9076861042636729712710) (lf 47830836371475)) (node (lf 2056371) (lf 9150404808059149271080) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 698140415546802196) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 792716007318929422) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 1117009266760155220) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 9150593961442522431532) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 129752774836262) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 8560181044298291658772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 954873077803057168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 9150503894947532996662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 140754334679156) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973575) (lf 1134996726899245086) (lf 1044943977013116998) (lf 1140973575)) (node (lf 1098981675319459988) (lf 9150449838557864919070) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510272597) (lf 891797947497889800) (lf 6510272597) (lf 6510272597)) (node (lf 141303956283625) (lf 9076897037348888281096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 1116991674574110772) (lf 140753864622196) (lf 14429905047)) (node (lf 12953559221) (lf 8265060171711282511912) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 1130538756333289492) (lf 827459) (lf 827459)) (node (lf 3244301) (lf 130853696028686) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 810734797835190288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 7822284274044454305838) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 129754184507500) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 7231862349700968775702) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133315338247) (lf 107212987154448) (lf 140753461608484) (lf 40133315338247)) (node (lf 131404458745999) (lf 1135043453861691408) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 8707538817509052563464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206178758790) (lf 954870334661230632) (lf 1108019660563857524) (lf 783713206178758790)) (node (lf 1107989974220161174) (lf 9298122870339612098590) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 190221686292554) (lf 1130484879725854732) (lf 190221686292554) (lf 190221686292554)) (node (lf 141304224719085) (lf 96766418796556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4093812749) (lf 1135007172595253302) (lf 4093812749) (lf 4093812749)) (node (lf 516127) (lf 7822203208151649861676) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 1107970730551590934) (lf 1925315) (lf 1925315)) (node (lf 3326231) (lf 675621310516346900) (lf 3326231) (lf 3326231))) (node (node (lf 2751766537) (lf 963862685005709328) (lf 2751766537) (lf 2751766537)) (node (lf 7047028805) (lf 8265105211006091182126) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023324234301610) (lf 1062957274601717828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 1044931880640380950) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p40730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc2c452998d421c5294bc3510a4a4a562a58391104e20a43ef529384420a3c14352918dda14f433f8712a51f126c0c347118a7e1c42946c6ed0e1e1c4432685a90b111ce602883ce8e6f002c39c873687df01dc1f752778a961c6c92fd1951041001e003800124bd0fbe1d584d10b9a0fba877c6cf21dd49b62d283cca4d7164c0e24ff587360a6a03fc07f00b6017402c8feb1e7a3fd413e8632a4c71bfc90b50a5881a17ca7a7c2d3027101fe02e805f00fe429403f805d00be01647a79087032e42bc1cd92338aae06b2907c4a1094a14728d7c549035942d61c78298a11b12441e94f518d4e15742ed4d23803e03da03fc05d00b2423403f8d231ea13d5615683469e6f14ec2304d23a16a498a03fc05d00b2015c8d7807f0d9e1b5c7ab8f5309a23cda03fd1af00fe348a7a6c6870dcd3cde1d5840d0b8e0fb2691c05900ba0eac02b8f5507dd01fe02c805d235e05bc79b8d231a4a01fc02b84b7241e49dc7a651afa11a0eac8d7807d00b6017402c807b00ae065c93180f724b249849028279001e007c010923324da49ac1f785cd0dae1b3c85f526b82be49ac541851f0aa62cf4945c74f032149b693083ab042a0a44146926d24d60fbc945816ca4d7133426884c70a3a36f43658dc8a467015c0cb80f70042007c007908d24c609f413c816f075646bc03e807f00ba4a3493583ef07d205b42b585cd080e0bdc15281e1213a3e9c9199038a4d7015c930819709a2057c59f86e9073649b4935528d80ae065c07b8021001e4234931827924c20eac8d7807f00ba01ec10a8291051a49b4935815f07de4a2e2b585cd03c64a2615282f6a4d7015c0cb80f7003e4814930925902de05b425b84cd09a2131c28e926b035a101c2ab86e918ad49b62a981aca4d736cc9078d48a11b05bc1d5807f00ba016402b90891f3a49ac930908b0dae483c84684b724d94a1e1a88390a29f1b5c367914ea50b499c3e2481186ce0da40f1473d8e7a204427b5283845a0a62919c59f000e000424c82bd077648cc18c5281869a464293fc38f03591f1e41d87c6a4fb0ea40db8053005149ee241851ca4f30b241678346a4ef101c93ac3ab24a60fa42b58575099a131c93a851d087e10cc00783d0a4eb154c2258474a16b09f485a4f558b963d52935c3ab210a36b47a58daf080e065c07b925924a60fa4007856b099a131c1e883d30a76147269bc005000249aa3b9c85d0ee5212e1af81ac8e831d044254d359a6e34d428e5273a4ce20ca938c5b300a60f42937c81f0fd549b62e583eea41f1264907526b8252482427b5269901e499e42e8796a4cb12dc27b5263832e03ea930c40d0f3f171c92947458e8a1e7a058c17d0161483e05f920ea4bf13dc90583baa4bb20d492dc83b1021496605680f6a4af0b0461c525587560fa2929c3ab07d549462e58282a35f0de402c805f235d493e16485b10ca21a62926c1cd0051492e23c9088a493172c3165241803e05b23c6d2410f19491e23592458e921e423a7c74f0f1946be237871b100f46bc40352438bee18b2920c86d104148fe0968133005148f629d84ac9007149c235874f100548ee1d583eea473487c2a55237834a2a3a91ac1a5154948ce3f3885d0f8948c629b847108b948be0d28c968ebf21443af522d90da200a3bac83b0ee948ae3268690a45314dc22e5209a4121dca913c53906ce48963768710a44721743f352218ed6208a3a4c749100d1ec643187b0a43f2184411474f8e9e4876410854aa4370a441ce52198fd6207c3ce52178a7e118a90ac36123b1484e3008642a42317a4212520f800e00041db920d89ee482e3f3920990ba203a3c1c54b10461d1e3a38783030d481e3f3885d106548160bc817d01ed480e33183570df1480635191f890d7479c31f47bd90d621b43de51ff84420a0a8fec5c50bd547ee110861d039e09722fac56b0d7117ce2f9856b0be947e62eb91eaa3ef15dc2be862ca3eb15ac2b6862ca3e71e2443351f1816647be30091d8a3db172435c51eb8e2a47a632091e790d621b441e51e5a382183443291e38c7e21063a48840a3830d648e051e1a32a217a8e6c3552399477e17f91dd86760a2a8edc1b903760d1a8ecc22104c1475e217851ca3ab1bb41b4861f0e25474e2eb8640a3a301b404e800f01ed473e03980f6a39b14cc33186f88f571f6c3b5c8630f051d2e3a5876a8e6b1cd43d5821ea397072c1b2825aa3930eb41d7851c9133227444c8028a38f03240ea8262a38b047c32d84aea387183411d51c18a66183437d51bf854a46f28d1c0e3234546f61108365068d46ee2998186a37303b44f251b784c2072c14d51b58a661be28d9c5af07a546c63ca863590b61e82319c6330aea18d23f0c0e3233903ee07d801701f91d363a687e0905b1cd44168568a35b46b438d51af908621ca8d6c8730f73210c3dc51ab87061ca23dac86d0f6946a624184aea34f18fc37d883f10c3218c43051a580da03da8d1c371072206548d0c7d9233f21b43c6519d86fe466e38d9199832a465e43a879390521e4a8cac86d10d5464e1b2825ca3230dcc8c7c71b231b0e448c5c86b10da1f628c4c36f230f0d3c1c880bd0fbe06243c4c74b0f11461605e81892307041c8c0c78310c61d9a5dbd181176e02fc50c5181817a030c535517f8a4e0d3c0c3517d86e2064a8bdc42d08b5) (ReplayFast.packedGroup 6 0x165602f90670b2a41ac04887590fae1fe49b6906d0c9a1d643ab87d7103e1fe43d3937320650ee695d83b8a74310242f747098fae215a121c6210c4a1c24121539f903e21523f5c5c50bd91d063a087ea909f216c427539b8b4a41429c2c0a501f1090602480a70482032a9bfc56f0bd94d3600f80d2a57707e481943b9a0ca0ee49bf93850d86168404887530eb21d5c42e87d7103e1f9c40a87a7206606cc02e926520d61b6c9cd906ca4cb171c932840920a20e84019934ca4cb0eac1f6926509224aea9c2d38520da02443ab881f0f4e40cc9cec1b300ba4e6e2df92d88123023c0008090a70b40cc02e808f0ea61d5c42e881f0fce1e9c3e49395270a01740d985c70b420c640f682b30aca1afc8289399881217aa9c2c5c70b421b54837906b12f617ac248840920a24e061d0803307754dfe1dc906520b6017c81981b30b824b6c2e2937d811e1d5c40f87a703d6099c83493798bee18c29b7c5c1036607ac13385c526e615f43189068a6a34d44310497b8c9a1bfc34843b9a0ca419c9b7903300ba171c1d5808f0ea61d5c42e881f0fce1e9c1dc897b05d20bac7f1906d09a24df24bdc1b303da1dde2df936920d90ee69bc805d011e1d4c42e87e70eae207c3d393970f920ee47f1877705d641b4268938a8eef01740d981ed12f60c6462b85bf0566102483686bf20a10ee602e808f0ea621743f38757103e1e9c9cb875110b61ddc3e487590fae2054174831905660ee29bcc05d011e1d4c42e87e70eae207c3d393970f9206cc2e382e1270207b418c8fe30aca16fc159906d26fe4e1435f9378a72f017436186cf20da4e449cac2e105d24e2c9c9c4d11fc54e460d981e904ce18cc83452bb892e126c82892bb1f254e3e3b5878ea71b08a41a3538b8b8e0eac1f686bd08121934828937b20d54e26828938788120faa965d2cb0fcd4e161d5815f07d94e0e1598138a7030b8402d808f0ea61d643ab875110ba1f5c40f885b0fce20543e4877706360c6415983b926fe41b425f84f709f20534290837124ed4dfe2e383ab0d624df636d83ed20d61024828937b80664d3a1dcc05b00f64df482883a100660eec1dc86bf0922126421b906d1f263be425f804926f6052a9bec13b0b8e0eac20483ed096e05dc27b814b00a212449bdc10d02711afe01983bb269e124483585a30d7d4de62049050a6ef06cc2df82f103d94dd60d985c103d94dc60d982e903da4dc43d05373874606cc2e081ed07ba0b8425b86bca5b7416c02f906d25b64db29b8c85b0ea2023a9b7d05b2066017c1d185c1011e1d643eb87f907ba06cc3ab881f0f4e07ac0f682e1096e4db4836826726b241a29b6c3a30b7a12ec1ee536b80a205da9b4c6dd20dd4d9e1598318a62306cc988536585d21b4c1609363a54a21429b0c5bb05d21b5c42892c926b509461288241068d4d7e40f87a6a6bb143422d535b8b1a176a9acc5c90d8218de2be8636a6af4ac44185355805e05bc7c953538c464d462be8690a69f0e842cd934d892e0eea95fc18d0eaa023404780e3267e4b7c7a444db8756102c95f44d989b2142c26d534b8906135a9a4c64d0b5e16229a3c1751f254d1624c83baa3670ea48d9534380b6052c001808ca6830124972533f806200b477c533d87460f740a393250fe94cee2de84c307b94ce6989805f266f20dc0469335903e1d5a17ec5cd00e20fb217dc2fb06660bf2954c1b1255121460d9932e8ec721443b15333836607e40f59331a59e0232997c5bb00ce07b2996c3ab07cd4cae0d9810f05d207b4994c14b264f1e94992c83b0ef50b7e03a83ea85b70b7c19582daa6470dfc990c719263f465c0c9531d82b2151c26b531b882616942f54b919722308c1ad8b8697230d441a5834d17211a6e0db804b03b51a5607180e5150118ae34d856f0d29189e315856d0c4d4c66238853708c94c5e43287b390861eca98ac6630cca3232989c5b90bb54c463d080e503d54c3e36c906ea61b16cc0f1530b89461472984c0a501954c1e3268692a60b19342d78692818303047915303870e0bd2980c58500514bfe36b86d522994bf60728f72a5f746b413952f98fae20e2796c6d70daa3cb20e2c1b1006e08cc0e252f78c9a47b297ac0a501e94bce05280cea5e31bb439552ef8a1e0d1a35fc64d0d2d1aee35d85770d7d4a4e1c19292a5db03e411180a504c54bae1d485350a6e0f52974c8770fab0c9c3f187d48f8321643e052e784ba099411180cca5cb029406652e382fa0332970c4850cb1211e42e8846a5bf029407b50ef8dae43ba96ec1b9044600a296dd2c5011d4b6617581eca5af006c2c452d5874601ac1ee52d38f36212641d8848a5a30a941a352cf8c6a1d42966d2cd147a198451a52cd8cc6199453947978f2e4b2e42e8752a59318d441852c781164b163f7885b0ea1348e00c8d22a587088414052c1857a357295fc04707a54af62c486ef0ca6147295dc05107a54ae62e185eca56f06c490c81c8a56b149437a52b387420ee2958c85b0fdd4abe1758b38a55b06c40e252ab8b8617aa327c6ef0c9d090e12183468c9f193c28e52a9857a164c01d81c6a54f16441ff85daa54b0c643d0885b0f854a8e11080ab01e94a86346870ea53f10a4291843a81ab05642a381a281a3034400780d4a53b14ec1df845ca5370dec0768194a50f0dbc94346898d12)) (q (ReplayFast.packedGroup 6 0x1a4a31bc6370d6d4236253930aa0d3014404785db26b6162c2c7906720d61934254934907aa184c987869090af3a1c04786d70ba2416c211805f10ae3f8c846906d20664be40d9808f0b721d643ab87d7103e20e43d3935b03d6419c1339068a11b017c04785b90dae4db425d87f70fde268440f885b106e1d4440685db254e023427b858b20a200ac84648579d0e416c02f93c28eff1b34176877f0b6e215a1ddc3a107754f460d981eca73f06cc2dd939ea79b0d9c1a35069a0d217249bc53678202022a7a8c2e126cd25ee2d4897a90af20e442b8f508eff1f5c3ac877f26854e2e2c786d126254d56017808ca5f34d5404650658bf214726ccd2f90eb1365e265938a87d70eac03b84d107d90f9e033932a87a714ec257408fa79a41942e3808f07e20eac1e9807107d50f4e81993cd0756023c1f890651d0e01740fc93d1001a01dc7f182e907ce41b42df84bf08022154995905120d63e4c2d284a907a50f9e9e8801b001a4f4c7439065279a171c1d5808f07e236646cb840120a216941e983d10a760f9c26284cb0d521474216858887cf4f341d59065011e0fc41f353d39d0e023c83293d30b4a100482853d3a79a41942e3808f07e217aa42ac1f900ba16fc3648854a7a34f3404783f10f3e41929e6d065279a170c83453cda79a3a1c82d808f07e241941f99051208616949e7c20d0bdd4f3682d83fb011d4f2e16086c927214f1e2cd849d0cd94e460fc934785d64a9496c476190b61d82994c05f021e3d2617884c326524dd23e5d32b268d1dee43687cb064d1dde3bd883b0ea9023e832808f1e9240cc0388e8700ee3f8c02b801d27221ddc9e343e78b8e0f9a9e4c5e50b114f1e17481f90366171c0f687a10f4a216c41d87510ef602349a18033096e414420483e6a72340cc0fc8fe305d24e648288033011a1d5c40f87a727214e662e393989e93023c7a49064a78b043c9dfc499007a04a29dac64d0d6d3d2682d8f49206617040378fe305d20e8c02b93b48fe712f43f953698c8e4afa7a4ce8720b6015c9df807302aa05740ad903303f24c4483693691d0e07e47a4931120da171435e864d20d61b540b7906b0b823e4c16d802f05822b140769332a78712f481987f387461fca9e0c36705a94efe7f18e8720b60e8c02b84bd20661fce0fc85c10fe649061749374811f41940478e87277a49023f3c3a10fcd4ede03385bf265549060478e8720b649049db9032a77b0eac2e3841107d5215696c86470e131a9c38487a8896b1ac417d44b18962140c25a47e7893200f427b880f1026217440f87e710aa0eec2ae86a6a62301ac98853bb86c2096a9dcc77f0fae20529dbc2e90b8201a41d193b5897a0f743fa883b0ef6052c0879346a7671ac426c53ab87520f4a3f9d35f07b91d8e3b187f2a737144c28684d2a7130cec14052bb84ce0a5a920c1731fc51afe2d185f081fb12f41ee408fa0ca03f40474561a48203d207ed2bb01f91156024813881fb1afc07e93890b8e0eac22a85610ab640cc02e808d0eae207c3d392d903da41b49c986db07da41ac204859b20a13be625f86a68d7f03f49c4845525761afc77c807f011a40cc3ab881f0f4e4ebc96c8fe3275641b235fd3b31fc64e6c02c86bea737115407e93b31fc64eac8369389011a1d5c40f87a727351afe35f8f48a7574e242e383ab0ac2156c26883ed081241442cd906b0c9a1af4170903300ba4eaa9d9c45501fa4e2402d808d0eae207c3d39033275f15842ad939f85d207b29cbc3a9009a4e5a95fc7f7273e1a9a07ed2bb20b611542b0855b20664afc07e5311a6da4d7c96c40fd80be023499987570ea2099c40f885b0f4e4c440f68f4905d24ebc07e536f893619b222ad2bb08aa499602e903288ab4dbc82d938908aa02343ab881f0f4e49949d8d06d27374b6481952658eb21f5c40a875310ba1f9c9c486c30db641ac932934f27354dbe22a805f26d241b49b79032a7270bac174939320d94dbe175937526de1ea29d7c1971fc54eb63f3849910ba203c27d4455a57611529c3c10f0295115622a805b00b201fc7f18f490d7e3be222ad033270e416c22a906d27124cc496cc5bf03664b629d5d33103d94e262e383ab27114ea62bc857b00514e1e02f845520da40cc9d38fe326aa115402f938701194e9e1d182f126764dd49afd35f0fed4e1e836875926df1f5c3fc93708d7f065c96f4455a0664dbc82d84550d7d4dbe819805d270e1d643ab87d7103e1fe43d3936ea74b1f9c42e875301194e8e1d585a1009a10249cbc45707a14e5602d808c88ab0eac2e28d991b2e00ac019933f20a2169420483ed07a21314265844788aa111c28e46bf80ba02343a9875710ba207c3f387a70f924e5c9ca805d036617140f683190aca0acc35f9051273316949cc538980664e229c5c4c50a394e1e02e808d257f000c95f93551fc54afe2e0805d05d212f40a5933d0ef620ec95f459584ce03e21dcc0490199023e83283b9257615842ad808f26d216529b8c05f26d916562b0855b0b2a023e836903300ba023c3ab881f0f4e4b6296dc6ff0e5116562ad85950ac240cc02e808f0ea61d5c42e881f0fce1e9c0f682e1271613449b88fe28b2b4b6c2ca537d85660e3c18a4595a0b640cc02f85950ac2156c9be4595a0ce165c82883a90b2a171c9c34595a0b6165496dc5c525b5) (q (ReplayFast.packedGroup 6 0x164c2ed5415881e4552a09c59128231b5c2ed53dfa55a4acc11693dea70b09f49c2540f8b7607f40f5446580ba07f49aa445f88be141423243b7807a0eda2cac5c100d618d42ca81ea94ef29dc53d84df14e14f0e25e93c2a81b0e6c0d640fd80d203f2a05c6710b111f9e36787e6a8130e041ce54078f661dc2a02c4bd280705cc7ee5401854a0b529ffc2ad24d908a61148588a7fb1a1c34283d4a7f712a41ea53a7a74e3f829fcc68709554fde36e904ca7eb47d495c53f38b4217b27edc4bd1fb5470e2e083a300c606cc087803d0e6e03648e143b789320eda9f8c4bd270d4fbe2d193ed8b8a1b6c2f653eba4b61fd29f3d36d09764f9a9f4d1f70d814f9e3fa925b09f14f962e5923aa7c7019c83453ada75a205a9f0c5350959416e32686d920b54f7e21a80cea7bb14dc22d53db8b221b5c0f6412f825e04729ecc58f0da6176a9ebc59b07754f5625f904aa7a7011c9e5c5a507a14f0e25d8fe6a77312f41f353b58b8a1b6c9da53b18a764ebe256851308b94e9e25e84bf20c14e7e1e883cf0b5e12ba9cbc1b305d241a40fd81ed0f46157c39b539381421cda573c4a923652b2e5438acb06162b9a9c8c07124a94e2e038928ea6eb170c2f7537382ea12ba9b8c42f0161364e6c98d950a394d96992800aa3bf0e1c8ef53618b4217ba9a9c7330fc94d269af92e0a67f16842f5533d8dd61934374533b8b560f42955d1f525554ce68fb905aa6670b84360532fa4ca07aa993d04503f640b2950c77500154a3e2e383eca4d71b5c42b524180d64dca121c5a9048547ee293928e8233472408c51c380d24cf28c2c05d266540ce1fe93389e930d648c249058b76241231bc5c90c6d25ee02e939090db01ac7a447f380d61fca431c1fb26c121761ad91c290b70ea4819485987f24e2a42ac5c3279d214e1758854908701749e5483b80ce4eba417c3a9269120a603593a6904f0e8c99d481f80d6490240ec1b124d5206e37692a0838706c40e141c9836207220e0c1b10381071e0d881c6876b0e841da43b787420eda1dec3a1077907be0d981ee83d306cc0f443dd87460f720f5c1b303d5206614691fa902f0ffc99f47e38db225ea3c5c7e30f151db63f1876c8f9f20a43e748099052209a3ebc82910111d0e3eb87428eb31f5c3ac473f903e1cfa409c81f10251fde40f87f68efb207c3be47ff90861ffa3b4c8430ed11cee42c873a8f7f21643df47cd90c61f323b7c8630edd1ff643187fc8fa321b43e8411190da04423e9c83b10a51d7642e875c8e67216c3994569905e15a227fc81d09fd1f4640b84fe8f9f206c27f47cd903213fa193c7d3064d1eb63e783268ee31f44193476f8f9a0c9a10fc7ad043d04463b781108e771dc4088400b8e76002a399c73300151cfe39f800a8e871d0c005530d8dfe16a49a952f98b964cb2970c06b26e90bf61d582fca5530fec9b842df87560b7a938c1b7261949b637792e0838b16640e240d582f20352388c6ed0e21475610092a88e730ea439c4811836e20428dac3a924d904760bd811c8cb31bbc32c4433875a10ca0f1c1b703c507860db81e083bb06dc0ee41df836e077a1e7c3a9079d0f561d483d48bff1bc42ff470f8dda1c3a386c6ed0e191c2e376870a87db0eac1f642b183760ac2247c3af091d076e0db81da834705e40d147138dda1c4a836c35d23690f461d483d0879b0ea41e643eb8b9a0faa828c3a924e1410e29f91d4a067113c1e84fe386760cd417b46bd8906134a047c6bd02e6023a7c9c14f0051215e1ff904284cb1cbc33f872c83db16ec0d9885703d9097e12f832d04c920e620592528f9713fc19392f910351ea603381b3270e4c9c997477f87fe1dfa27bc5cd24a50fa61d584b707d1023e35e8fe32066019c7c9808f0b7613dc0fd83f10f960eac83686bc89ef3f8c7c983ab0d7a023c36b9033036616ec0fd82e9265e1ea43eb881510724a9c2ed90510b16102c26d849109ee41b625b84bf05fa41b29a2c07124a54cfe01e877ea66f01c4995c5cb24a54c3e2fb8620a61716ac9cb51bf870e46fa97cc8290fa549963eb87a8a0d307ec9cf4f938d7a05d47c95067885e118282dc5c90d6d3e4e7c9808f20b616e481981fb20d2419a837c38f063941a60b986bca0cf3f8c25e932aa08700f495392070efd3a1e0fd9364920b07ec36692d910af4b242ed47ef8e6e1fc235ec08f1d0e081435e47a1a772052a35ece87011e101435e477f874216449a247578066023235ece8724ca1d5c0b786bd011e1b5c3f78e871fc61dfc83689050b9a1d5c1d587a110ae16ec8194857811e215c83490508f43023c7f1883110b61e849cf9032920b023c2e89033042a4e4c48286b111d91d5e3f78e870d7a3e4c9aa8757103e1e9c0bb84d127611fbe743808f0dae1af425b85d120b6108c1d185b900be0f7442b87f70fde414440f885b106e1d442ed935b011a162c8339397267d03f61d180fc8d7b410c0b786bc90af00cc99b92a68d7b3a1c819805d011e16ec42b86d71f264d543ab881f0f4e4b6483685cd0d790466327851d0232123a821ce87011e1b5c82185d11fc6016c819821505d24e7c9b087a120ce216c3a887c3011a0c6c99f838f20d7095414e477f897e1dfa7a8c1150a391af63ab881f0f921d643eb8839011e176c9ad858b0b1e419c835864d20de1b6437f86bd1ea2) (ReplayFast.packedGroup 6 0x1d4995475d80664e949a7473b805e4d54965877e8b2b12749eb40ab801e02ac93c81e08947511c251455f8b761b5c95344a3a2aa128c2ab91728947165476c8f7b22aa157c39d84a3224200cc8628059011a1d4431a816f204e1fcc834913f22ca103423d473ba89e128ea2384a2894f1dec3d7823a8947128c79884a70e764592253c4a709463cc42ca8ed91ef6016420290f522aa113c068824d2905129e3ae84a722c91d762518f310e7751cc8aa44a78ea218d486285951db23dec02c85bb094d128e2af8051218a3dec2ca8ed9094645940fe85bb0e762b9c8b7858f080a1b449b38d990bb51cee86285951db2128c8b285bb1ef607f41f893670ea218d402c84a7a7a243142af82e902de409a251c4a308264552251c55f0b2a3b64251913f07f643142e083a30b4a45b42e18f7b020202840168051023e06cc02c83d1086a17bc0f893670ea61d443ae87370c6a4ac406281eb25c203f41ee835904d209ac15184b90e761eb2251c5a50abe45b42e1805108124eac25184a70a1a1e7c996807709ad129e2af85a500a210249d584a7289245b42e180b31ca2393c230908d265a150c23d53b9805e1004a1850798096077a7e8c77b28a9157e2af93b921e9157e8aa940f0abe156c7e885951db243140fc802f03663dec02c90f5285602348c287530ea2099c134826b24ce18d414d829927a208b417181c120f209340e58f310142040439b817f02421dec51794558fb20e420e0c2bd038150ae87a8fd1281e162c2ca8ed9218a07e40178f7b22da0fc4a3b91650b8650ac2f787530ea20824933863520f2523c15e826728a9503e7e885951db243140fc802f1ef60164a339165281e1014046540fa18a519c8b285bb21ea3f442ca8ed903f23dec02c87530ea2499c31a91d5281e4f4483c826704d209ac1718299049a3cc40bf91e30ee1519e8aa90f51fa2165476c90c503f200bc7bd942b0ea61d449338635291a099ca47542b8b2a3b6402c9467011a04041f8942b1e61523e86285951db207e47bd805903d607a42e082e9227e409c2069464a91b0a6c14c8209045a4ab483c547d8b6651f2a45c6510561522602785b105a60782a43c04d079d52162d9805307a9520e83c803101195206319916ca8ff15f42b68696a6cf00b402c936680ff01fc048547d80a64eaaa3dc75128f34ac407e54778b2a101476c5423a846071aa3ac245068d51ce2d2841328dd51c60288ae6a8df013442d546d8b4a5122a35c751010d518615f9460a8d3168c36f85eaa8cf16540438ed8a8cb01dc3cf54638b3e4acaa26c5c7289951862ce81c6a8bf1d64046545d882617baa2dc13505b1516621685fea8af0a9417c5285a50a0c62a11d423025150ae2009121009a50aaa2ad2830381514e1339184a8a34b3c0f5544fa24216542008ed8a89b103416f544b8b8e17baa24c40907a1511e2ca8ed903f243123adc7330eb60312a22c03d057a071aa21c06705d24f42989c5b103c149ce01f83f5038e49cc9895441854a0e1c17c543f8a02135aa1ec56b24a550ee1b291d8a87304d48d4543782a60472a1ac5a703bd50ce01f859f28620af43f68745038d50c624c83baa85f0af48ea942da50a0c722cac59521e950ae2d2885aa853167c95692190775509e2d981e0a84b4ba438b45958b2a4312a0dc047082a0272a0bc5b303bd4d96087936502954e5e12681de8b2b05cc9cb9165204e165489f93bd80e24ef22cac1751fa2506c2ca8f7b00c6170407e84bd0fea4c941749386a72f07ec9cb541181fa12f439ec73d0fe91fbe08780a1006a0e8c3f780fca72f16eca0b941b0b2a3dec03181751fa2504483c80450dae215c89085b303be093479880a1006a05cc813810f272d50462c991d50b76499c4199410a82f506c0ba8fd103e20834103916520f216ec8ea9273282d507602281daa8370fc4a0d916507f244fc038932b22d9506e1f885951ef6018c0d981751fa20834a0e912107e644fc03885c7013a17bc02280410b4641e4798916f05860284a0d941f807a0e8408792a1278950761f885a510aa45b2a0ac0710f3d4ee61cd9172a4eb01c4208809c8b2b165493a916503f6431293ad2750832455293ac59503e201b404e804520f207cc8624595a77208348b2859522420ffc2ca91212772081c83c820d22ca5054021941e8b2b4ee404d80472772081c83c820d22ca165479880370b26431493a8fd115ce05c48b79027057e019c0e391b120d149d69dc820d22ca01b486286d7040e41e4a0e8e511c9e0af48ea879b24ce1f1c4198319282e0ba41fc902722aa49d489f54238eea1e6a9dcc06d02ea3f449dc91652842448401e9423008a41e42cf82bd038e1e6c3ba93c52835508e036809d07e25052a10c047082e02729dcd41d02ea3f4436b8857224201b4023809d081644fc9dc90c4a82b01b4a0a9165041a431404e8411227e4ee62e0817302ea409c9dc8fd0a83b16ec8625415a2aa505489f806d081e507404e54158b725052a0ec20720f24314a0e941f9fa247543ce926f102d50760b8902700ce0ba49ed4595a2aa0294036859503e2080483c824d01ee069414e5415a82a4ac407e941b82e6409aa0ac5911062504e36b93128b2b029403690c50b76506c1f89415082a44fc89085951062504aa0dd1730aae11eaa0cc27d01f1505e10390790dae)))) (q (q (ReplayFast.packedGroup 6 0x135425e9568aad7039455a55699b5a35b419b833d02f20bd41749567959a03845e94e1180da01d40398cd71ba636b46b687f387f61fca6fdc4d7272137ce6f983ff1c2137ce6f983f91bf538461f98e10aa9f16ac02384152a9d559625e89b8aac7038c67d556182f605f41d480470051297652e80c3141d557e0af8176aabb0fec2008df2aa43013ca9052c780be4b1c954555b8b8618b2aabc49711fd55162e4924280ff00b403f554380be0f72478cd072a86376c4788cd7005a0814202807f266a20dcaa255518b724a9aaa2c6d72a8a373c2af8dacaa8b05ec0be927d1b16164c2ed85bb1b5923c6aa18ddb0dae341c07f8341065e5544aab81b704b6362c6d68211006e164c10085bb11e2176c47188331062030c91195452566374c2058dceaaaf550c6ed80ff2aa2555c36b817b02fa00a41d483ab1b9e374c2c8817502e6352c6b684bd22a9555e02380450086373c6c58d4b040250caaa8c3ff2aa2555aaacc3a907561082aabc3f107fe55566e78dd72aa716acaa75551808e373a980c17b02fa160c980554f889a0f42aa6c05f2a9707fc046554983f20232aa3c3f10bdd55166d6806b0b8206dc6c5817b02f218d495880fd07ba35b425b816d05c207cc97053a982f605f49d45543aa7e03faaa0c4010ea61d4491192b126f64aa46f386db1bd554fea9f92431bc554fe2e18de2aa7b15d4314553b80be10043a9875124464ac49bd936d1bce19346f54e5185d62c9a0e2c4bb22c903fe07f8ddf1a0e54ec6e7804719ae07141f883fb080a54f20e2c04719ae014c6c5802b03fe39440e2553b9a0e377c07f802b0b2e54ec1198d8b008a013c66b8d4b08024ee43f68759017a022402e8dacaa7b54fc6ed553b8a12146c1d884631a0e377c21b80ff065e0d04130953d009e352c1d885090a2e54eaa9ec5090a360ec42318d071bbe10dc07f802b065e0d04130953d19ae362c21b859703fe0714587879d043249bc95983f107ee54fe3cf8dd2aa7b362c0218d4b057a0cbc19e82d5171554ee2568499176554e621b8403256554de07b8286aa6b54d40298047199d54d666d80451b1d247602d938681ff0cbc1a082610a3605ec284817d02f2377c68395371b1608cc48e846108c60ea4014857b117236b4a9c81f12a6a07146e987950b8201ac31a81eb04ce03fc0768d26aa7336b42bd857311c607dca2e8dda923b362c119817b02fa247421b8dd71b9e0ea401485731b5a0f4420a841319ae084c0fa88e2aa6f341c6ef832f0682098428d817b0a1205f40db927d0052118c6e78437123e02f444f491d82f605f448e891f005154d6929840b0812084a40dc53d06ce206a39ec4bb0e7a4db2a99c0c3031154c609a8176aa5f0ebc1d584d4aa5b16ac2d484aaaa57151c358816909ad54a637885fd0a39549e09b86870961549629387ccaa47120c256552185a60a22a8fc3a9075a116aa8ec52329cd546e33c868b0b114bee10e80e525f554662bb856b0d2d545e212841d0b8e48ea97dc37d25f55456293950caa27149ca869511a442152aa87c76d105508f6289850d09ad08e611e8321047154361ac80bd0311542e1c2872eaa1311ec22f5507a32a534a81bce8b20e207f481b47bd8f7a0b12144c5b103c50a1614483350509541634e82f6aa0720fc3204fe39fc60a0a8c5d18b0e3153e629c94f8aa03122c08e54ff86c64892a7ec50309ad53ee2d681dea957047ca5554f98e464892a7bc52f0df5129e10e84a6a9471a8ca5154f58d020b5aa78d4f104e553ce2d681dca9e31e4c3dd426d83ca09b2a77c1dd0b6216b438954ed86f21c62a75c21d047553a68ca871aa9cf10a421e54e58e3e538e340870ea9c30dcca5354df8c021c4aa6ec65b20d9536e1b98718a9b321a4a47463785ea0bdc0af8636a9af0d5c33386f8a9ab072c15382d4a9a70dfc38d54d1854a0b62a67c67f298953362868460a99716ac9d554c98d3a04ec17d54c78a261182a62c3690e3e14e438754c3885210e2a60c135095d52fe2d783d0a97b121c08e54bb83ea422aa5cc6a10e3152de12d94b58b5a0782a59c6ff04b952c60e582d6a95f210432054ad89061352a55c65b05b152a6214846c849309241a382b10ade4b12a53c86b0e354916922846ca7d317249f454a58d4a528e1509424a3330dfc8cc8718a9431734996549f900e11a2a4ec86f10c2480aa4dc71b100e11b2a4cc33b04b9525e24184aaa92b0cd412e54938166062aa48c52b0cc21be2a47c66120d952368f086f8a9071f3c43a54818d4a1c62a3bc37928cf1a8c38c5455a88e10eaa27c127031551268fa9374a88f1ffc3c3542b8b9a4d12a07c5b103b94f5e3ff843ca79b12bc9d0c4ab00a24cea9c5c5a90d264b162be862083b7013c0ed528582761a7417c52798b4e0772906c07724a945ce070916f832a45b60838e798ed21e4273ad16d1cf201ac0348e749cf345b474a80671cf145b602d805d00be3fba8b2c05d07f6170404692c507b9455624c803d241a0eea89fc5a7008a077a890c411271543d62d293a0a18b518415f928495cf168c57350698b46169488f5027807e518490c934e822b04540144f7b8b8207aa798c6970d220a949e64ed9832e158603985609ca31e7499a807e8947128c87a407f80fe0232251c4a322da09f4a4047b78ede1edc1394ae78b861eb636f85ec8eff) (q (ReplayFast.packedGroup 6 0x12ac24b826b012a05c40148d792a5e5592135ce27010605fc67581811c961b4409e8dff081e38542dc8591036e0fc40bd832f067a05f46ab803d2862215c3f281f1256203f46bc806f005215c416c81e08303020c713817f19d6103c70a85b9027a37fc36b81811aae215c0fd8dbe8303026ca44417f827a37fc2c885d1036e020c1f8817b02fa00cc0bf8e15075600a4abb80570e76355c046875324460eec9bd84911e9e392a0bfc13d00f6174404183d7084104f67138a5d1c4e020c20a8ceb082638e41028e270106105467587611aae04f46ce817d02f649f401684071c2a017c1d184131c7216e41f8808d0ea61d4431a92b12a8603f425c8d7900e634cc6df80a108ce06cc97081eb0e6e0a8c1358269030205fc3e54761827a36740298e2701061054675802d080e385402f84131c720fc40bd8761011a4cd441b88591c96216e2548f4e8ec3389c041841519d6104cabb413d9c4e020c20a8ceb005a389c041841519d6104c71c82030b26101c70a86d72065020e44b8761010634cc03a806d02791fbe2ce82c32845020e3b08897010635e40378077027b33ac1fd8e14810722646ff8897001a389c09e808319d600c40168d9d1a2616cc42d4083827a2b8c3b088991bfe389c041958119d6344c01a8a30827b1d8444c8dff112e389c3f7813d2b02344c708810119d601c41068e1507f238e209ec7ef112e024c71388991bfe560468980a10fde07c46df889700ae33ac64d8751027a099c3198e469937225c02b808695c7225c0388e15027636fc2888337067a145c26a82f5097a0ba452347ef912e1fbc67580711c2a0e8c6df81b3113237fc02b8e272b02344c05081751aae12f417493648fdf22646ff8e270fde040452ed5811a251fbe09d889701ae01ec03c88991bfe1fbcabb89198b8e43d23f7c8971b7e22646ff80571c4e560468980a10fde04f4a3547ef82f203b44ec4761923233ac3f788991bfe225c7138dbf0ec234cc03a80732b0238546bc8d13005a55ba3b0cdbf123233ac3f78179113237fc44b80571c4e29746bc80771c2a1704ac087611a2529766df891919d61fbc44c8dff112e015c71381792b02344c016810126ce02843a891b9027924663f78179112e015c288851700da01c40378d331b7e38546bc84d50b8212f407e8ae314c21fe4070932e8fdf22646ff889700ae389c2b28ceb00da01c40378d331b7e38546bc958102ea06cc2e08d130fde355a44ccddf1132225c2888517123233ac036807100de34cc6df8e151af213542e084bd01fa29843f891c3146305d46ab49199b7e00cc44c889700ae24640fc95491af21d4c3a8933500ee488c31a92b1106e38549bd92d90abe392c7278e390b8a193436d9240923304ec44c8919112e015c19b833d05ea07e41748b3927b6082471c49199132225c6ce81f50b3e00cc02b800d02f602343a9922324ce0eeca1881c709224e0c6ab489991321004675489b8b4e08242f74899912e01c41f98e14912f517471c889b1bfe0ffca2f8d1328ba38e444d8dff1132481469980a10b2200e41d085090a36118c1a0832f123233ac0808a5d112e098c02781d51aae28c40938121077601649a949199132226c6ff85090a36517c2318d1306820cbc28b8043008a12b46ab82630932326c0618bae9133481444d8dff28ba38e4699889907ea518a44cc89b1bfe517c07f8d1302f605f444c810119d602740f8820702ea3674a198d569137517c689945d1c720d040bd832f02fa0ea493e8263113600a4723932b1c2a0fe444c80bd1231226ea2f8d1302fa05ec93e8d9d28ba38e4023805119d6355c101958507964814699840500b20404050803703624d9c44d8a5f0ea6048c39b5585808e33ac1a0945f065e05f40bd927d04c6344ca2e8e39240a34cc080840514b9560e50480c31465517ea2f94639c2a4cac72351b1a3624ab2a2fd45d1c72389cac08dff0b2205f46ef95832b0a10d4a2f80cb045a09346ce803f28c61fb43a292ad03e2080cabf8ceaa8bf560c71395811bfe1644015804100964acc6758d9d0fda017c101945eab0b560c71395811bfe05f40668041009601246758d9d1aae017c101873aab030134ac055839c4e0ff41fa8ceb1bfe0104ac0c44f25c555f61a0832f02fa0334068804b04b9517671392612b063854675945d2afa51cc6ff83f7006611dc21a8ddf1c4e51cc6ff81f104123674a3192192b0955f6a2e81f11c4e560c67592611c2a017c0bc8d131b7e17049028d332afa1d8608091b90ec1517671395872b0237fc2d2945d0b86391aac0ce270a3614241d89580ab0f389cac18ceb24c23854284851728e637fc1fb8e470b8617bc2d185a71c963674255849703fe2d42ac2c59f02fa4ab4a22822d1aae0124065557d87f633acabe942107e637faac1c51b0a1255f4abf94212b03118c23b557f80820272abec341065e05f4105820d11e2097402080caaaf708246ef5579a40a34caa28c17d02f246923b0d45126cd15960fc8dbe827b06cc3b0863503d607a40778565027a1ccaabbcdbf03fa38e2428c1fd10a155d6299835d0df535fe0a286a51afd34be29986fa9a1b34bc686810119c555ce0bc81acaae336b40fe8ddaa5434a84094556f897a4592ab6c5c107cd384647883410a220cdc28b8d071c22349c0808cd700de01c46b682811ba6) (ReplayFast.packedGroup 6 0x373e30f87109b8702fc0c44dbfa5e238da6ddc045040e0222229c04b04b2078a222c44508a614726dac0330b2216e404690330ea61d4491192b10776138caa14191a48e06426d8c0310b2640ca6d0c49b058604a222ac049269a11526cec1132915366e207957e9af301449fd4d6985d23d2a6abc1fb27b5352e07e935f2885350e33a82d8999305ec0be8cc89a6717dc9244d278b524d42689c00d24a5341e2a4872c99e7227407188ca99d70ba40f64c9b8cfe1c3a135c07302d9022e045826b19ad298670683f31bed09ae679808304d60fc453088f125c633ac22b8c9a94c30254135c0830a22145c13588f11c2201c403784d51a0e374c6b68d13097a2982689cdf32a9e375a683d53f010529762cf8a5c84d7020c679826b1bad340e0b984d699e7003402088f099d705f412c80ca94bb00fc52e4c9b9b16373c01f8c9a99cf00fc2cf92ac91cf05ec0be88e711d200a2667c01d25ad326e0ee808302fa03340658435045a09646c5859f14bb4acc90c92ac8117022c6eb40ff8b86490a045c083193629746e98ccf01fe07746698dcf04d600cc6e9805f1c22022c96387512a8254ec6f58635256217149208dac99a7104caa94ccf87e20fdcaaa4a5d94ba0cdc1a08075050203fc2e3808326f2378a52ec3ab193636b402e80ff03ba020c0bd817d11e200a452e93a3036e373c6c5859f080202343a9922324ce4f7a64dc00d11e201346e78401001a23c40248d4b0096362c0268dcf03ba50ca571c59f288903fe04180ff19360fc49858ae29937326c6ed4cc9836e012c0144c9b81fe326c006804d009207746e78d4b1992349c02c873a999305e496f4c9b81fe332464d808299934b8c07f4c9b88a2375a52ec17d005600cc0188dcf1b16115c12c80d281ff36b407f8a5d193623c403981dd1ba655bc6b640ff94ba374c6ed80ff193700b468340ff87fa38440ee833706820a040418de30bee03fc9638dea98a3101caa94ae39bb6100c6e74a5d866e23c403a83410502020c6f185f70b9618ba44cd2390df5077604181dd02fe225e66b81f91b59119e025846683bb020c44b817f03e2226440e85c30bee1684197833d036e0224127804f002a0774311951b05b1226644c81f91b8522660bf889902ee05fc0f88a5c913305fc0f8889914bb20740278088913305fc0f88899103a28c60298088913305fc66485a103e2336c44c8a31103a022400693ed19a605ec19b833d02f20bdc679816d05d616fc25b87e6946305fc0f8832f067a207416c824f24f122660bf81f107e20fcc09e8cde912f020c0bf87618ec2339c0fd8cd2903b225c66781f319a51f2e40e87cb19cd1d063a093c6912f07fc0fc8d86903b20746dd81f51b3520760fe82031b0d1f2e66981f7199d1d8610281f91b75119e2d6825903bd05fe0b9817508ce1d8444b84170822144428b84d503e20cdc19e82f5103a1f2c17481f302fe12f404a889882ff146c28885090a2e374c0bf8d92913305ec0be897112e600a23e5c5170a1212b40bd817d1a8e36d43e58db0912f07c43b085a1013a01b403888971b5a21546e14897903a144428b84d5067a0cdc17a81f106820ba40f988970502374c69384bd2ad2291a44bc5a102fe21546d0481d83e235a40f98d6d02fe35923e5c499097a26e44db809500511d8628b8509008e12b4020832f067a011416a807b03e2146c288833705ea1d846b28d431b0e54d424c82e9013204f462883f31b251d8628b8509095a05e40d881f31ad2351c6d88d03057a12646078a35157e050405a941e8acb01849c3446783e2119c6ed817f1b3607cc6dd446788ce07ec6d6446783e205fc10081fb1b0d09ae22892e2830318b4145417f808a022209ec5a1289503fe2e486308113093ca7d40839c4e020c0448d9d01fe33ac20c8e390402020c71380ff19d6103c70a84191c7204f46ff80891b3a167c1f8817f244620cca09417f8106389c07f8ceb081e385420c8e39027a37fc0448d9d0b3e00fc1f8817b077650c42488d57008604e415986d724e503fe07f8e15027a37fc0448d9d007e020c1f885110a2e05fc26a954d010601ec07f813d084238546ff83f10ea61d4491192b126f64aa472593b51c9d05fe2b280ff1c2a017c09e8dff011236742cf803f01060fc40b78d5728624b2c9aa40ff827a37fc0448d9d007e020c1f88e27081a38e410180ff011a05fc6ab80891b3a389c041840d1c72080c09e8dff0b3e00fc1f8817b0ea6488c93383bb2566071c40e8491056611540618d1282ff02246ce8e270106103471c8203027a37fc1f8873b01ff015c02c9578811304f46ff808307e2389c0bf8045009e33ac6ab80891c2a103471c88170fda1d642328dbe811305fc0228ceb00be00340258d130056020c1f880ff01120404abc40ff82fe003402580ff010601141eb813d084208242d38dff009e355c24c8ceb00be00ac1f887530ea2488c95885952552392c727826b0fd505fe0bf8e390302119cabd948888cf05fc71c957b01060fc40bf8e391c4e103470a841919d6017c0c08d57027a37fc24c826b0b4e0a8c3f58e4e85471b3c39e426b8d861b6c39e84a2830305fc71c80831c4e103470a841919d60fc409e8dff1c964dec3f6875900be00ccaa48dbe82ff06dc09e8dff0106389c0bd85110a12145c0be817f19d6103c70a81811c96))) (q (ReplayFast.packedGroup 6 0x9a4a12567fabea0a6ab3ec11f02ed593675081ff207946b68d6964cacf71e246ed5679a07a0b6c10086db218159de38c924110dd59be38b88730f725932afac293035a53e414981cb245e57d403d9503842a1744a8155f585261cb4b218be32cde32546258375039648bcb3b820d0dd257d434e886f0e2d59de10a8ea10ba20bac8f48716aceb174490956738bd20852b37d64305262f8c6258375245e519c43795f586ba57d2a81c35d2bea540ab36c04104b557de07095892bee1e42b35d1bf05e605f40458e1100521804064957caccf59ac581522fac86325cb3383812cda0a949178b0305ee59ccb378c06ace71a7411082812ce3035c8cc566facce0a94b218c9707020bdc34e922f160603848cc566dac86325c9178b03051e59ae603966986f65962af7c365068e57bc09892dcaccf31b49178b032ccb0ddca6988750f2655328cdc2210502035c8cd566381f63d62b30c17505a9597e01480c70c4148beb21922eacbb1dac0c2565b87e2176ab2cd5892caf465ca695655abfe5172b29c38b23795946358816905f1593e8e5833b05a959360728274ac8b0a94afe96449cf3038c73c564ba5a619b2b24c3510df1591e55291b915e958e61b996389ec73c4c0808f62ac8b0a948df83870de25172b21c34f2321590634395c2ac7f1a1cb1ec13505b558ee3c091b8a88b0d94a2282d4ac731eac0c356378c0208eab1ad54d01c645b2b19c51309a958c63d58dc2ac5f4e3c6e155e1abc22c82b16d1c9251958ae9c7954cac53074416d4bb9823e04d40c381830a5a02f45dc5627851a5552b12c6ff05b5588e06b8106ac430d3c6e1561f9b8632d2b0ec69d0dc9586ea2f8aa4ac330d448d1561782ba0f8426c56158fb2467caa65285a4e64a140c956138a06144c231561187160352af2c135054e5792b07c1bd05b558360dd959aac1753045af5609967a43d4547560786a24642afdc3732bf5581605996038df647cc6ed560190c21dac2998ddb0df602cc300943aa99b1404a6655f590c21dac1b28533248246ec6ed906d0df60cec08f80b30cb657d2affc6f1044a0d1aafec36503ae1a1416b47df8fbe0422afdd0f510bd3e4e0aa8f92abf301b404e55f78f7209d2afac601236d57ce3d591baabe305d416d55ef86ca0d1c16a81d525b957b60eb868505b557ae57283d915f557a6a408b80abcf52045cd55e5829e52f28d0d1a10325578e0e58210abc3574c54755df81663cdaaeed45f1751576e2e8864085e705ec15391bc83cf0bcc0f39184abb314cc1ae95d1030d56ae07995aaabaf075409882daabab42e4174901caba703841bd8194aba347cc83655cf8f661e1aae6cdc318b956d63b583652b69572e1df9522ab9349043c755c78d220b62ae2cacf2b2206523d5c7ab0721554e29d9552ab870b6c9a984b0ab83120471c55bf813656f609d8176ab770d9419d82c704b556e629d91c8ab6f517c5c055b5ab6a0cec92055b5aa6a0982ad9c2a5248156c610d8346a36f46dc16d55af86760cb41a08228ab5b0cec19682d6ab5703c401455a982de0b62ad3c423089a1082ad2c28306760cb4ad055a38bd21baa3a0c2a90cb116563a08594ab430b5c16c959f809e077aacec6fb2a6754cc434559b854e00a2accc365237a476c1548588ab2f14ec1df94d70955565694d837b29e1564e3ff94e68c230d6c29786110df6219c3c492a08fbf1d2c3ef4229a3b608a41a3559181c62b3aac7c04b286954bea978588ab1b333c2c4802301f1562e1548346ab1303840ca4cab9b8632aaac3cc0501c22c0216ed44505b95616590929b151d55ee1a391db044a1622abcc0e501c62adaabbcdc316bd55a602683d48ca7194c2c45565884a106c038923aaaab11e48765553877e116aaa6c0e30329552604d8216aa831214255553f844a5162a9dd06d023e196c25855358166376aa99c74d072153ee11285fea72f012c9cb54f9854a3832a7bc1450325535e289845aa983182ca7b54b1877e52ae09a84b0a90314cca86546b854a055c17c5463877e12c2a2fd1c10a6647cca86545da82e0bdaa22c33b04c550ce1638262a863055ca14c2a52605508e08f91baa83f097c13182210535505e35586af0b11504e0e58218815705f405553fb86fa529a6dac3f51b69368601d8da09a9717046a553df80ba55229edc3fb2a991cee1ff873aa75b0ffc9d64d5787fe355a9e9c37d0e354f1e049820e8abf07ec2af53a386ca52c2232c40508c9070601d81c0a70700fca14421f807a50c20dac1b5043d1cd60da8734a6f70d64950537986f252026ffc3671bfd376e1ae8dda9b3701c46cd4f7b80d63dea834c5a120d14d9e29594d6a6cb10049bd4595807a1652413c069104d114e2d684529b3b0b2c6ce4d798b5e35e29a9c053282d4d461b194f8a27f082c89f534d882e4f4a938c05324e14b5e1bf919f232a4b5a997d4d325e3497c2a552d7a4e6064c34e813b09ad4b1e291854aa54314c4a99527386fe1c62920c35d0a661dac4308187295641b28e1c367026a1a3416c51b98a5a543287ad19f232a064c17687189b8714c46e14f4f8d0e12ba73cc1951cf20422727c0a1006a4a82725d25f0e31391e1c382809c7310a429484fe9c4f14042858e158d0e5302706c15707120bd26ffc6810e1937ce19d832b039609726efc36529320b5a6edc5330311) (q (ReplayFast.packedGroup 6 0x1a046ff861b0c2a093c16b82a90dd616242e286e4833302ac37683650332236c9bf8acf07020e7439082a51ec618dc0ad81511bc657ba9bfca8f156e0d940f2830b16021a043909043073a2bb419980bf06ca3bfc1858b010d0237fc12c82d698bb59a45904199833202ac1b28c5d072a581490453218d3a04ec9904c5d9b9e0e741b5838117aa31740709589017e45b20ccc2e12d1a06643c8c30b0f211ee62e2937f0d711e461bb8c0504db0794afb419981560d94340872120861c3c1ce851f06660b6408f81750332035c1bb81950f1e1e443b587b9030e39a4190826d17e939a605f8184833355e473440ab815606641c1961d871606b2ae4c35d1b85540e16a94dd9cf21e2c43494dca45f1a848cc4e79823e06761ae91ba833306640e5922f015639e41b2833305aa05d4a814199ac8639e45f180ab06d62d24ae48389033a066462581e501ca59bc79ec2ed1e79572673c81ac8e83122435486750e8139e673c80ab066657241b281cb2c17598410755e18dbe1c9aae4c0ab070a0e04b4692091cf20e5484981f905d23ac4ac3c173200546b60b984d89cf30e4c0554add82e20b620c7c3771cf102aeb21818f015657248d688d515b946b6b21818f1326263c05595c923fe088414080f3245e47d48d6837918960a9417b85c92b0d46b638d91ad10dd57260c796432b922b74af08c4b2c0b3d8cb01c13b263f0dfc98f94d2abc357240c796432cca2b72ae4d5c929f2063cb218c4b01560a345a495e12c030c2c64a55e1831e590c9178c4b06f21c6c437887310c22104a6e86410ba21baaae4c18f0e59478e30091e2ab230b6c2d081750431561eb3586ef0de21622ab8cacf06162c02a12c7e1151d4bd656795912339466e1bc94e8831f0d94055828f073a0694917818f0e4d23561bf919a831f0d94147839d11aa0a9417b818f1ec5235646a919529a62b3c951c3790e3546b61ae96009ec70a9417a4f61816659ea7aec35d0a66580a37ec8690df93d2e7b18eb0825346549bc40abac8602ac0948c4b1ad353e40d6412982523d2c0e5820f039648bc1b281751ad20b527a5d64301562f8cb218b4903ca0dd48d64eab86ca587266bd57119ad36b666c82051bb9037634882d681570d94094839d0156072c10780dd042135a6299835d067637cc8e586012c090376b2781cb06ca024c04d817505aa0b6c0dd833b054e37cc36f85a3239617ac2bc85752cbd02ae91780dd054a0bdc34e80ab034a2adc15283652c1502ae06e8129245e069415282f502e60bdc1b2839d02b605bc0af815105aa0b6482d8d6903ae3d140558eab1b5a3d2caf780e111b53aae0fc8eaa815702ac07a4f459b5e07e466c4d69ab9257820c7c2a506ca1b64ad440dd825248bc06e81a5031e2f5455b837721ea2356299835d06ca1e0442f91bb1bb6537437d811f01660b64300833b04c1063e0d28365073a063c46a8b3d159e038407d8e6891ab0acc7a288d51ad207947498f4b040a07fc039908b205a3fac0eb82ed0fd642420c7c1a506ca3d7459e8acf01c2063c7b08e699e9607e47344f61a5464bd4130418f8a660d741bd80e10c021bec42f8867233e1e240c791bb027659f27aec1a506ca0e741598f4511aa3d740f280fb1e953d7646a8d6996e614cc1ae8a8f06ea03ec6b4818f0f1e218436a86f89e8b1b0cb4696951d2601f4042820521161b7436f9091211e0bb49f386471fd6421c0b789191f3a16548424f3f85c6509206ec1730252069406e8bd501f655e46b48f3e81bb05d40b9922f025206941b2839d2cee0acc06e88d51e7e3d2c6b48b3d18d607cc0fd86cf1e8a3d747b081d70fd5235634a80e12b0e0c2c56740ddad1a5a3cb4a83751e963fac7ce80dd01c20bb408788d911aa424438b86d910de423c3b596631bb559de0d280faac9f072c1b280430082593ab0ec1d70b460b5aa11cd3b19ee040468e47bb840a33e2094d22f0f7604a415282f70d3a0d94a118ab72c170dfcb3b5423854a0bdc34e83652d0904a6a1181290f764824ac2830b180957d62e286b8ab0b0dd41859659160153661ae91bb0f165362a11d22f2bea1eec094958516e6582c1ae878f0f221dac4308841237641b4a47811f0cb62d9ca318b550baa1902904d68f17a93eae247851c82531eecb3f922f073604a4b4b426b9bb64604081412984d612dcb0e8fab17aa2adc1bf835d24123fdc17690f521a61e04a118128a4130ba490456638936393a904c37f03260bac3c9887524e53eae1b2968f2d2a3fdc6e68dcb05da434c09481752d065932094cdcb1b9a1b0c1b282b31f5659e4087824d047e3c1c1a380350592434424d8129241213d2b0ec13b02e6598cb4a8ab706fe064c3c7879310c221d4a6e961d24e5598e750964d049a3c1c080966284d709acb49968f2d2a3fdc6e582ed21a65a64b26968b058e05dab4ccdcb1b9a0d940ba9679047e0d1c15482c90d821714375426b82e60d94b4996951d423734b268dcb049a08fc783834702020a9c1358f58ad2f57d43dd968cad2b0794b47569397aa2ffc55b969186fe4de40a2931ead1f59a4567568d96422cf454783752cb15a2e1b29689068e08fc16b964d276a07ec0fc8ed4ad1333e40fc8dccad0f0df4a5c568586fa59da3ddc1a52cfd1d2e3a587baac170d74abb91f32c155a0e11f9681858e0d1aa12c37505d6) (ReplayFast.packedGroup 6 0x1c84ad082a5031e0694b47872101560d9c34095a1054a1c3c29f96652d92147c6ff86012a1a1e1c3d9823903fe2cf48b68a8ead9302ac552916d1735063e055968f06ce1a04387853f2cca206c0c796c79d56597a0c7c0ab031d48065cd8b1524022efa09bc3cb026e48f2b62c53b08c6144c25956c3ad56011416a4bbda8be2ef2b60c1fb1d415686ad082d70b4e1baab5fc3df08455af62d385a305b5063e552818f17355aeeb038ba8ad73120cb5bc3bf24795ad61ec90dcad6716a431156b183720a0ab57d285151d18ee420863aa62f0d6c306885d262e1bdab56d14f16015aae16a819b03bd5aa603692dead4f465495192f4ad4b16b431156a381565a863f08aa4ad1f5a3cb2180ab1752517c64b569f854a1a14a2e538d8de24e32b4ec2d92d3705bc98156998c1a3782b4bc4830a760efc255516d81c645b4b4256958aea188ab49d6832cfd059e0b3816100515a3e0d280ab2d171f84ab8568586ee5532177c37924e60bbc0c9558b8dde562ab41c04900960b6ab3fd3090196089c140567b817a2efa93dc53b24f5599605e80bf176959467538f5b02023c2ab07c6010e1917d632685f50d2157be1a68390ab9f16b416b5595871259424d7c9af136200a283cc19b20f20b52942c37f233e4654942419b85aa16c416c411983360462ac4c21d2b2953c607094f12b1156de16b85ad2b41462643a871c8ee301ec08446fdab6e0d9c37e967b2cfe59941ac80bd043a583cae7829f23121c4c300823b0f6657bc1b78770a31308741ac851f231257bab32d67b2cc959feb35967bab6e0d9c37e967b2cfe0d6405e821d2c1e573c14f837d0ef559feb3d80ab2cd248d2b3dc1a52cf156c6ad895ceacf31f8455b5593ab261e1ab14c1312c5156deb2195b6acdf0dcc1c8560f86b21e043d781832c1e08d2ae7c35905ae0b640de811f2b9e060ab07c11f2c1d598e0269308ac17151c0d155b7815656dcb0555ef853e0a943bd8375189556de05595b7034a57baadbd5b7180d593e191954c8dfb1bf4b3196652c862f8c3468c890a5a593ab35d64317c5599605596431751598e37e80ab2c86582e64b8be32c162ea2b27c0e51e913c8e3078f22aa0b14ec22d47918a8e05a40d147178b9a1ae237ec1a50dfa593c346868101560df43c882a5070259a4b238781232a541438b56618a5a3d223c8d6691602591c5678781232a1e42b2fc359237232aab27d64f0d1a2fe405e91b90f0e1da4abc8106ac9f02acb0ecaa52cd22e0237ec1a50df9586e3c488748dfb02ac32d95ef0df957de3b28106abdf02ac1be95f72bde582e10e80bd29021e1c3d9885cabef596458155efacd22a92ae8d5d12901573eae78234abd305bc16a55858402422a37ecc07170257a4299835d0c1a1e2c37e5571ac362c0a135c0bd04d53a6605e8bc09d073a0c1008e98a97702f455254958a0212b221dc5150a0e12b2139c7870f6608e20f3c37d0333467cac440ab83ce072c0cc80ab2c8609cc82182db1902047c29880bf1cd21e1c3ff843b0c02539a21dc199015609cc21d83650e5e1c323a5c221051a0972139c0ab04e60d946e7819908761cba139c199035a590c055898f1326079c0e582730c021854a8d93fb17c60a341c58321a3fe170c10842738332590c64080bf03ce02ac3468c890a5a072c1b2827305aa047c0988e6925ce1e1c146876926822f8a139c0bf0332590c0f382a51be6312c1468be306ea519c6e1832101ca041c3a58272a8cf1e1c3b4934181ca041a21dc1992c86079c0e580ab0d02410c16d8c81023e04d429880bf191239a43c387ff190214c40ba8479085210ec1d883b3242231da755d181021521c631985ce8c6f18dc82294bb1d5118de31b81fd040640b20f3c1991ad2079a3e0ce0d0359079e0cc8eab2c864d045a494670332590c05586ed05e6099c625898f132606b40bc91bd053e525482195d7190256ac05f853101aa323c1bc86a526f221bc43888730ed61f043b481850216047c017807b010a56f40f354958156066462586812c01519e0cc829b1d554d060d6838b0535492e03682809d57492c755819901561bb4b218993131e4d04152966b26ff056c98153418332590c6258b4901563aac9259601131e264c37682f304421a04aeb81ad2b560a02925ceab033258728b7c33b05920972755c1990156590c5a48be31ad2312c0f2830b192a1a04821924a9bc74d041404199815606641b282931bc60e740e58eab0dfe2f5416d4eab83960d946f9960a9bc7072c14983650666582a5eac175041d24fea4a839c8f230dd4a3346959d62424c0fa904c8c6f3a140fb8e9284db0f54a42804d04b509462bc857f0c5906660d2942501560664110828f06ca0e0c1ce87210dda09b412891be84db02ac0cc828f06ca0e0c1ce81a50e422354ab842518116180412e81d704a247fc95c876084a30884a288280833306940cc839b01560d946e7825116421a545478b5f017e0dec8b74251833209b41c980ab06ca373c37686370f222c045678aed017e175c15282511d5617b42e282f68f2309b40cc83932cd224fa31bc79103760a944bb8636927f58145ea42519e5e390c128426d83320e6c13688db11ae06640558637156e5614547426d83320e6c170968d04da06623c8c3650d0237fc12782d684db0ddc13680ab127e250c3c8863786ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8d2b68c0ab18822cf41c0839d06c22f0474c96af837e3c4c34d904cad175644b57828f2d155b3e8cf96c6ad5f2cf41c0839d06560d8459e9571250a5a361ae80ab0f02217ca4091bb20da0b045c65667a3e2569643794d284eb0dfcb15427184ea0c8c13855a182be12d2ac8c1a52cce5684b3c835d2b2246ec160906d2976217aac8c781297746549e95237aa0e217a59ec0ab29762cc459e968d29762dd4ac88361162a52043c0919f167a5a1491b54bb81565694a5d55e788f6023a8cdd19b10bd57160228176ab4b02acad2959106c20d24b5796cf1736579c0df80bd0f021e1c8cf87b3046a0c8c0d295c4ad9f56441b083032d5f02ac5c694810f02467c0558c13034a5a14561567b858641b2ad2cc41060631b2ac8c0ab2b2256945988b3d2cf65a345ba839b2d9e2c54b579236ad9f517c5ba56af967a47c43c79684acf7569459e80ab166259ecb4656ad86aa14b40938186ab4b56943969590ad4f18042e890f50dcd47c61ae85330ed621848f855a5ab4a0694b51c7e116055696ac8839b2b4a0694b45969bad4e5a3ab49d5c923e65302a7bc37729ed5a3e1ae85330f02217c8f8cddb23e21beab3fd2d70f015276299949d28ed5646055959116622cf45ba967f2d1a0e0c1ce828f28be2c52b3fd59101562cc459e967f2d1b0c045a4567fab2259ee0d2968cab2302acac894baacbf0d5c8c8414f829e0ac2b1dd19119295816b038c1eac0317143605591ab4a0e0c1ce828f2b2156de08b82b0ab4b02acad294baa84f014ca1355a5ab4a069490455b18ed621848dd82c120d9568605595a0ab4b02ac18181a52b432f1cb348ac2ab230694b4554f98b461a4aa6fc0b308bd52eea5d8c13061a312aa5dc303060e307a900c383051e0e72341c6830b1143d6130825d00964c4a798c021002603325dcc3af075212aa39dc6810a7e43d2337c04b00920b52335c0bd17511576337855d0cd51bf6580967b22d908ee1b9871a82071ec411d40ab82065a3c1b386ed0dfa02ac0d681790716590c8ed8ba9132602f439d94f918963cc490096292b620a9cad580d5191e1cbc055964317520d6405e968f06ce4de4437876b0f622ee48dc82db191206f4948860104714806b4786810e5d3cc608196430dfa06b439d80ab175202f44c9838b2d1e0d9c376817923b6206c64491b90f0e1ecc798870f2c521c34ad885010c020a9c11c95ab037a068c0b782da9e6302acb218ba92d1e206c644852d0dfa0e2c3408c951e92035c06a84e3191d1cee05581032c862ea405e89930dfa06b41c5968f06ce1bb40bc91db053a3cc408180ab2c861bf40d6968f24021cbc62580ab053a2ea405e86fd07165a3c1b386812d260de439d853f29be529a900cc4b053a2d245d480bd035a58041c583670d021c3cb49853f0e753cc61528f31271a546cad851c3817a3c4a20fd2df00ea01b420f50f586ce56dc389507985b2013c16b4f31854a3d8c17b81970b920a12786c19f239256aa39dc4791e15040e37e83832d1e0d9c08182910e760a94981817302de057c17b8217276a0b6239dc6fd2d1e0d9c0818383034a0a441ce87211e1a1bfc83c86ed0c02022c8ed8f310c261cec19d82a921ea16243f088daa1eb0a0c14091ed0b86035c10b919d013611ecb56473bad1e06948e1873a9e6302ac7988624a0f3074cac84f31ad1e0d9c300808b01561bf4798833b0bee0a0a798d38d05ae074c3124f0dad1e599439dc73b2d453b96011801501951cee3f08af523725a9c3c04277aa0e1e020c7d0f50f01040e05586fd0706040c0d2818f0e761bf41c1968f06ce02ac15295b70dfe09dcb2381a51cce581478381f9151d1ebe1bf8192831f02ac37e8383020606940c7873bac0a52ea0c7c0ab0dfa5a3c1b38383020609dc1529647238606940c787110736398c39d96d316ce5abcb1d4277854a5a6c83c418f81560344b47836702060a94b2391c3031e069437e83830dda09dc1cd8e111cc60d1c10d87af06b2597c3c087872d5e1ecc0ff82348f5f02ac39dd605154909de0688367054a591c8e183830dda0e7438694ff0cf21a2c2848f3104ee3d8c17b816f02be0b549da935308f23b947328ee91e2a3c8402c82050e75040ead0839b031e02ac0d286fd07065a3cb3f86ff2da202acb4783672b6e0cec37e96930c023c4490095a5020604d4a5882db0be606f478682390da61ebcb04d5071601040e055920102065b4cb6755a581561bf4b4783672b6e0cec3009609026a0b6c2d686250bee5692b04c0ab24025824081567fab420e6c0c780ab2cfe5b4605e9200acff5a3c1b396650156069437e838324025b3cb3f96d12da707e477f56d18156069437e83832d1e0d9c73181030676591ab3fd67f001a04c483c833b25be0a02b32c3670d1a14f4389410381561bf408180d7050156860c780ab240202f4055968f034a063cad0920110365994b6781f91e0d5b3e59e8a8f16ce0de487a963aaccb5a3c0d283672b425994388807b08ce5094b66c1f92c9958261ac965f0f021e1c3d9823b04720c8c0ff9608accb02acb3280d12d9711e479555a1831e02ac90080bd2b415b261bf90f4ac8f05d4b6155a1ad1e56841b387110c02042c3b688450c7d040e08187650ece467c3b596472d8f0dfc0ca55a18156063cb3292012d1e206cb63418f81560694b4783670d02) (q (ReplayFast.packedGroup 6 0x6940558bc7034a09f4b028c04ac630d3cb184c05980e06940559661178f2f1c602830f17c55986ae680ab183e325464b8355239a47cc42f8867191246543c496871b8646ec6478c81023e120c29d84af095a4c1498e564f8cfe410ab0fd1bb20da047cb6d51f3ad5a47cc9b34c07834a59ac60381a504fa0df4ae683690156307ca33861f25223224b04d6ad29d21e02b02c3691b9e519cae6c34f297532aeb568caaa8cf02ac60f8c8106aa02fca338dc2a94b073404b8218a90356c443752f586aa0e42950c1b70421301e0d280ab2542301c5e3965f17c54a860d280ab2542581462052a1834a0df41aa916d2902325a8b6d5b110de1c6a64dc53d193531ae390839c97370734064825e85f3010406642bb85560be213ec27d057602ac5d48b8d10bb0d548c842bb84fa02ac5c68355162a0aec42e836307060a446358b9b034a0dbc5528721177e1bf635186fc98d75aec91a486b86020c2461f4609861e31aa28fc547269509f6940886b0a3e312c1bc80ab183e09f439786c30c1121ae28f81ad22da21aa90dc09b02ed478e04b8176a2db0d641b983910fb24654a6d8f238d3a5b5a435c51f017a09f442e886b0a7e1c0c06884791e463202435c72f02ae383417d832b0d3a1b6438a871323c621ca304c0bd06b2529c38d860910de21cc3b587690e922104a8681830216190427e8125206611a213ec27d0a3e0d648c88b4884fb147c13e886a9de30fec2e0918490d74a0405e83591902486c950427d8a3e06b413e885d10d6147c15d92f525020e2c0bc916d0a8e035477880d72cc232228b6cc8f22da19fc37295a308f65284b5a8c7684fb147c0d6886b04fa4bd61ac851f25ea58eaa51c3f108f54bd61ac80ab1cc64a04782c305189509f628f82bb10ba21ac97a928104f93bc629f86ed0cfe120c3858445095509f61c580bd189609f406a916d191e19fc37295a308f6528463b83d91e3509f613e81971e0a0ba477854258042004c06554078a7e501a97ac51f05762174435838b06b202ac731942506e608d410d92f501aa0a2c8b691f70cfe5b7c37285df0d81509605583591cc60e2c625837925ea03548b68c8f0cfe5b7ca5286e50bbe086c36091f705154bd6984819700925b3a8b6d2811896323c64483790d4a46e438ed61b0e3921ae43580d1017a5b2a788c2112c9e085a784c67f0dc921ae28f81ad10ba055c70682fb06561a74388860110d61c52731d191183d1d0e357916c8dfb0de48cc94a301ae086c140451f8a3e0694a12451f90ba0aec28f86fd01a2069405e83590e4202ac3a18e63158630cc13b92a09cc70d64b04961f060a57323a1c2910e421d0cb5d8ac28e873bfc17082670e86049c16082bd1e223bd437f927105123c3c78480970b2e398c02e81e90f46488c9c083f108fa3c2a37ec1a501561bf4931c7e115851bf60d280bd0e4202ac93192f5060a1bf2b1bc5b10096078ab04c781232a582418294d3159d498e14887212c6e1d0c15e82c124c63bd4788842f085a0a24006809701ee085caad82848e870d640c187432c121e02931c2bd05823bd4788927124c51d0e1ac81831dce1e1c3c281750f661efc10787430daa06f41625637ac6e391cb719308ac6f0cec1139303019605ccb70561d8d76173a8c7c64d0d71147e0d282bb10ba0d8c1b78a8f017a0d648c7832301c63d24083851f0ece53fc3d89636a31f0aec42e8363034a0dbc8c78a8ea9e314c4a73540b8c0253fa90dc5310c1e564a1b7c38324350aee15d836f2c3908d605e8234a80f186433e870aa2db14fc388870f0c261864a054235a2da08d215dc36f01560aec5618bc7043a0deca78518f817a58d215dc2bb06de2adc05e837f2c692e062e3858885770dbcabc837d05750dbea038b81034a2ea41b780ab171a0d548c756e3812e5b86025820eadbf19fc37556d58cfe1c2ab67c04102ed0aee10e80bd05761d9c08342bb817a0aeab50c00d01f108d605e8359046a060aa03c1a50156501c60f8bc706b252ee1b79481872252ec3ec5407834a501a3c8c3890f21501e1a9940723222f8aa03c0bd043a0df415d82b790de4f4a11ac2bd056e501c11a516d86a65b5274cc64d2a321ae2636c53d0d2d0aee1ac876b0f621dbc0c182bb04692176a4081ad2d4252045818e9910ba57dc60396bb22da31b2afbc0e12d9e57dab6ec5e9042d5aeeb2b829106fe5b1c0c980d702765aec72356a1a8be5204b5056db8cb646a2b6cc2832d770cec9815481a9022f040d296baadaf055c17d56bba502325aad8c35d2b6157761559302a90306941ae95dd2cde1f6c3b594812d755b563c087870ef61ecc3a1564f808a0a223a1c325056a08d2090c121024a1d0a62ec7d510d21bda42ecc5d10ba06b262ecb750a662c54a86876b0fb602ac5988355034a59bc5a4485d967a2dd462e8a8f162a52043c387b30f02467c05e964f10b95b4e1bf954c98bb069454796d3051e3172b69ca8f06c2599cb46cc5d151d2cf60d28b3cad1747d40f04b3d967a5a8ab11c04b2b23169c0f0526d855a19cc93655718192031c014923f05560544a5e4b3d967a55c4a83968c967b5644b45839b07322cf41c091f1107e18fc8f88767044218048ec80b32c460a02b68c17508495a2eac880ab2d16310458183552da20a3c5e08e99037e038c08387650ece467c3d8954d0646) (ReplayFast.packedGroup 6 0xd8c1c08c6aac370d8c64d560583e20432af5c6a90912134a95ec5cd25791dbe10e83530edd55de2d68210a6430e1c1bf930326420bdaab8c34f234552061b48dce84fb073413e5467ac5e5532994c3690ce21c3a987c369068d476632d83d30a2621b28ddc0ad10d93c16ad8878e9d0f59ec8dd486d8a76118c4368460995716bc34b4c6d8b5a188261bd46717c5304e0638262980f008400d80f48ba7174c32048d7803e006407c486d877e11ea435c60104bd20665fa837b15d918261ae969284fb032412d414d8cae122c158410d821a0534304886b16922064547837f04fa0da40558b3106aa0e443ed876b2aee5ab46e7904304ca2d9a435c819151e09f40558b3106aa0884147870304ee55da40cc1a5169202ac42e8b308e070da430f90f520851826086814d04fa2dd430481ad151e194614783612ccd18260868b75034a02ac598948104762d22086c8d7021a06b2246c48d183e21ac609448d891a21ac304448d9e0a325222cc2ad05ed114e146838711a909b6146838723fd05862468658821b02ac0a6827d11ae04341a481610656114c1368caa88a70e2c146930305ee47fc0b493388643026c2f5426d9cc60c14b1d4161829a09f4146838b04420a040a6827d11ae04341b4832b04da07340b0814d04fa0a3419081cd071647fc12895ab195603cc396819708a617a423d95d488a7065c8fb872d042e1ba40ba85c90d82122c9944161851a0c841c582211c8e4c0c8ff825102c256aa136c27d029a235c08683690e5a09b413e4321871615ec2c0862d2d6109b6146826d0bd20922136c2190136092623d90ec821b09f40a6828d0492476413688d70e5e043430f9626821b09f40a68221051a0e2c14080ab04fa053414688d704da1cbc110824904b607340db84592cc2073c1c581792b560434ab8869318da0e2c146822110da47fa124c179029a0e2c13e822104921bb41a391db04da235c14680ab0e5e373c328861508a60c84140817907161bb41a392e508f2301c0268049011e3f2488a870f22be127429e8c3686430e2c146845923fe010431685c30425092646b826d0e5605341c5817904fa0a34110961b0e063a1c140874b01560a34b30817907161cacb0d82210492206406486172b5655c419085889d0f09f40a6828d071608847438280995702ac6558c129d0f09f40e681cf0156053414688d704da1cac0bc838b2c361c0cb3082212b5647fc086957110da1a4c636c1170226053413e828d11ae1cac636820b02ed32ae42e8c4a98db085c04d847b217240748a8915f1d0e3f22381c38b051a47fc8fa8459039a0324987874a88b30e2c14691ff04a2088472380f301e231b4014810d10d909b60a6838b02f2235c13e828d04421164376834723b657ac8ec825b039a31b414080ab02f20e2c11086ed068e32ac30d86150c3e476c14680f12b5610cc23c95710236045c2c485df23fe34cc2e487031936458485c901d22a244dc136882907ea4452636c38b051a088472382ab18da47faaf5c38b04420a3414095eb02f20e2c11086ed068e0a3405580d723fe47dc158801125ca373c30f904325221b7c10b96052c86307ab02c07b016604143b3876b2d5a32241808c608e071c0cb2a4c37858630daaf5c17907161bb48ed8221068e0a3472382ab23fe57ac636c2512b55116613e814d11ae02ac636966108b209f40a68221051a0e2c140872d04fa0534110828d04b64764aaa822102f20e2c0db81cd2b5655c439681cf051a185c8ff96050b11116613e814d11ae31b40a6838b02f209f414680ab0e5a586c22c966192ba264c1808976ac3737c48ed44598e5a053413e828d08b25552124c38b02f24b9423c8011039a38dc124874a88b305341c5827d051a0884140814d04fa088414680c90e5a0e2c0bc95ab021a55c48ff886d067e045c08d81132c36112422c9655833e1472b0dc14d071609f414691ff01e61cb43a5960526531cb4b0d923b0d821ba42f4820b08f63b3c7e490b922c244dc994901cac37151c0bb84d501361dfab02c5df0b921ba2436c38b02f24e341a3862d1b9a17242e581971cc238844368d84aae31bbc157834698db0e2c14682210156391c8ff80f12c0a55c48ec825b0bee06dc0e781cd18d958164ae89932cbe274aab8c28d0442391c07980f1071647fc0bc95eb25ca206412895792ae157ae0e68041041d55e62bd85810c5955c601482ab2ca932ae2c18027056131b6a0b816705f5235e0a6827d034a31b405588d71956498a8f7c4270a3932ae3f08acf060a2c0246bcc6d06c20a3411080ab2d76391c56180d706aa235c57680bf1b861e1c3b48841020a01ec10b820f0ba2073431c92e523dd235e1b0836f051a5aec1c191ff0442391c3938ac306aa236c46b88190c3e410c8ec80b323ee4b7c34b8cab00da057417d81770d3a047c38a961b030531b6146838306c231ac636969b2d4531b61c18361051a31ac11096bb1c8e2c0cb479195245a035c38a846f0d3a0bec0af81732dba57aa603d48b0502004497246518e961c3491281cf0ca231b20a6c14d180e5a32655c293070232ac0a8815b2ae2098412f81cd25b932ae17d93b505ea085c19d80932ae20982603c14d035a09f4149814d2af203ec3198f5e980b0d3c1c84bc786aa32aa0a6cc07034a1cbc5e34149829a00140a44bc7980e))) (q (ReplayFast.packedGroup 6 0x2d7c5ad96f509ca2d740d284832e162a22b99d7352e66182cb9bc49722455cd6b99860b22e15cce5a784eb16bd5cbe36d85a10dba17942d285e32e5e06acb958b5916ea5bd427284eb16e22dac0d2848315265c2e25585012e154b4e969855cae5f17942f186db0b421b74b958b590b4a06acb978b74acbb597441157318a6e4d742ac572f89ca13ac5b88b6b0a76525ab96d06307e64162b95c3630e195ca629a91a885bb0d940e582dca0cb54b431086f120c95c9e152945aae4b1c84a7f57238d025beab90c54b0c7e2104412561b8e42586ab8fc5c726594ba61bf94b8843b087497493d2aa4f0d540c34e698a6239a26dac05f1b6936c61018db0a7b700c49ed466b86d219aa97bc6d925ed0586157816086830d040458601065e098244cc52511314fe61bc8bca822b1a1c5dc952727f20454258571d86b61be2b8dc35903115c660af93b2ac8304d4b204cbda6f22b22651ccbd1946137c64f4cbd89ca13ac65e477782561ddab8bcea703ea4222b8ad4771599421675181f921095c4e2d783d4ae23208c2a5570f802e0034065570da63e5ad2b85d2d724395956b2a854aae13323426f8c92ae0f2b6c26f8ad89f67115c7d95705840607d48585703845617fab80d70116a2137c5a9570189d613945b256ff869e4a52b7ec5130a0a12bab7dc3670e25392e725854aadf30ccc19482d6adef0dcc94a56eb836e5baab41d68325c95bd6292852316c5526619d8282890f03340ea94990cdd04be243812eade7121c0b656f18a4e3d22b77d47d049a117ab76c34f03115bae0dc825cadd30d44b3756e78b5a18a2b72d47d08bd50de300808a8eef122ca1b41478eee051ab71c15f1ec55b862009026adbf41441e687390b5e0b6ab6ecea703f24222b6dc5a30b4e0b5ab6ac5a527555b3635186a519215b2e1b99262a43f487c37c56b5ad6a139c2768af2ad6b2bdc26f8afca2df0d948b756af86ce546c38956a38a7e116a7d5c2a7067e0aa47d556a1836e0852b49d69313b55a6e0db820ead274dec4f3405583a20152b47cc7509e23242097c2a7025d50de1539436aa7b15aca9e568d97ba370c5105687a6a612b416984aa81eb003c00680f4acf70b6c16c836503bd55ee1b2957aacd71dac0c456678ed64deaab4c5ab07993ece2d595689d573aac7d98a9106122a0ab30c071008a0272b2ac78d032558ee17490c4ac6b0114afc4e8980ce33aa741ce89040a07ec7414e899d1207cc0ff8e829d1340d40fc8e88ac1f065c0bb508b83ae168c6ef4ea99d52422c1028e929d5307e40fd8ea89b9f373c64884ed190d5816153812b0239571e0ac84d4ab8301cc7b1559ba9ee28faa99d1db2b360d1aa27c5770ad61a4206ec1b703760372a05c07300da05da9c7cb0509da2be2931c3512a66592291ac1cb041d03762c2857301b948262a591e18f1a0652731ce63191613ac63c4fb386260c1c5684eab950a2b7c1858ac89cc713c42768c729b9f139c26f8c8a9a5f0b643268c958336571a630d38f29ed1a0e00c800d027119ce339868298bb14f4b6a42738186183c139937a986f18ec4394c338a12502c0ee486b86ba1dac4308ddb1a5e02cc4354bf9a3c21bea5fac15b05f52f1e2458326967b16c43494785980e1e142c4494180824b9249ec00f2d412066007800d01ed194e8e486530a391efe0f9808e8f0b333c01180f48e870ac41a3466b8c3619f43864655884211ea190c2110642083a31ec2bf057a3eca215c0bd06e258d2193c65505610c9607294a8858b0d54296944e84df14f425542358b521a620dac2bd2099044e0a895dc821b1a1ca2d4103820620fa03ec0ab00fa498c03e8113021a02aca408c33034a307c1b99630821b02ac03e8c4106ba0694731407d846a01f4086830d062206d464a423580fa04341868311192e3254ad8886f107e020638a86410d3a1744374407d82260d849008113034a08d4a40807d010259e4086837d2cb22c041aa8dc30bae0666a578786810309bc576407d82260d840d2823501020e0403e4081834a0434181920880fb520464d8199021a07fc0fc820500fa020215ac3550df909beb348bf4846b581459e41e783ee3b1a0dac113290232041b48c9b19120d546e180bf0f0e1e2c3b4810701ae30dc0d6838b01aa570464740819936066403d8355178e079c3c087870f0a467c3da88410f7e08d455b837f2b7a064a03ed5a11b9e08b408f816f021a326c0cc820503f207fc03e808106aa2f1c3c087870f0a1e248cf87b510821efc11a893d12822fd45fc8ab717fe14c4240837f03265b1c09f87d101b21cfc21581b5064e0a7c17a423586fa09bc19282c52c1e18f20cccbc71d562f1c05f878110322fd40cc8aec83cf2f1c093878117f2079c57a41138156044c1c78235171a0d34731423590ba044e0558113183e02ac0d292628227044cb0280ab021a08d40868311034a1f84580422f86a608bc15f82b518b9044eb0280ab021a044c11ac29d175219acb57411382261f8491a4113ac0a043405581bf167a1bb41b18c9b2c7636a43a1904d072606941818acf18c20dfc05e8235024e3bf410d8f9b068e012408981388e8704340df80ab06c658ec05e8742ac77503ca79870c8e870d8c1c086ed1b523bf48ed80d11dca1d0c0b9962fad9a3a42b07c65b2c1d2cf659e810c8e870d8c3a182faac4f) (q (ReplayFast.packedGroup 6 0x24aa3820d0dba424c00495470416083436e80a3006e4132051c0092a8e083436e86db03e2028c88086c3218a0ba4ac340a3aa8e082c10693f680131b7436d954728e607c4ba5800904d200b4051875f0f45028e00486dd28e609a436186db0386551c0f880c500ba03d405182e125c207a41338633228503d601680c500ba5d2c1f893ab28fa0144b8584cf057e1674a30879b0f3a212499a8087020203d413381eb0ac64dba07ac3fb2b1e3dbc0cb80f48147002436e947304d21b0c36d954703e203140d0844b2e9617142488561023e00b402e81b307e25d2444d970b057e1674a3090c50f2a1e6c17182e705d21f1c424831d0aba19b41a885670c920e443ec81110e66028c3bd4561892200b436e86db2e96551c0f886c32352133c16087750ab6158c336884d0e8a15823bac02d00ba07c4a2181eb04ce0fec80b8775010e040476c8f6e8eeb00b40f887530ebf499c2b0d4612e160824ba444cf87f63f02134c3fb1e3d06861f88476818b0fec85740098dba1b6cba586c30386551ca3981f107e217147338ea11d8a3ac444d970b057e167401b92a5038e0b8417182e705d21e543cc879b1d0218d43af87750f8e21247bd831d08ee0024134834f1fa100262268edb046610fc21a826719ee33e473680091ce601449d5908d099e06842b04009806e126c6d0855d00124a1c3ef80c4a54b4a94970574b9dc20fec8a2574987f6438aba0cecf07f644dab85ce9107f6418ab26d64d03f207cc7484fd9857a0afc7ec563b857e57c624d8b2cab1f4514857963b202d4b4e96990e2aa8f070c2e29546a5ab0fcc1fd8ebca5a70fcc86d5219885a11828bac8ed11de0c0447550c783e6424a7cbd1a92659327e1048c2498e309349a94c25849a563a5c4c54908f12d3e20c93ce862f170496a41c3984a2d3c64f8b8903160c5c2f285a50b4e162c36d86dd0d865cb414d829d04ce08b40e183f3007e339c63891448387442489482bf03861e5431a8f7b21453bee88a83f3226d2d3e5d0818b0b4a168436e8b4f1df5327e0c585a50b421b746128c9f1df7448c1f99140993f30945c4818b0b4a169c2c586db0dba1b0cb9690db07e600fc8a2946118e331c424b879d0c165d02617c66d0ac6510a612c5c51742178c9a24ba19712062c2d285a10b4e178c2c586db0dba1b0c5d08c25185e3b847488c71807e125c15f92d328c130be36e86db0b16178c2d385a503162e242d08ba11d7a30961fd840120b244a43618031057e071c3ca879b0c6a2124334856322120fac851944320192e865d08edb0802448a5d0c6c317420fec2009109225241641f58031201a57c48624ba18c1a182c7488ee11d7a125c673803f24312e260c585a50b4e1b74b8586dd03162d3c2d285a72e5a07ccb9f4b4f8bc6505222ac07124c1062e18b85e50b42169c2f186dd03162d3c63d8b431bfe31743359407182e31cc5d08c71024e06fc061860f1f2e115477d4b4f831617942d285a10bc61b6c36e8b8916b23174335940716a22c348638b4e97131b7436d85e30b4e16842d2818b061a2e2434e8c9e971330bc62e866b280e309c5c48c25218f183c8634c9f9bfe0b6c08f963f069e327ca6d852d0e8e21ba0c5c5e30dba1b6c2d385a10b4a0c5c0c5973b22e957ce08f83732be545d660b91f520fe0afc8ba418bae760b6c08f95ad0d3a58fc639853306ba431c3068ba106ca098c059818b2e8f1e048ca8714abe70d44af957458f5645fab9dc69d23170dcc8c596e8ae574034af8c2e921454bc63b5819c963f4bc4a6d4a798a6a12aa18bd5f10dba1b6c2f185a70b422c7c18b973b2e5629e40d58a7c94f313ac2728a7314f258fc3588a3d06062932af8c1ab2be15cfe85783f321455cf60f98e96ae6f069456355f18bc6169caf386dd0db6169c58f81f32be25cf4b9b55f1abe25932b9bc6dd0db61684b95831700fa1a740d29737158d5ceeb95869d035606946538ae92e6f149cb99c54b24be49cab17c5130a0a12aaa57c543295949d62858558a2a7454c24b910ca18f5cdc8b84f9bae1e55fa18bc6dd0b4e168458f8b5d0dba169c36d858b163e431c30684352e760c5cb9f962e862f431c36e86db0b16178c2d385a10b4a179458f860d2e6624fcb9d94af051e10d4af8973f207a420c24b8317076a0ef4b96802b24e90c5e1c786c30fd21f1c18b82c102ea3e6a18bca1d03ca0c5ab9fc03f03e65cfc86897438f3a125cba0d26f077952be0d594aeae7f07240f9973d857e4342a57c6dd0ba252bab9dcb1f0b4a169c36e905903e6428aa57c07d0a4a152ca578824ae6718340d597330a4a5424059973986ba54440c4573586f2392ab99c07d142d5cbe29d84aaae175cbc20081ff20b1431e2d285a70bc6162c36d86dd2e16431ab97ce9103e63a82b85c60d0c1606ac23e808f222a457ca16803f092e4ade95b83bca85b023c15f915ea18f1b742d385a1163e2d7683d81f3218d2c7e0d58b1e927f0d8449f4b1f8ba21b7436d85e30b4e16842d285e52e5e2d74b858525163e13ac0d2932f150d2c7e361838f285a1834b85973306c224fc292828f2a1202cc58f84b1023e0d740cc818a963f27f458f81a52cd22a2ab99cb0d1622139429d949716255c2e03e8a00a43348641de4b5d83562d74305838f0d8650b68b8907b22460afc01f942d28c12d76b99972b169e) (ReplayFast.packedGroup 6 0xb403f808707e20404698887101f601d40c69255096e052268acc5912fa20a40f88d149ceb01744824d158d9a16dc6fd8d151b8235ac6e2858d1e3e176c41892b1104e39d278fc3fd1ceb31a46db4dfb8de21bb46fd4d1580ba4b6431a88310f4e4cd436685b712f60acc2028905011a01fc9ad858b0056078c127824d1a2931a637892489053082442681f119d233546668c6919de172c67083f9105137ee12796a498d32134378862d19dd31664be8209067e0ce417a884d03e21bbc62c8c6919d233546668cf50b764f8c2e68635108e1ae44188cdd0d864a9a634c3ab0de214641a2850f0a0e06dc6348dbd1ad6372402d85cd257a211c2d88db31b8e3c7c3ab4c6980ba37ec2da85cd1c8236049f187a70c6a4cd4418840518d11d5e20187569bf701741d586f10dde06dc42385890b1616c46fd8f6f1ef639d43604f7b9b02396c3698cea9ceb16ec02e86ef0a1e145426b86b90d8633ac2ed8d711afa39d44194f6f9bf637f43ae8e3e9e3f1d4c73ad22326c937ee20284011bf931664be8209067e0ce417a884d03e231644238e5d1cea1bbc7b78dfb19d2335467a8cdd05d21ae42c886c303d937ee7b78f1f1bf53dbe3778d771b0235cc6b8883b0d821ae425b86c307ba4d5caa84f1f85d23c7c40f93e31c253c7e37787a50f4e4c9499a9343011a12dc01986c11c0d37ee3778dbd1b6e37246d986b90b2200cc361903298b3213473a897d041207c42da8c591b7a33546b58db707fa51ec1fe807f011a3414017824d1a9254846e393d91af751e44184c598b6a213473a897d041207c462c85c91c8233d46c08e1d07fa4f8c3d38635266a20c4634c07f011a4f6468d802f1cb60934a908d5e98b3213473a897d04120cfc19c82f50b9e31641748d7a98b3143c28a84d503e216d49e886351062082435d8c590b6a21340f88e1318d24f6471086d91c3531a62028ce098b31aec0f885b527a218d441887a50f8e08244268c59199a35dc1fe93d91b0a1b646be4c5998b20fc46a54c598d761b0c3768cef1c7a0ff418d918b18b125f619f833905ea21342878515036e085c2d38dfb12fa177c2e185c709ba31a467a8dc91b021fcc70e4c6986720cfc17a8dd51b8a35bc17584c30d9e31a24bec1b7067e0ce417a884d042e169c6fd86f10dde211c78f858892e725cc350897c9e3f0eac19f833905ea07c472e8f1f0bd2143c28a83ab09ba3dbc6b58db71b9212ec17689729edf0eac72e850f0a2a13747b78d81262235ca7b7c3ab05d225cc4be86a119ea387470380332add3c7e28785150756137419f833905ea25a44d08f078d4a37241748d809cbb397466e83fb1be939761f9840119c137ee37886ef0a1e1714a9786c0909b081c42683f11cba37eca1583f91ba937ee0b98e5d109a082c0f88dfb0a1e145426e883b067e0ce417a83f11db20fe4a3e8db71ae6387436b82e9097e0f9c6348d5109521b9a6fdc173109a0fc428785151bf53bf61ff8df89db30fe41ff8df49cbb081c1058ddc909b082c103884d1bb930be0b98d76909b21341038c2e9c6b173426886c09bdf05c46a84da19b7201ac7074c2f9b5e18d49f181731add2136103820b03e220c46ee8daf0b76157c36b8dd126b63784aa78dd8908f1bc437781b7075216cc2c4483b8b7216ec6db47df9c2637f41fb8ce88f8716442c78e048f3351f423894848eeb16bcb94475f8c1622623a2c60f0c1a29b2336c4bb0b7a1a9a324c5bb0bb5159e36d93068ac70b042ca456186fa4a6c3c991888abb03b4ac444cf86b6183444c44558a4a4822225c36123e1062e2f9818b0b8a17ba173c3670a725392171c7db04d31dac43091fb20d907262cf92b6814700ec2ce81c880131b6c36e86c307e2551c0f88009014609a410590b92146434481e859b092e5cfc01f946122421e6c3ce84b724b649bc27a83bd0a9210d423e42698dba002405190a308023a8207ac79728c1028e36186dd0db6551c00481f107e21714051912921b6083444d92d51d7a4164884803107d64314174900c81471b74aa3800907e210041f980a307d63b1410692d281471b74aa3840101ea028c10582091d6103d636e86db07e610048a2915f08aa3b82051c6c30dba551c00483f303e2125c051972d202e031615f81a081471b0c36e9547092e10040f880a3057e0684740820d2005028e36e83f10b8a4d1474840098dba002485c80092a8e07c41f881c30db61b740519741008e082c9d5942d22be124436181a102e64072051c0090dba38d436e86db0012028c8af80c507e20fac80e954703e2070c2e286c3011e06dca3e9051092206841608fc9265a0ea435484cb01ea16220d0c2e906321f0c0d086351075031636e800907e20fac80e82e92a8e07c40e186c3057e167406293ab09220c640d0c7c50f86211c31a8c2e82230cf419b82f481eb10b484640c580564312051c0090dba38da004c5c50dba0024378862d1cb10026062800907e20faca39954703e21b6c2e286dd0d86028c72e8d831b9603d467b820d00e223c207ac2e9005a43146f7889b1b51028e1f88009014600241f885c51a250316a3986dd1e0e51cc36e83f100120fac7798d1d0db63cd468f954703e21b0c17480a30056014c8628efc814700dc0e186db0b8a4eac1e8844b087e42347cb403789965282004d4732a8e1b74004820d1e26)))) (q (q (ReplayFast.packedGroup 6 0x174200808c876f548437341e9908625ec71f82b30511078e0f18dfd0fee211a0f1c1e9109a0ec401985b703c64f7c3a99223076e38ec2cb8569277254846aa43b78de21bb412786292a4210d41db8d5483c721341d885b703c637ec71d45b787e20fac3ef41e39c7e166c0f48331067e15a4ad486011c7e0ec428c85070a2a078c027804b1aaa12cc68884630582127421b8c308ad300cc02e81f1049a344421b93a5256507a602e884d03e21bbc2b585b31bfa00cc0f48e130fbe17042b493d105c21b0425b916483d337f402e81f10de21bbc1f584d107e21b04170856903d2099c3178e3c8ad300cc99843a187fa07b4000831503e21bc437781b71052211c6fe83a10b6e0eac2c4858b0b5a16c40e78e3b1c7e15a426886b68ad336f40d983390dda0cfc17b8e410b7e0bac9ce86c90c8e49946378b9d0c0e15a22dbc3fd000220a44238dbd109a07c470987df0b6e0c5e37786b70d7212dc1708316905300041fe85b70fef172471e45b780020ff46de884d042e07b40f88339067e0bdc72082eb273a1e943e381f10dde1bb46fd8e3b0b6e1b247228e3f0e524df459e45b78dda31bc3068b9d1c8a0a4c39443fd83da143c19c833f0a2a06dc10485a701220ff42ef85c50bc20bdc2db84d306620ce43fb839d1052213c62986a11cc1213e18496cd1cc120a662b8ca10d4a39823fbc6ed0d4f1c9c0d587288b6f06dc2d3809107f637521fec1b70b4e024410481ed062a213437886ef108e16241fe8df5006639740f886ef0d4e16dc36e8e208d4f36dc70e939d0f4e4cd49ef43fd8a1e0ce419f851507fa0fdc35382f71bda1fdc2f489690d4a134c4d047f78fee143c28a86a50d46134c4e447f7867e0ce417b850f0a2a134c4b946a787fa0fdc28385150d4e1b7436d85e90956267c24b8e5e8d4f1bbc2dbc6b702be1ae218bd349062d0ff60f886ef1b6617041fe8e070b6e1adc35c84b705c23974970935f2a8516de36e8e0a87fb36cc0f8939d0f4e1fdc95441ed80022134674820919b107ae36e8cf881231bc437783ab1701000618a884d03e202440f68cd519ba16440f58ce107fa00040318cc707de33d436682eb0b6e19241f8877f19dd16de4268cf50b2216ec0f886ef0dda20cc4189223109e16dc25b86a70c8e0ffc42b8cf10776332c2d88d1a8b6f01dc4268c5924750ff642681eb19c216ec0f886ef0abe20c431a92d927a233d41708e3483d721340f8855f0b220fd4035890519ea16ec4188635256207ac9e883dd04ce0b8425b935919dd07b6048884d0ba2085c0f886d703da0ff4019859120650ff61fe85b91b6616dc703882907fa017c2dc88310c6a4ac40f593d107ba099c17084b726b2380a2dbd39d259221c20f6c6d7012221342e88217062a07c40db85b71b6601740f6939d0c6a20c420288718b7620a69ad8dfb1c0107b66fa86ef1c0e25f426885cd07d6162c36083f105c207b22dbc6d7062a07c42c88403105216dc43892231066176c324883b07de3722438c1f10dae20a4201859119fe4cd441b864910e133fe0f886d7105233fc43845b7880616442db85db106620c49118635273a21c69b28dc69053100c2c8803303e21bc437786ed0b6221c42db85db106620c441b92230c6a4cd49c092b3273a124421a869903a2072c3148dc110520234682805925e63492438c5b10806164437885190dde0d142878507036e21c41d58589257a16d42ed8837266a345a68dc49105a61a62438c4030b2200cc6db8649106e4cd44384d179b9233fe02e875692fb1bc428c83450a1e141c7038df507564af2048c6d7109a174410b897d1f2e33fc0f880911a2e16342c78dfb1c99345e016903299ff47ec2548cfe812321342e882170122211c376858d0b1e3464726824d08ae54f2048c1f1109a174410b897d1f2e47ec7e883fd00be0f5c42385b5062a24143248831106e18d499a81eb0122099c0728d1b0b9234e41268d169a7307c432488350f8e49c415990589a37173c68d8d3900e64e127e8c8471fa200b4682824d2a42371c42c883125624aa46e485c91b893f467e89033049e163ca908dc6a3f707c48fd8d490dae00bc6fd8fd0a3f71b5c0f883fd108e16d48fd802f2622357c2e48d5aa3f70ff481991850b1a099c31991899bf6392267fc3fd00be0f5c42385b50b66014c2e8884d03e21bbc37683d528fa1a4434c84230d860acc0e582d3089e113467f8fd1011a46143aa82670f8e416683782989fa337042c6903299ff00b40178cfe9f2f25f44268cd5109a211c0f883f926223dee67a8d158b9233ba42dc05310b525f6423884d12fa338462cc5cb19dd25f642685d1042e211c6fd8c591b6e385c02e858d1c3217244be8e1c98b3211c2d983a90de214641a2850f0a0e06dc95e85cb1cae211c2e58e491b8a163402e897d880a2412438c40527bd20a6016858d2a710fa621b92b2862b25f4104884d03e21bc437781b718b21a744148d151b7a35dc02e82eb0b7e4e743d287a7264a4cd47bd8dfd006602341f887df07560c5415983e91f2e073c43885889f2f0a240f18e3f0ad6214c25b932c87d300340278d5507d20f9a18ad39d0f4a1f1c17586ed12f60c54361838f0e5239127bdc1f1041236f49ce87a7266a1e9499282eb0d3a211c43892711edf0acc78fc6cf12f521c61048dbd00ba07c4126828d1a22) (q (ReplayFast.packedGroup 6 0x23e447a87e52446180c2c48833105a1724aa8869f1c6523ee02b8dd891e7015c3ef884d8de21bb46368e28876f0e6c39441eb8002141c28a81eb291212ac1db4843800239342338d188f872d8c47c8b5b0b1219842ee8b6087d3125c5a843b783d6015c3ef81ed1c520004a448e2f0dda125c1dacb6b0c162d6a01cc03907d107b637886ed18d907ae6a9805783de000447989690b7207b4a44884d0d86015c2c8885703d6357c36c8d6283d707ac6a4405791e607bc02b8d711a9636ca02bc1ed0b620004a4481b703de015c4798d4f02e60f5c2108cdd00be4d543a892b110864aa470341ed92d216e4479805707ae07bc00086ef0a0e1bb428a81b709561f0c1da81ed1c0a176c418883525621f1c07e8d71076e126c6a78171084233743f892a92a860acc70384b710860c642b59332876f381428a8507095607bc0008331067e2d4421081711342353a1dac96911e636d42dc81ef076a125c24c8cf11aba1b5c0b892a71af635f21dac9690f86145428384ab0b7223cc02b83d703de000419886ed067e2d4447d8b6b084201141da817105b2078459685ad076e49ac6ae43b78b720e8c42c86d10cbe20cc4188857105a488c1db8d58876b1bb45b585b907ae143c28a84d516ca12ec25e84b91afa4f644199223076a14bc21487cd10de1c524b4c8f300ae0f5c0f780010a1e141c28a8dfd12d212ac71f849716a210845c0817109aa35dc25e8b64970338fc198833f1aaa268616c82c1165925a602b8dfd11e60f5c0f780012912213421d8d5509322d444b4842091e7015c47989a119d227260fc8dbc909b16c442649a191e625f6102897383f63352479c05703de000447985b1291221344b4897d12e607ec6a4497d800207bc02b88f3291216c4426896903f636ca4b9c1ef0002015c02288f3291216c44269313056625a4361849903be14642838909275a15244b98ded1bf60934231847892e707ec36c8dcc92d31b0c6fe8d55093205cc6bb84bd2822156c8aa4909897634dc15148f380ae07bc4798dfd1c7e30bc36a859b097a45540ba8d5491e723cc0fd8dc691e723cc0f785b90da207ec6d98497282123ce0b9887183f635aa003c4bb000e1cf2421c6f10dde23cc2c485c91c051fc65ac8b510cce2caa2b1c2f703f24aba0f5c06b120904561cd872c80af07ac2d3856300ae045442685150a0e12ac28783d70d3a134c6e888431bd1045628783d70a2a1a7426985a700021bc43778507036e17742c48ccf00460054ac881151ba212ec4dc8499092e3534a448de880af158c0f580570b4e000437886ef0a0e06dc3f885dd0b12333c01180152b2204546e8807b1bda1b6c6f48f452aad1fc62d3856300021fac6f645638ac6169c02b8dfb00024ae42f685c50fe1213e0fc939c909b000437786ed291210ec34847f183de00047018e491cae00cc2cb92a90fe2488c9a7821f1caa52246ad45638b6e37ec0f580570b4e174400086f10dde0cc4376833f036e17742c48ccf002a077cac8824d0ac61b2442689b50c82490441f484d80461bb43058909109a07e4682484d886e040470194191a551b26459860b113d158e378856283d700042d393751bca00042d3937500ae017c0f785b70be6062c23e86c31cae15249f340578002015c0f58dfb19b107ae36481eb19d91b260008057808a106404e8057000207bc2f9818b0d8611dc23d85b70a924f9c6f641eb8b4e0f5c000850f0a0e145466e85970d9233c40f585ed0b8a12ac2698cf51087125c36384bb197507ae42181eb19e9210e6788cdd0b4e0f5c0f786f10dde143c2838515036e1a7425584d3092e12ec64e89b90bba1622364ccdd0b4e07bc00086ef0dda5224665843b0d221b0c36d8cf5097645522dbc0010a32141c6fd8c2508c507be0f785b707e21b24a3e8e5c8fbf000428c850708ba119c22d46c98fbe1b24000804f026a5642414c8291c1d1f7e36483f100021f7c2f9482987f633923efc1ef0b6e000438b94271cb91c5e28385151e9d1b2636481ef0b6e33a41fd8e128d9307bc2db840507f233820f7c5b707e207bc36486050c524142364cdd903df16dc0f786c91c261f7c6ea46c98d9201bc2db8d731b6e01b469680010a1e0ce419f81a303f60ba417a82ff93ee038c54141ef87f21b24036806f00ae16dc38b87df1b7a35dc17f82670b820ba40f787a5264a05d49f88d5485ff35dc6de8d310672143c0d186f1067e145471e862f0b920bfc72084dd09860bacab38a468fbf1b2403683f100020d0c19c85a710aa0a2c23d81ab05351c5e38b8ddd0b86379238bc6c9003a1bc437781b7108e16242d383f31bf91b26000804507e20272302cdf907e6383a2dbc3f1000216dcb3086048c53000428c8507146231c423045b7880a15a42db8dfd0a1e0eac0db85070de214641a285b3257a39046de80011ede509a303c2eb167d18162db8cdd18b2211a2dbc3ff000215a42008ce907e259822b4c1b70b4e02422b1c62d1c910ff63238562876f18141da43a18dde1c5a18ac6d1254d07b63688e0483d31e2c0c241e3a40e1922000c84d062a00040f683fd042e36f41d086c303c639042b480530b6e0edc0f48d548b6f07c4720939d0f4e4cd428c8507049e0a4c1268d11005a16dca3e905108c21b9c374855704c916de1f893de8ad3078c6fe803303e239049ce87a7266a) (ReplayFast.packedGroup 6 0x2184a9d819c90af151cae346f590ae268c299854b0dea208a479c8630955226e3b58861033a1274836484d87520ebc29a884d10c75374256485787520ebc42b899b0a6e211c2ab8863133e12aca6e923c90e3047caec48638a6e211c3ac871690af182444e484d87520ebc53c44b387520ebc3b58861033a41b408f865b0965211e1d683a92a3e1174421c6010fef02cc7ae4759892e1264aec471787523824705854f23911bd6430876b075241b40ce865b023e126c258899e8da70eac1d483fb220918a620c85f28ad315ac2ba8624810f0404043454d80b600c4aa544a589065254a5644738d1a5c9a225c35b0c1a149437d443b851e112a01cc59700710ed625694bf095d0c5610090e483df105c2d2885483db11342d483cd094a128437f90650a9a11ca03fc03f0775015e2e6882e8003015c000807f092218a203fc00100ae211c0f78e2d0b9617247078da1054638ca000c00100ae509c2d986ef0dda01fca4481ed062a1b0c348843b0da60ed43e1443b80ae104c18a86c303da1b4c3e1431580ae15a4203856908760c540f6800100ae509c03f94890cb6211c2da81ef0dde0cc428786ed067e14543ac8c950f7625f415987170fee2db45b885270de91fde26f87df815628023ddc6ad09a51bd62a596cb10460c7443087c70dea20d49ad471796ce2dac29387168eb30cc4376833f0d0e0efc4be8b7316ee5bd438bc54b2482208a2b4c43b062a07b403f800100ae509c0f7947d0d0e2d5c36987ba88770c540008057284e014c0f7850f0672141c19f8515082a58d4b30809d28fa38540378b57295a0bd443881a31942315c0a28aca862b07b40008057284e014c0f7850f0a0e145421d8415062a0274a3e8e1500de52b43698ca11c4212f46c2443b8002015ca1382b3108e16cc1d481ef0de214641a2850f0a0e06dc38b843b0ad24af46748dbd12f6390221dcce11c26104c21d47178002015ca1382b3108e1c5ca3e84131b7a33a44bd87588e2f000402b942700fe522442382b303de124434387170826355448487598fee390238bc1ed000207bc5ab86d32d1107b60008057284e01fca44884726a607bc3cc86870e2e414420a8413080e07b43ef84910a920acc3ac8843199633844848f7a90871bb41028b7716c2182c2ab8e528eb33554674802f09f620543ac93df1b791f7e00081ef00ae4d4ca13807f29121e64343871720a2104c2ab87c28e2f0d0c1988471089e11342ab8261076a1c5c3e1c6d71c891c5e3768ca906ba464472c8c79051e18ca369c6ed0e4d01fe02b88470b6a0004a1382b326a607bc1a183310e2e51f4a4284150826113c226826100fe38fc6748d110daa00b46de81f927be46143aa82670f8e41bc14d407f8002015c38b947d080e104c20a8799108e01fc4b98cf10da6143c28a8d150f8501fe0f78057108e1c5c3cc947d0826101c00082050dae16d4a1382b30a1e1bb428a87c30b921f7c375872d071e0c743e487c7266a20d403f93d926b6210a3efc6ed0e4e39623e1c6e709a62da45b784df16e51c5e0008057284e0cc419f945a8d9b143c28a84d319aa33d467082eb0976314a314d4850c52376234fc1fb1b5d16de20593908ac7386425d8e5687d3375425d8dec876b1c5c2f943158002015c2059660843f135435d41e382e6047202bc05703c60c5410f83b51c260fa467443b58002169c2b48ce108324dd470c421f862a015c10f8e1300ae000419c833f0ac60ed42e285dd1c3a36dc17b86cf03f2181a1dac0570b4e0ed437886ef036e162434f8dd50b4e015c6fa80010b6e4e5c47c84371a151a7e02b81f91b6d158e0f780010876226c6ea443b86720cfc2e28e1d0ac636da10fc3150ad2272421d83150ad237f41da80330b2e15a40f780011b7a01749ef875d0ea638fc91185b1291200e410f93971dd510ee2b48ddd062b015c18a8df518d2380a18ac1e3062a10ec1da805703de33846db883b0d3e1b5c43188571bde35ca34fc1fb1b6d10ee37883e9249233ba18ac057062a386401983b50b1a015c0f786f11b6e20ec02e89051c3a1724a29862e862b0ed4634820503de00cc0db86ef0de20eac2c6843b0b1216c472a83150b76371221dc5cd1b8a39d472b43e9800207aa1dac057076a385c6fd8dd4876b1bc492491891bc90c569a79207062907ae207966083c71f7c42680571c1e15a471283b51c5e1b440f58df90b2207bc21d8dd9049a343c6dc81e300710ed602b8e0f0ad238941d58df900021bc428c86ef068a143c28381b70b62522495e85891aa616d47198db903f61b3442b41eb9bf2015c70785691c4a1f7c00086ed03d6343c34f8e29086e0ed471783e916c61834587469f8de21bb4b7343b59bf210dc1da865b1bf2141c37685150956125c65743b59bf210dc32d85070a2a12ac24b860d176507ae3ef80d080af015c0f583b51c4a10ee0fd8db887d316c400081df008a081467243b580ae38b4378955a83d7015c6fc83b50b4e23cc0f5811f00ae1f7c0f78001036e0fa421d86ef0dda1a4434c86c30db60acc719849912110fa608f86f10dde141c3768515096638bc1f4849d0f86182c5b543b591e607ac08f80570fbe000428386ed0a2a1a7c2d884b31c5e12741da469f80ae38942dc88f30b2e015c3ef83a303de000437886ef0dda06dc47d93971a1e10dc01c8e2d16c6))) (q (ReplayFast.packedGroup 6 0x52aa0bfc78b1c71048610581e081f315442ab80f907b615443f2817f0a7215fc2b88121065e1b2491286010c4a0774441829329c22252090c551096605fa07cc551024203e420c817f0aa203e42388557003a20b42599205284512ce37684b2905b1bb400a92e309651b2600e801525c623c22c3c28f242905fe1ed817f0aa315fc2bc862d1c5a15420bfc57f0af218b42b8855702fe18842c381791cb212ca0bfc5530a9e15fc2bc862d02fe12cc0bc80830b0e05e436445878fca11c43f088ca82ff15fc2bc862d0aae3962090c3a9075603e420d85530aae108423883db0afe15c400e802305f2048437684b302f20cbca2888f1244a18946dd817f045a026c44188b72ac605e41d480bf105a34a452e8d2082430ea41d580f9083611c4210802305f200e44da88b3017e155c68e8d1f096503e61ed80f90356260a07cc3db109203e42c384b30dda04822c3c17919e503e61ed884901f2155c69d80f90aae34f425940f98aa6161c013801d002a008c07c920501ee3c34376884c90930f6c4244121824226aa426c039135521262bf8579047618b443b874d0aa21bb4b7489aa8aa338ac2a8915a908f1a64375482d81c62332415c60b0c1a247a364c023003a03dc1d683af0d9220ac46680e31a6920ae30588e10fdb10a41bf80e329351f96238889c8e6b150c26a464b81ca3d7a301c0391331174e1c192c287b7180c2e9873507520fc41ed87e521ad180e1f885790ae20eac1f983ff0ba6192c30145d38ba6528a3f2c5790ae24f3a3eac03913a51cd61d583a9220a0fe488546698a861562302c03128c2167415f879b109219a21edc3f10c0a0f6a38bc3fb080a100488346f587e60fe475b46d38cfe1b4a0e4c03f03911b4e1d483af04dd1816302847a8cbf01f4455460587520eac72e83db0c0a0fcc1fd8cdb096519761ff8ec08c0b0f6c1d483ab1cba181466f84b28c0b0f6c1d483ab1cba5574259c3ad075e12ca06fc3772ca900e601c80df0ba71c5c1d583a90c0a174c530855707e6387a302c71707560ea4302855707e638822e9c3ab075a0ea41d785511df612ce2a9854f0a39037e06f84b30ba600e4325c3db07560ea488283ff225a083486e45d380720f6c1d483f307f2442c10690d687b70f6c1d583a90ba512ce01c83f1003a005404e84b28c0717bc89644b381be00e41d583a90966174e75a859587e63afa259c0df00720f6e20086d281bf528c01cc03901be04844de91f311f10e7e24987d0824312cc3ac86f5108e037c4d686091145037e42680df007214ec43140df87520ebc47940398a66152c4a288f509660e7c1d683a91042208c412882b0f6a48b43b5886111361da4420819d1bb641b4aba811f016600e432d859b0c021f943f696c508c621ec28385091146517c30180b51242174c06f865f0c96255416e88ff02420394138810903fa1902090c92106ba24e439a843b237e1f544c5836d12dd037e2cd8595105a048406f83db08dd174e43d839f0cba174c4164945896623ec411876b10c2376c21b957491f714cc2a548f58a66152c25983a91046226c4b44863804e007400a802311f626ba259c71706ba14cc013801d002a0ea401184b310c623d4411854b135e22ac2148dc3017e5152431c4b313421c5c4a289bc8967268438b86f50a660ebc259906d10ce1e24404819d023e5adc2a589bc896725cc37a89a1096615e42b883a90cb6272443189b311fe436c3758b4f1d7a07e485148638e2e268432d89c9137a0d7437a84b310c6226430085330a96208c3b58ddb0166228ca2f89211382268c4aa49c98a762ee24e0c2b30ae200544d981e10566009c00a83a905820afc6c88f8f1b1e56e409c49b387560ea42f4809b0841268e3b5819d023e0b741b295b5248223fc1cd82a513160c1c4b749a18e2e14cc8f988f90a96208c4cfc76b10c225f60ce849b20d9218e299850110c6152c411876b10c20674836849b075a0ea4299850110c6152c41188612aea18043b58ddb0166118c47a8945928a26b2431c71707520ebc47c91f3137a218c5dc497387520944887496991ea26b2259c4b30e2e25a4299973889671c5c4b4835d0a660ea425988af0a96208c3b58861033a41b4a48811f0cb612c4451494586ba1d7a259c0b30e2e25a431880bf017a12ca318c5330c0248e4aba44b389661c5c4b485330de6161c2bf85790ae2160c1d4897312fa14ec3488731133e249c2a58823087656344a2863101ca3d9a4cfc5330a960d742998823104a1dac4308841033a5244901811f1242255416e91d311fd25f638b896912e614cc37983a912fa15024b9c3ad0752118c4d98973023e53640ce89ad0f1621a4836865b177125ce1d483af09da12b44d644b38e2e25a41ae8533075a0ea44b9854b10461dac43084b31bb655d4059860108c6267ca4888a31b8626b24b9c71712d214cc37985710b060ea44b9899f0a761a444e091290936152c910819c933f22bc00a83a9004603344d980bf1e3125ce1d4871712d214cc379897312fb23d4b884973875215c42c186910daa44a238bc9730aae154c38b4973875244546fc8df70aa125a64e785330de615c42c183a9115623e405591f324061a4c4de886709621e2473c484788e2211a482c09b0bd9211e29b884691f7182445548f9915602ac4ae45518aa215548e448f58ed6) (q (ReplayFast.packedGroup 6 0x181e0e28e610c0e1b8c72280011b5601b467c81ff1b9a085442786d30f46100c9338e0b23aa51c46b14607838a0bfc03683bd000236ac67c81ff1b9a085430341c585fe0ef40008dab00da33e434a8e61038a397c15f897b1b99071634a8e6100da33e40008dab03fe00c42d18759012238840e28dcc8eb31a54730806d19f20bfc1de80011b563734175897b12ce0af42008d6328e2382a34ac00705fe00046d586f10dde0cc419f85c50316070c36d80090b12397c16b82bf129d0ef636187c303161b3c73042ff85c200046d5806d19f207fc19c833f1b9a0bdc17a83eb1c424b843d3933527b501b60368df083171bbcafa406d831601b41068e4505fe0fe4710932b1cb10bfe049806d9b9a1b242878339067e0ef4036806f1a7a361417a81a305d20bfa1dec6c91c6e00046d583310dda0cfcabf809d1a3e506c01580431c16358c16a859f15c60af43ce8b3513ea02fc93787590779062e0008dab0d2a37344158e45041a1b4c0c58e60905700046d585930b761b5c2ed88331062499c31a91d527c6358c0b88d84862f171418b46d386720cfc34e82f7255d1b260008dab0d2b07cc6e6465f8f560622301c00704c20974052924c8aff08847238387068e4c0c04580730c020f6c12e4579800e0e1c11082a5237e0bcc0be83410cde00a4ae082808ae30cec19682d488b317cc2e28ba10bdd0f6e0038cc911e10ebe326845884df4f4c8cb929a800f09bc3ec80f9000d09be1378006875b0d3c1d5c527252903e61b98c04804f0a949424007800e22541d583af075a1bb407c80270a4e152c0d68821104605e48ca876b2a2a245c42b898d26f24f4c4b28933237e25341aa80c112850eb6003860287531cbca4042978e425202128c527265d033e1c0945680470df493b4007834a06ac0138527000d00761c1828f23fd001e2a58821233e46540038251003a008c07b92930d925b4c9e988be81831804b9040398e4237fa00ac39b0431001e0d580270a4e001c77280c10356009c1d683a9002a221c4578883007222cc2eb854b104620943b5884126f6190c44f8601242d00560d580270a96208c3b58821034a54341ed40078356009c0d280cf0e4200541b1800707060e74293854b10461dac14b950d11750a5e0d580270a4e152c410919f0e420eac1bf973303261a7409d84d90da50056293932f10fd001e0d58027019e149c39081a5002a15c406081df000e15e414b857f01a617bc20c86948aff239444188b711d203847a440d3a64e07ccac240cf8356034c01340c1818206ac01381a5019d08761be821c819f15fc29380cf10fe0dec445457f8a4e49da1fbc36318d5034e29380392a222332067c54b1042208c8ca876b2a2a4f4c48740c1800e06ac01380cf0182149c013854b01a611e21edd5071175034e41288410ba23b941d683a92426485a060c0071dca06ac013857f0ae20eb431180c108f221b41ed882301a6249c276892087b706ac479802681a71dac4309575119903064d980c0819f0e0c1488251003a008c067836f065a0694a9b40cf9dca001c0d583ad07520f6c32f847d109a227448d92170e4202f437f8f2d134d03061ed884c800f236c00385790ae2033c2f780d31056033c060820d21cd03061d480d3105644341d5912f000e3b241fb80c0905715fc2b88624819f15fc2b8862501a6001c1d583a9225e44348a483f50183266c48d80150046033c060889c81a7001c1ed891b0c1e266a003c3a90756106c2bf85710c4a0fc41d583a9083a44fc04788d10d86034c4158977225e443436f86dd0b3e454c00384a281a723441d483ab083a44fc047857f0ae2189439080d290c708cc87340d3802a0ea4011915701a6218c48f8f2a92ef15fc2b8862512ed260e05f8f0a92ef20ac8ab49739d9e07d485c496f86fa0394a4d49698002364424b8da4924327143068920923f08cc48f4905868624124aed717011d25661af940892ab0de493b492b97f2534a493c9270c1a275a415c82b1256183c4da494581c65bc24a1c3ad0752370c0c489870166485a49cd66b10452416000825c9207047c059818491ff0d9ca7148f9aa224dea47ac00106860cc4147825c91e7149c2a548d187560ea446848e1851e174a46dc57f0ae20eb41d48ee508ba117c29f862291a310742bc857107560ea4482841a91470dc460246d38da6149c2a58823104a1dac42088a313725ab44ac86811bfe59d437548a389be208c3b58821233e234445195152ba624841478938919b22cca8a892a9197599c41148ab86d248923eac0e52de1197e04d95588b070e24a3540278cbe264c01389cf061e23e2013c0270cbe264c1a785832c720ea41d785310a5a26c491e89bc804f197c4c9803913a60d3c2c18027026a26f4296963884df465411d4027804e00541d483af027219fc137465f8cbe250c1be81a511b65964455465f8cbe232c4ae88cd12061f5418889ce919b232c4ae83550faa2384b5d88cc91c3273c148838312ba25dc37e88cd834a236a465c2b311f1226e1af94d090f70d9c16c48778e5e01f23eac7210fa9160e2c189cf0faa1b4c4de812711f1160e08f86c30ae2160c1d488ab11f202ac09389bd09621a4c1d483af0a7a12b2431d115086e3caa424c38105e920b60e582da8fcb52a491687808d9321fc94d888a8aa304ec8be44b38d0e) (ReplayFast.packedGroup 6 0xcc43928b550a4a48e422592b5161a1804482421f8dae0c5a08ac06d07360c5c2e880010086085407e86ed16b201b4198833f0e522d0c08a8b2b05ae1a1c32d8b510a565b2a08ac3170ba20004021821501fa04541808b38822b0c5c2e880010086085407e86ed16b20ce419f973b05ed03f6000820103f63622021c31700da03f408a8042838b0b5c4438b2a822b011c19c833f02e60bd400085d104221a7c2878515022a087c0e284d500e202720e2c33f008e0ce417a86ef0a0e1454360856b0ac504562e8800106620cfc36b811505ae1b9c4438b32822b145428784d7008e071400086f106621bb419f94712d660b5417f81151056113c6ec411596122c4c58386a50eb1010e19c833f00da0c5c07e817305ea00042e882110d3e010c10f811507fe374210fc50f0a2a1b641d0821e822b0ce419f82f51672143c28a84d71e0e2d4a021c339067e0c5c07e817305ea00042e882110d3e0cc428386ed0a2a0b5c255804316721fc46e382e91af9010e00083170ba203f4108869f06860cc476c8efd00e2366c12d81150086027208ac001067e0cc416b86ed10662cd48f28b0681fb0c5c03680fd02e6045218cc6d90c564c142564115876e080408a8d6b0dae0c640ba8d4886331bb48ea82bd285e1e6c1c787c70e520c6436c87c2822b0edc1008115063605d46a0431b8dae1bb48ea82bd285e1e6c1c787c70e520c6436c82eb1b01045636b85930a1e1bb428a82e900ce4f8c67587a30f4a0fe493387c723aa0c6c1c787290db2135c08a94712722354208ac6ed022a3bf21dbc00106620cfc6c486d703f60edc16a947102e236446b3859107fe3a221dbc0011b120edc0b98d66876f16ec0fd80010dde1bb417480671aae3644a3885af1a8a1a4c1f386d9097e369a07ec3170002146428785070a2a163c07e8d890dae07ec1db883302e2359c0338ceb07f220a46c943b7800236240fd86d7076e359c1749362876f000436b8da5067e0cc416b85d10a32143c283851502e212bc6a2849b184e30e41fc86e707d6364a07ec173062e01b41db80fc87d30a3404e43b78ba201c4376839b0e5213dc37340fd86720cfc17a83170402163c2e8806d0dde143c28386ed0a2a13541cd81150e521b0c37386c10ad603f43698ed881fb20ec2ed88310c6a4ac41db80fd27c635ca1dbcdb701fb03f46ba431780da1a541f48317041a17cc36f83b702ea20ca1dbc69507d201b418b820d0be61b7c2838515076e1694369c0470ac74dcc9d543b7867e1a5403683e9062e08342f986dd06721b7c17b800106620b5c28385150956158c6078379076e1804a5343b78a2a141c2558001067e0cc416b85190dda1b4c1db4563867e0ce417b800106620b5c4b48797092e371c2b18e5a8f2f0cfc19c82f71b66158c70346d39876182c618811508b50ede28a85070956000419f833105ae38047268d9f1b82125c0f98b2c862f1a54036800106620cfc18b8cd1076e17cc22c86df05ae33c415f86cd99ea00046688339067e335417b856383e639421dbc0010dde0cc419c86ed067e0edc678888328d20b542e285c728e20bdc72e86cc876f001c66a800119a21bc4377833106720cfc32d86d5057e0b5c1db8cf50dba17143698c2d12be16242d28e5c876f001c34e82eb05ee25243ce8c14862f1a541f4806d0ac607c4000879710a60edc18b8da490a700041fd8d95105331a46d143178002362402e85190a1e141c28a875d1b2216944148d9326220c5c6d348298002362419c833f0da6024417b8da705d6259a3cbc69507d201b42b181f1006220a41db88530da6222c43f87971b9121fe01888530da6222c000833f06620b5c367887f057e25ea445cdc71cb64f7c967884e8da70ce419f83eb05ea1b4a43fcdc7057e409c4a78db30b4a0242429c03110a6386c6db8797a8c21e5c9ef48538062017c9ed87530ea2499c958946126da371c72d83178dba0c5a1dbc69507d201b437686df076d20a61f4806d0dda20a434a83e900da1bb41db85c728d2158c37886ef0a1e141c28a86dd0bca02446678013251e12dc26b8853275605bc25748538802381470388531b65158e00086ed0ac60454047456388b221fc2d2891926ea222c0ff856291171bb4414c1151051158e28a850f09a6158c5a9487f83fe17cc36f86ed022a38bcb708df887d31a5443f86ed0dde01b444588830a0e145444e83e90b4a12ac6f4888719b2374424b8401184d0fa637786f1113e0fa42bd85ee87d31bbc378889f0dba1bb444588830a1e145404884d3110e0fa47a28b2e913f001cb4d879c913b1bb4353806c912b06ac393488b80020cc419f82d70dbe083c2f9484d8a2a143c26b884c910f00046c682bf1bd121fe34a806d00021bbc19883390dda0cfc0b9817505aa0bd4369887f1066220e36f94f890ff145428784d700020cfc19882d5109b0ce419f82f51ade37b417684bf182120ce00088331b4a0b046a24833857e4b02415c0011b1a34241198de08f870bb46e4479d8bbe4f223acc0011b4e0af46af46d38dba062a34acddd00da1bb471281158aae0452303c05f07f64f9a2c7c0010b26163c6d243bd880a339217fc5070a2a4e7a0e2c00106860cc412d930b120901b60008dab00da33e40ff82ff077a071472285930c0e1a5471083eb1b0a101402d8ceb1b991a560008db11b55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac00981bb11260c041b8888f05ea04ec0b78193123e24e20c0c5810af606e4b4d818105311eae490871f0652326c1b581ab0f56224cb15892c8f5724841a5871f0652326c1b589390f5624cc1c396ad1142574c49b49398f1e467c3b587d925ea24b2499c92d06025ab44b6492dad5a2622490c71f125a254c0d581a71296230444683712c5622348dc9621124124b638f80130376326c48f832906920da408f8911034e05bc460888d10720bd405e8957129231840c149278cfe46a2490c9112902254248fc71f0a72317433f84b10dd612bc66992749237237c1c58946922f06dc48b82bd1aca0ba46c349179a8e0ba469f457f851a15fa487c9a5129e198c4d448e98c1a2582070c8c101c224b2472c72f2449236e48886631251234636e85ec912b0ca417a482b817a238a3a2c5050bfd163e04b8579839a083a28cc68d287110ee53d86a314910b2e3a28a110c16286a0ebc47908f6104c23141c585960d040e2838304420d7c19e8283073a075c16c82d503962b9c28c924b105606dc2bc92f71bd6335c21d44878a22145c269443ba5ee144428b817908762a0c35284d3151910ee2888517263e534c09d887509ba1e4c21d8d7f2da627da21dd6d313fd0b2e16580b30876149c93b854b063e24e221dc2cb03ae0e0c1af839d0876121c12c9624890f0e0c21d82cb038a46f4110919322de012c82192e5050110ee0e291bf035602ac53e8a49254610ec43742cb838a0e0c110835f2b16476ca1d825b0b5a121c2c782ca8eb3187c393458f8b5a0e0c00e85f70b86163a243c08700390b2e1c181c5237a0d7c110825b059250ec3ac86e7059605cc26c84868eb3551400e448787060d7c110825b239607540e291bf050206ac8ed82f30b26035c2438759112a1f7c53d830b14912256293889509ce292c0a2928a912b291c2a5837723c11d664f789eb09ce27b2243c38304420a0406b82cb00f606ac24380aa8cab0424254d50f0a95121e0848769104a23ca19fc0ab14c50b2e0e2838306be476c110825b03aa0bcc8df82810b2646f4164943b073a0074aa2833f28760e0c1af839d003a17dc754822104b616b48e586210e46235425441d7844207141af838303ae56ec1a0834683af07141c1822106be0e7414182cb2326075c0e582c705a60d1c28c882b090e4dd41f892b90d861b740b78dd31bd6379c6b685bd0c8e0bb43ac448787060884165919306be071416383470a3220ac925839d090e155cac08654905701d4140448784420b2c8c9835f0706071416383470a321424243851b08b6492c0eb8049084604d49d5448787060884165919306be0714163834702fa121a165c38304420b2c30e8de28ba71bd475944a995122a0c547852312a90b2e1c181c50c02022c8de82cb04420d7c0248283073a17dc2c785c90b86174c972833f8c3e1b9c44a41c587060d7c1ce833f0dda1bbc1a186f10002010c16b82d5038a241412d85a909521a447d986df0c421144b6844a986be0cfc00082d507060d0c0e282d7120a16a408f865b073a010c37886ef0dda1a1c25482830e4e06a42ab882b2bb2235446f482b862e021c2e1841a838b06ac1af833f00020b541a1838310560714140482b867e0d7c00082d70cb60b5437886ed07060e74af096b310562344000821091a3047c37688d102ea36b2468d5d916310a1e14396b10b25233610880d311c522fe00b800d019922ee25990512c7d22de09a97288a5714ac3e647e58fca370a459c3d908dd22be7c084bd1f59227e2d1922a913b1d3cb6941638916058c26b488b86a2567243fc76b10c2587a429c11f25e120ee0e582210c02464a41cc5390a86156462e867f2e52525ca56805118a120ce3b58861033a471437c483186ce1c3a12bc03103ea01748d893d0848f091c12b834690530bb41749090904f40041758fea8fe301f44534757a646233a324c099012a00a22c8c59100ba07f43ab8d990c911f1e16d93532d890c6e1b493290cd6489430a831680ff172491285f7063501b62cf806d259601fa34cc07524a9021e2fb85cb062d0166327920f0d3100b602c802d010d1f0e42f8867233e1e240ca87a3833a393c6ed479d867e1bb4198800105aa1a620c8c0e3085206423cbc5430d791d6641384c3257d1b4e2fc80a90865001e003957a8d9b001cb57469f800e583234ac0072a6519ce003867282cf001c0b34689800e3e4a2edc0072d3d164e00395aa8b1f001cacc4229800e08a22c4c0072b5d158e00396448a33001c6644507800e517227bc007282d0ef6003923e876f001ca8d43a1800e4b721a2c0070d110c6e003928c862f001c2c44029800e00a217fd2530aea10ca0a3c05b021e051c036421f8e4e01f20f6c071107107ae10381ea8243011409041c580924c2208ac047079d03f6148872c80db00c49ca4043862e1744036800106860d14198833f01fa010c10a8115077a087c0e2840519a233c41ff8cdd0b5e51c40f6946f05aa332c6768cc504c60af41198b06843f101466a41c580020cfc198865b05ae174410a80fd0672101466882bf07f21b3467083eb05ea33341748b26822b0c5c2e880010086085407e8331067e04540e283170ba20004021821501fa0cfc19c806d043e2d5c36c82f71672196c08a86ed05fe1cb45a186ed16b241b4afd81a7150d0bfe3768b5900da) (q (ReplayFast.packedGroup 6 0x6ec0db836505a900960128491031e256c4b082e3075623cc4108823233e1dac430917f11d2047c32d842b12ae21e40d788cf11820dc40ca917d00c204fc3d14551897e49ca215c8d3090646a435888c10a02154426b43ab869e25241b683aa85c70094248818f12b625844af82e30daa257a171c879035e5764474885f233e139c184895712920b8c4608371032a45f4030810f0f850b8e0dd838902d20bd2012c18f004a0b8c4ad895f09da254a171c025061e10aa012c853004a270c4b084df13960c04ad0897e804b00944a9834f05c62304467894906da5d1417188c1119e25241b685270936498a171c34f06e20b8c1c84025804a004c09c88cc919f06ec70648cda3e606ec18688fd2b620c043c7896d2b4238344db88cf09ca45f4adf899c90a7063c4e8895b23e626ea35bd4fd0ab110ae4ea895f23e626fa0c7c18f0d6e037442989d511ba10aa429c18f01ba1adc42983730855214e1878960885714cc2b985850d260d3c1c892630fb625ac3b588cc81bb1adc0c780dd06525b8c0d388db036e10ac299834f0722214c931442b831e03741b2842a831f069c35b81812b4206dcb1f88db031e0d944a789c3125222c4296918692d321f42b08888831f236c1a781bb036e0b54492811f11be270c4bf852d031e061a46ec371034e2372478c365124910ae49481a711be10ac45848538cb61f6c42982da8d6f1adc4788181129f06dc486c90d0cb657cc16d490d8a665b2a478c1b7030258fc1a781bb1396270c1b9852d034e237c478890d129e0ca41b282f5125204ec0c9878f0ed65434458494f86e606041a781bb036e0b5408f871d030d24364e5969112fd23c60dd81b70d3a1a944bf82fb05ee04ec194819305aa1e3c3a3c11f0e8d1ade2bd85850d6e23c41b9890d13aa06ec17d82f702760ca41c480dd11ba257c7828192921b0dcc2c2857b0d6e06ec18782fb05ee04ec194838901ba23044ab94b9232e1eba478c8f113aa271c4bc86a5231523c6184897f12e21a848c548e98a4a592246dc37106da230a466c19d023e5ca21a6c34b069a2442438c0bd03050e162bd8573036e0e1419048298fb257ba1c2d2a1070a1b7c36e969b056e06dc0ba817305b60bec41381811292258c489897506a60dcc1d54385a54217a4b4d81f102ea05cc1c243998d8606dc8019093209a3edc03382e9057a00ec9a390c522061b6c8804385870a1b6c801909322063edc25f93b6870b06dc16d86e5036e00244a78fd920990ade1cc82b710520ca40dd81b705ae0b540b786810cb60e1441386db2542034c438890690530e1415b839907020ca42bd8585037606dc35c95e9104f20a44134385856e0e641c08329037606dc1c288ed05aa05d4b4d4385865206ec0db838505ae034c36f88b9836e431c8264385870a0e044bc85850af61ae40db876f8d9e412a1c2c38112f207cc2c283810af61ae43679090856f23341cc83830026008415b890d1112032c8e142b7856e534c15b88750f26574c44688750f26574c1cc8381111e21d43c995d310de0e641b582a10ede221215bc39907060e041c2836b1172230446188bd05420ada466c39507310ade3b782b6910704ec424439991e20e6419886ed0b0215cc1ce86231106236c95088cd2d32241a441c5810ae61bb43118585110625a4376888711d237824b4c887122123c61cc8331037606dc4788969073a1b7c16b496987320cc437680dd837606dc16a813501b924960dd81b72a060b5a478c39911b64a843768907119a16042b986232d31236e0db8ddd1b1a07dc6d74399837206ec1cc836311e10e664c38969125214cc1af8911073224940c089232b625c421ccc92906be15cc2c286c311b61a4c1cc48cd836e23321ccc35f122206dc1cc95d92106047c7ec4969930e0e644b494251e2606dc119904c930f06e40dd88f191e20d1a4b5c96b13aa258433289c292d725ac4a9866112bd25ee36e82f692ef07e4816496b8cc6199c4df49698116476c2c085730c460e6487b48f18026006c01080cb11e1259e0dc81bb06c25baca1b834692cb27344ad866313a1254630f83692dd525361c2836323b5250e09388ea927316042b981b9036e3cc43108262925b006c01080f72af222e40718f7c923f21744b041818356247c0c0892d132e22c40d388df06e2585497a492d923e597c44981a712431f84462491f830222344b081ab034e252cb0c88c0909306ec42448d383765652464c4710ab106060d381809143004c01080cb29023cc23d5d3c3274d0606490871f036e1eac0c083291936233c0d588c506020c3446188b52b42234c27088c9013659ca0c0c1ab118a0c0418688c3116a06ec17b82f502e606dc10a81810db653123d5c1ab0f56248438f85390dda004c0dc8025036e0084450891f298a52041b4867f019a48948ed813904b618040ee892d06020dc449c8933017e06ec4b582f502761eba499ccfd057a3402496c8ef130a0dfc14680bf22e624c248fc8a1035624b41bf8933122a258c1aa80bd031e247a499c34b0602244c05e8275123f004c4998183023e247a49bc303061a258a496c013114206ac38f81bb05ea0bdc0b78173123e06040098021019606dc14e892d1d0620ac47e81271dcd24b629c85810af615cc00d80210bde4fb438580f70c4a11c4b2841818036008407b81809143) (ReplayFast.packedGroup 6 0x1db407085810ae6004c0db802107360a3c31180cb10562d74306892c83cb06a401281af034a03841c581790eda06a401285250a921cb4477854b1046079436491da83cb0a743b683652b620b8a0d7c0e1051a0a442678914804b1db40db965f121a00920d4c76d035e0e6c39681af07361db40d483ab132d06a61cd876d03520e6c3b6872911e206020d7c7f1035e08bc070828d0eda06ac0f2422f8fe206ac07081af051a06ec0db964d02e605d4981813f129507960c788ee835f1db40d581a9831e2454449945f132d0386117839b01c206ac3f840e1835208bc149839b071e16042bd862f01c206bc0f28525087a0bac1749323034a1f7221ec023125d08be3b6822f0e5a1fc41d6843c8f0b0dcc94b4757901223ea21ec1e512620e5e1be83498a4a49da117c76d031e069c1a441e581c206a43b68997128e25fc14981af03ca241a070c22f01c210f2117c5810af618bc0d4876d07360e4c1cb8293109224e411781791cb2476a117c1bb05ee1a7409d8173036e05bc09f822f23b6207449b88ea845f06dc28a80431ac65adcb2689430ead03860d385810af616142b987850eda06ec0c7834907360e4c1cb82f7114e1a74070896883531db42c0857b0ae616140d4878505320e6c1c98397114e22f4458888510fa22241ad837b045e476c6e68f3f111e220c98f422f910a004c0db80211b52032c68e8925045e223245ec1a90b0a15cc2c0857b0f0a0a641cd8393072e0384453cd3b1a7a476a0d4c8bd053205e4009802107360e4c1cb81a923b6032c45388c31245233e0bc876d00260084458899712520e6c1c9839723b6032c461c0bd1a3d22f685a88bd034a23f245ec1a5112522b68ca919f1302064a450d48d25d120ae471882b0c1a3cca3eec8c3116a1f7445e476d80361db41c98893114222b446783891309233e00d876d0726224c1b5887d069e233c44783910fb2467c8ca87af1303532493948cf80361db41c9889311420c2445648a18eda0e4c00d88a113011db600d88cf0eda224c148888b0526222443e855d11091db600d81bb071e26043b688a102de22b417a89858612223a4c0c89303762234180830f111e22b470681810359233e00d88811302233c4498985119a0c4c4564985803622044c088cf0dda55cc0d6829b0716476a467c6ed0736233a4c0c39706d20a724bcc38b118125c629f871292db075434f496b81e603c401481672bb9259e37f8d268a9b0aaca8040f58a9a07fc07a47ef821e1fba004c6e500121baa4b0c4712a091d76200875c92b7509c22f49578c163d7218ac315011d254eafd964890c7218c785479d8dde1e72123c001048d25360bc96528deb0fec37a4595880216524a5c80122e922861b388a08cd314d433449278a7a249a0b1c54702c525261b09200926b0e0494446d38a6a525a239c36708e518a610686288acf168c2b340a38586028a1a1c3350685112622486d28243169c090490586622412499c6172a7d245e2079336922300046c6422f846608ba47bc6ed2c59141e1c3850691d30d5474345db870e176a473c33d1f552376199949891b7093cb7748c58b4255da2c4c5a121150d0e1a18588855b0ab432c48c18dda4c3a450c1bb036e53d243cc967056d1f760f290cc869b0d3cb7b434990f2231449840e181ca038c45e401b86921bb4009801b01c20da41a691db02f255cc4b3839b05260a3ca408c3311ce23dc45a80bf2bed0d361a68393072a2284460434d86d603841b481b9036e23a41c5834d04c6180430f88dd27f658c449a434d91d20e2c1b58389122203841b483490166245c798853f0c3e25441a6929105365a8403d809b02161da43ee8c0511b5245e1a4872f114124461a489750156256c180898e81c3004c01080cb01c10d3638887130dbe1cba070c0e112220dcc0708917069202ac1a69190875b0dcc1d649118692244248bc3ad11f924464c788fdaa26245246dc98909d62602070c6ed06c6222c460839311b60e6c8ed8c3301c20a4445a894511c5038644588c107260e6c376836323b6236c47e817502e61db442489331292245c48880e12de1252605e8912926f358415e8da89267301c0db8cfb1266038247ec88b180e508a474c3490359236e1a4839b0fe1234e1aa8dc2919f0e4c61991da900324dc4a5830712911f060db8ef503e63bfa3b6c1bb036e4f0221ec1bb0f810d260d59643119e228421e8f2b119e590c0d5843d11420d24789443d817a02fc48a948113090d26b2181ab119e233429c85810af615cc46d88d30bd611c44c28429017e14c41a492250c02189421e828d100224c43b69340869314c405f834906d2370c48a87870c1e4f5a469d643119a06ac4ca88cf114214e4474922506d2245405e8f330c1e261423888d3130123a646d9643119a06ac4ca88cf114223f4a4088e8918b0dec46248fd8b0215ec2b9801b0c4a2454238844d017a260492985d51e3a0fcc78b48e98c0216042b98625051a23769fd893091b7590c46681ab132a233c450857b0ae617b4477829d0bae52044c280bf1e5d01b6200806c91a7175479748cf8e46069cb218920919b0b9c0c048c1837206dc1b1825b056d222e0bc86ed129921e649888932cb22312429c0ed1ee51f0e292888a885730dca6943ab831e2742171c025129506be1b0839b072637346e591da827f))) (q (ReplayFast.packedGroup 6 0x1b0c1639091211e06e47ce42c7809e0ff436f85070b8a16d436182c71f6a43fc24d81f928223abc0b99000858f0ff436f85c30d860bac035936d0fea1f4c336864721f106e624d82c11211013e1fe86df0a0e17142da86c3009e06e403582c703f20bac2bd82fb02e216047564585a57e4db2163c1b9009e141c2e281f9058e3aba0dcc04f0b8a424402783fd0dbe141c2ee85c50ad61b0c0dc82c782e20bec413857a83733a4c02f8593211e0a8c248849728fa4212027c3fd0dbe141c2ee85c50b8605d402790cb2192161474e805f0546124424b947d2139013e0ba83fd0dbe141c2da86c303e607e42ed82eb0af6013c03585811d19013e1cd85df0aea15ac02782c703720a6a2edc50703f207cc2ee81750736010c2ef85c50ad63a3c027959f058e0a6c4a692331d99164e02f81ff0e7a40ec2488497205e01449d545859d3a07fc81c404f809e56421fec5c70a0e164c2c2865307fa05bc2ed45858b0a3a921fec5930dbe141c2ee85df0b8a171c36186531d2a42ac8568fa103fe0ff481890950d13327c34446538b8e170c28385930ca51b2664f86df0bba177c344d05128fa28c429d96fd08c2155c4364673854a06e2329c1f91d8518be110828a8c070ccc8ee45938dbe141c2ee85df0b8a170c2e3856b0d86164c30181750ca60484317934d008e4eac3df853b2dfa553c227855703ad194e16d8649a27e08fc1b282d9066658d41458ff48c5f07cc830905f1f220ff482746038d86171c2e285df0dbe42ac85685db02e201bc7d083fd284242522edc5c70b8a42b47f782fb05da15ea2c9c6df0b8a171c84390e103e60bac820857b024244fc17d82a506ca2b722c2c1f9210d141e2ef85dd0b0a2d5428383ad1685141e2c985df0bba16145aa85c50b86176cb0d8b510a42152c410919f232a4f4c58d81a5150e5ccc3d796c702760bc406b91df0a0d176e2938b59099e152c5868821003a46549e98b1a8b27177c2ee8593168616145aa85c30aea15ac2ed87210a4e180c0118b1a8c072d6400e8b0d0c46183486145db8b8643322c9c5df0bba17142e185c706e61c6c85490cb10ea12ec3c98b5309b204ec8be8159150d16162ef85dd0b0a1c9438f8b432c0e2d622c2c5c30b8a171c8bb90cd2622450a2c0c4bb26d24db22bdc5dd0a0e590c62145078bba170c283801d179a17442b9c37d0ac747a438d45078bba2e5452081ab2a26315221ec5c5169e070c31442c3858610f227bc6470d8e3be221ed64b038d0ef62e286dd0bd50ede2d485f90049004e009896a8757004c32440878026021a03fc01300fd0c6e009831a8733004c30140578026015a048c01301210e1600986cc868b004c3294317802619ca0b3c01302cd0ade0098688845f004c2ed42038026164a0f2c0130ac506ee00988f68373004c28341b7802613da0dac0132ac1063e00983bc81c3004c1db40dd802620ba014c0130689009600983168043004c014401b80ce4dda009c01303720ca40da838f004a03840db80d3031e06ec189830d100225ec4af401383ca006c0dc81b5071e03840128013037600841b280dd01961f040d680bd1c1a0c1c48941e5836a0794458894f036a080c07041e5837206d40708367040506e60da80e10372079400d8203861a22320f2c18f036a0794117838f0e5907960db802501c2034c2bd81f10ae617b20dcc02501c206dc069818f03e215ec2b981bb0f5a0b5a0dac025002600840da81b91126080c1b080b3019a5bac4a886011eba22c20dcc18f036a009407081b701a607c42bd8573037606e41b085ed0dba1b7c16b839510f23d144438173109906e60da801b132e23c40c7801b03c906d607080250026008415b89150196224c05e87c0831f038401288b8830312ec871413f893600ec3f740e1831e00940708385036e083c0ba813f0302006c0da888c830306dc0708025041e05d40b9818f03720e6401280e1070a06dc1078175027e026c0c781810ae616143499101036a259448784f112bd06e607080252541063e1d5802501c20e140c7836903021cb20c7c3ab030200940708385037206ecb7586010116063c460872c831f009407083852dd60dac30083ab03020384012857b0ae606dc108820f02e60c8436e82fb104e25d4447801b031d0eae01280e10af615cc0db969b013605cc0ba82110642010c1cc839510f106d601281b7036a3eda1b6c34b2ded063e4b187c312fd060607080250af615cc0db8321004a03841c281b703022f5409f40e18c5e23bc2c0843d120e06ec07083ab06da383447640e18c5e23bc2c0818f12020384471462f836e009415b836103720974300843d1116241c3fb8202887b10f42c0c01b110110f645a843d11de0dc4483818f252e240221ec907004a06e40db82b704060d84059825d0c023d721d5c351004a06dc1c8886b0fb5080e01281b9036e4eec15b41f7a06e07dc85d81f51da107de10181f71d350b8e1b38696845f23340c741e58e52060439641af83e643020d4ce6704663b6a070d51311010096070876d0352152401288b1035e55cc4cb81e50e5a099c2bd85730b0a06ecabc891f0fc20d9448d8e5904510796a898928835f00943b680e1051e24a41c781a91162233c4a288de804b06a4070802503ca06bc449887d051e541c442885f089506be0f28025124206a401281af03ca) (q (ReplayFast.packedGroup 6 0x152c41095071582197c57540278a4e152c41091952a0e243a005c49307360e540f287210e461d6c0d28909004e149c48688c305c2152c29388211046467c3b596c72ba6036c06c893b178a1ebca93810f02960494005490d921224344894027804e410c30f89092cca45bc48a8527121a152c9428820921b48748cf91952ba63004a3b8bd2804f2424293890d0a96247c4108823233e46543b595d311a630045e29477004e2f4a490c57129660b6a48fc02317e5246e0e591cb04be1bfcad6491591861484579491395fa2b341828ac091d71d6c47580fb1eed243eb8a8afc921b2bac29188c292132ffcb348afa893b3c9c78a849d1dd1241e62e8f090c2606da249d643092524060db86e48eaf11c41df841c8927124c3ab875a90bb0da464d44938eb6124c64780ab10ba30f2249c3ad03ca1d6c29395130a962e9c41183690ed6124c63f94810c3e410c39792910d02321cb568c1c89271d6c0f285270a962084411876b0ffa149c05f88d31cd2547494f8429183a18043e896650926321a47ec14b00174c9400548f78c3618540124883ad9a31220f2c8830356079464981e50eb623dcab88afe91ef069c44148f186aa0622441c1e51986220c1288afe910706940f28cc3075a324a0f2c1e50356220a477c6e50dd610f422c48d9917e4b7a464d1f70e8522f61e584b0910707943ad96070eaf069c3f08ada83cb581c0f243499106085a0f2c3490eae0792444d1f111911d5e3ad8757177a06943288afa8eaf1d5c0d28525265e22f23abc52506c20a3c8f8971083cb07943ab478d91b2152a3abcc8f0eae133c5d34757991e32443c68c1d0eae47323c6cc911b9e14941b281350a962084411919510c251dc836888918910e5e2a5878d2d0907961cb8349035a1d6c0f2945f174d233e83680b3023e47620f2c179191e1494396854b10461dac430819d20da047c32d81e5183a4d9c6439463001231d20f2c52503ca2554624480791b24b1a1cbc8cf0eb50d2640381a50eb60e5c1bf83492cd22ffa476d42708c5237e7ac88df03f2106473648eb81c655aa471c2052d81237e7ac81fb1ef1201e6478525100d2366411876b2b911d3e3a795d2872f0e5c57d48cf8c1231fa466c6ef1ea9232e1b291b68f47123c9d543a387461e8a005c3a300151cce1d187328e7f0e8c39f473787461cda2dec7150b7a11a2403c02317c10c96192880727a5232641188fa918f0d5c3af439795fe0e5c55a48c380462ad245ec4cf154522e6a838820911f2bf43518acc8ef710a494d80ed2489123e008848e8eb71d6c53a877b111d22d6a40826520851d6e293875b069a295244cc35d2ded1d6e3bd81a513d5039e03080e708ab1dac430875a86f70dec07684548eaf1d5c433477b913209bc513475b87460d74299819d0312530408780350eb50bbe1bf919f232a0bbc3bd48b186be22b615292410ce522a615293209133226451b83551151226644c8a1506b222a61288a750356464452a48a791964b1a44cc8932c862952449c28f0389223e0d389ea911b0ca494247898746198c03091cd2bb2219c08781250f12052c6ed93930ef119ce3c7886f24e61ebc34e813b019d0e9e2d783cc874b1a0433943a38746149c1d383a52a4a5c42445c68711351eb635686a900490e8e3d683a32c8626421d1c7ad11521eb40d283a311b1222632d94d0910f17e491248858c361c4a441c0970226024c0104881abde22b43ec487d8e5a01f243dc2f10f5121e62168024909b150c9a54849831e00841e584ac8d1b1a34821482f809a46ca415c71f2901209e99692550ad600341e8480187a21b4a3fbc5cd05bd1fc61e783cd001a50f23d6d6430f591fbe1e395228fcf0efcae59697023e1bfca6f81828fbb1daca9a47c3854a56522edc3bf0bb6196cacb962f0c021fdc94e47ad83561eb40d388c68f835c3ca8b43a386fe0e8c1d280e3248e55323d6c3a3074a527ca69476d8a6e232239ec54729591c961af92d083db17340f6425785e2095a366c20303451b260558a7c8d133b540fc90c08ce70a9443d466d804613f44b7465fa58e194e91088d28c930d7444c45db8a765764836811f10ce3d849d745b58c2600922c2c64123ce534a2c0c5390e2515eeb7c8f628a0f0a3472343fd8bbe072c8c985891bbe089433a8024867f1134ab442c785f60a8e34e871484630c8c118865e852b3ac40fc909284970cfc61541b9a84e1a1ca3e404f83720b1c02786df0a0e17742ef85c50b86092c86781f303f2420476f86490241092e28386df009e0b1c0dc829507fa17742e285c30b8e16d425d82a304960b6c81d81ff057a3a7c8d68c28849712ec14a85dd0d86092c181890909221264a3e909e8497177c2da857b0fce427ca13824b26a50a8e25d806b03e60bac15187e7092241f4a3e9124852b17147d48fd703e607e41758f991ce215ec090913f0497092ca6841b9809e0ff42e285c30b6a1b0c0dc8fa71faa01ac25d864705d616120dcc2c7009e0ff436f85070bba16d4361849b282216040f981f903720b042ed84b1184e0b6c1cd8c73052a0c1c2bd45db858e013c36f85dd0bbe17142ed81730d923f9a2edc5c50d123a3a2c9d0430e5916061fe86c30b8a170c0dc90ca852b17742ef829504965344a1384b1184d0a562ef85750ad649e43398294858f013c1fe86df0b8a) (ReplayFast.packedGroup 6 0x12a62c981630a92149c0d684a90ebd09a61ae82688b2715240b189950c6624cc0d68593131526561d68527073e008c51046e18d0223fc4ca85030a021ab43dd86e107be0f943cf439f875a0e7a4d8c54702b21b3221cc5490e5e058c39686810dda10e48d7854707160bcc0ac95d70d9926be07d891284d309a4437439f8a4e152c41088230ed61ff40118bdf073e2f7228cc53d0a31264607180e5155d10e61d6843912a32884465c527004510e62a4872f02c615243bb81ad02b2151cab983650e8207b439689390d02264421c84790d5a1b7447b895101aa5a0c4654991875a058c2a481ad03da26424d6c365238d26ae28194d6935305ac0b28912934304d4b5c499b8862365a4cbc2250049265647b8dfe8b27164c3d6868503861baa4c5d31d0912056426c89390e5a1b9437486850b8e00944c4c633126526162e685c5084524f604c8176919724f41b296fb0a0613541f092ed074224bc46549518db20cccb7c8931290a5b4221cc94f087101de24184d300ee4d2a474c549035a058c29d848302f2151c48a8483026a056498e923d07a6015c39e4731871611e46df82f30a8e120c248822d0e62056406a86cd0c6207541e3809907e2023c88a89732705221e4c48857aa62026ca1541ed890604d42598159263a1cf40f681769007008c55847718b8e13623afc38b0eee056406a820301ae04c43b8817689b7072c3a54439930a1b9a1d4c53f0709058e0b183a90a4e0eb4517846b14a6152c411876b0ffa2184a93811f2d72294421484db14b2473452d83690a7a548c1d884390c0226a491244db94a228bc08f8a5306aa249c3af8a5a88d75444b5643a982c6590c23583a909b6149c2a588230ed6234ca93811f2d72227456b44db82c60ea4241846b2c8605e42a3852706aa152c4108823232a1dac43088d32a4e062408f96b910ae4c741eb85cd09b6266c8e68c850dda14f428e84af084e19dc40180d71315136e98e869d2a5653b462243a988d6590c1d485270a96208c3b596ad13290ea623596430a92136c293854b10461dac43096ad132e322c8e683a91919136eb21846b0a92149c1aa854b10461dac43095272d5a265c0c4811f0166136c64686f90cb6255462386b112a111aeb2181630a4e152c4108823233e4654916876b110e30844d589a118461bb429e88e9090605e42a3851d084e51dc605879102d2035c235873c9357590c60d9643110e13b461049a98a921cba4d0c9a12b923062443d6430a4e152c410919f110e23a6b698abc910f590c293854b104248b48ca88e92546302a1cfc527017e10a4734839f253d06ee44381ba88d70f5c23549a1ad2e5374b5c499d8a4e0db2474c79102d24ecc06b83d708dd136e0ac89270c3e14fca409043110a1b6498e84d902ee136cb0941638a92058c29383ad145e152c411899d0ed65ab45299527023e21841aa89a114b623a437c887f0cb614ec258847520a2023a4d3c66d155526963368ab893472b64b568abc9343120c29e83690cfe249c94890432741058e2a481630359265644e8ad89327032448941638a9211ec0b18993090618c406a872f071624da4c9c163075a398a318c1590a8e4c743fb84d48a3f169c2f541638a9211ec0b184830a3e056498e873d0d5a0b7cb08893682c7152423d83ad0c62058c4c8c527132213ac0118bde932319b45ed46318a4e264c2a5882309d61dac4308995191a18c44c84979844225e20b1c1590a8e05e4110838b01aa23040b189a12e322f1c26a4163ab420b7c2bb86ad02c60ac24d0c19709b1267652c84f1149d266e05f8c829333012c972499791a6549c0938c7c92974b344a5499598fa201c6464991983632346ed88e91321264e6398c1723e631ea4c8c08f01665b924c7c0472675147e0ac872d06d2147a4a5c94b14e126360a9815d02260e84609498b8f221ae22c9c6d90b2522161b4867d1109262614d90ec930f2ff43048bf0930b0da42ee86df130323dc389497f93be27a48f989f09227244c063802092f751f4a65826292eb4a6c510496f9e523b340808f7492d7085414d42af855e5402092c12515ed25a60718aba92cb073c012496392c6308464c86671915258e98a8c230cc2306a4afca4b09da29124a8c72d0dc9253e281943e929729fc3338a3a928f27a427689ee92870ceca19493b8c3a185c012491392260082476d4b511d9238e110828d04b51a26471868892731a0482149378c66456a498c6d905b124be0009680925b0dcc1be93f8925317742f180248d9b0e2c36649258912135a487d50f0215147e28f890f2521248e35488f6923f3b3c7bb81011e552456a94893292270e849b8490f8c3618543d6490d8efe47fa484c4890cb123ae0af94408227057408948c38cda2aca45cc2ab11811c8e1999500838b120c29d8e14824b199c3308ac48227054c01040278a92002c0f294810926009c1479554804f009c2a4800b03ca520423c88ea804f0694249400b83ca124c3ad87230e42002c0558c3d004e33040d2890915f65aec1888b6c804f33041828c668017002c249875b034a149ca89854b11722a8a005c1e509261c84391875b072a0e6c0058221038a06940138c3d15f633041aa95070dfa1e0463388d308a61c0c6584027838a08843908363004e049430f90430e0609b4723811320b62fd41cc41258a4e)))) (q (q (ReplayFast.packedGroup 6 0x15ac1e681a502e6149c2a584d9104217148ca95e32a32243418c411d828e0a4c708801d07b60e541b084a5079e06940b981750a4e04744b388c50bd64bfc31d411d84be09840e581cf06760e8421c811c894b0734a52933f04bd0f6e321814705260074b2888bf07b6129412c820e87b7010c1ca829306c2147c2bb8217041e17140e583db048a1364adb83468c87051c149801d0bee50ac03892530f3e15ac108914f079a072ca8c81a50a4e18ee4d2890d0e9e2fea2fbc51f0b8e085a2f1c1750a9a244a156c6b30559147e10b851f041d1296149836102be05dc02483b925ce007c0e5813886370e841cc4319a9a6230a121c319095d00760a38361003a480412143178b0e266412e424384860074a4083158a9211e449b4243803a051c1b082430a920e740d283330c660c6c08685f7062a1f0c2f185dd062e11e425296dc8bc71bac75480d301324c4a18dc147048600741b081a501f618cc1ce8335066617dc18d87c30c7624cc32185e312521eb43a089090cb243d4b6e84511e95190e40180d28c77152423c915a8bef152423d8968863717a4af186eb108e16c4108414d868e053419384d6848700740a383610a9212a431d86330bee090c2ee831b0c861c3449186e48c871414338870729f624a2121c6330bee520423c80fb0cd61bb414986ad0bde1b942ba85c70d021364321972504aa0e4c0b995a102a6522c68682428c87140c28087ba894b4d340b98175094a10444ad463b8c86051c31984a9052600742a487c30c7624cc487896908f6177418b4969803a24da31dc5270c75200e37488030dd5256e356898a8f7f023c0ff973c8c87149c0a3863309520a4c00e83610a921f0c31d8933121e17443df847b081a24a4af586a90a02143426c854b104a2104321860103ae0934064898c8f7f051c00e86331266243c14987bf12521aa43a086592c9a093c126895a8f7f236c3df90b8921f1ba437587ad0b6206ba31dc147052612a43e180fb0c6600742a484791eee152c4b4882501ca5684420863b217217440fc86431d9e182c0b995d5179d24364868497093205d47e2490da22205d424d8fb88d5b1ab40e185ee91d3011cb8941af835e07ec100903c8e8b023c10081f3216118ee85c898703f6454218bd69712660c5a0d7c1af20ed17de33586e9267a1ab43d688f7063608943a24161a8ca134a039c93b135900760a38361003a05841108893051e0e0c25488e10bee206431d828325be47d403a807303c21364aa2825c8c770a3c1108361296e161a2fbc28f062905860b080fb095306940a341618bee00740a3875f0c6612a431d8933034a025404c891309161ddc0a988e90dbe1b740b0892891d31f0c03d80d30a4e164c20784d50a021434476854b0166243a31dc75f0a9218ea32cc411235918ee23c85938c6643a2254c1470c661d7c2fb801d06c212a449981a50f863aa42e886df0dba24a4b0b84890cb20584293833b1226032413086010a9618ec41244a9828e18cc3af87210a92149c23c96510166069497e88e90952047cade859290d7140428684628bef00740a38293062b17a4aa4401dab42051c2fb831506c20a3c1c1899510d60a3c00e94491d5121ae0a380430bee0c541b0828f0706238406b81a51126088439085270a96208c691890d10d60d1c193948b05621b9c4d9c56f0aee17ba435c17d0a2e144470884d50a4e04ec089928b009621ac54949958442492c04e80452cd90c560a3967706292576a2584d8893b07fc04743158a9211ec0a387210bee06943af849d062a1b743e189952ca2257406480c72c46169c08987770bde13641f28912862b051c1ca87210bee06943af849d2b42010c1b08633126625cc0ba81730f860c546eb80452cc2027426c80190d5a1aa43d6893b0b6657b422f832728e91f0e293932f0f8525ce4b996508b2b59f4474449d893a1b744c38595132b05cc4c5d41509b116564ae965120a2169c45f90850bde1e7c2ca804e893b261c7548315008a4144b30809d117e057426c81750c664bf436c84a50939261e29387c30e9e2c944038b1c8bef010c0a3829312fa0e0c47081a50bee261c06480c71a46044c010890d0126136436e8216930f0d840d2838304420a4c70883471a46224cad08621856247dc00e45f785261c842fb858f25c917de110829306c2161c2d686210bee00724bec14705261524319847b21d125a697e896892e702cc06480c7022605dc4a8c11f0a4e23a6b2e854a910f072cad691ca893b261c275849d017e2fa2423d33d108d200e2d887ac8f87008c540475f8736051a2d6c2610b5a096a398c8cd127505ae0b584b48a2b088496f825b04c216b431085f71fc5053628a814d068d164e071928a8a4714942918bf689532aec4ab8802887312240a695ff00490e7e3d683272bfd07b652c8a3f060a28ba0b1c40507fe3ad20a3c14711d215240d6843902c6051c40d84830a92151c23c81ed02b21cc426b88872959051e2a481ad028e149c1cf816304421ddc4d880c11359051e1d6839f095210e40b184b70a9211e40d6818d0eee26c40ac81d5026240740478fc91cc60fc404c8ecf12e6051a1cfc3ad12a210e41cf9481075a12a4293854b104620943b588611082164c276897d1931164e6468c8b20da1b4432044a9875a058c2548527265e25544f187c3147d) (q (ReplayFast.packedGroup 6 0x540af8527003a56844708d230e4e1d643818587073202cc9258594803b091c0a3801502be01341478893070608841b085490116233400e872711ee161c18b825d0506141c025968a803b0a3c0d2838306c21c840b586b10a2a238200ac247002a051c2a4801d044a224c0d28383051e08841b087270eb2238437687031a460e64141825b02ba47dc2888486844b224c0d2872111c2035c40c822509060e7c0be8511240a044c03a84d4873f06944708d2311260e0c147822106c2096c30e839f050647dc69982b125de134a12dc383051e08841b088f511920a0a112d19d12fd00760a38247112606941c1828f0442152400e872711c2348c46c83410c42230200ec893034a0e0c147822106c21c8447083171a4623641a085ad003a096a045c08b044a0d021c9c5c709a50e160768a2a84af27cc13789d8848f051c0d28015030b149c0c2824701da095a193c7770755095e123837f04ad0c5602383d484af4824123c02313b90736b5689de830b4cbc4ee411d8b7e095a00ec385048d00560a380151292051c0d280fb062a04740a38015003a06141b08099012a05cc0ba89130e460e720c2c4a901f6007400a8315290215247a590ed01660324063811308f6061448987770399007608e81470a3e005418a9481003a0e4c25480fb01320254489877702a60c9c0ba848b00f65ae42a685270a9618ac4128769021602cc2bc840f0c5213540d785010a1a23b22bccfc92baa457c1cac2c10936303a1c9c11d028e147c00a801d034a03ec1ca832707260d84344964d214a0004127823f049a169ca1185ed068e15dc23e85c502be05740a9939b093a0ac21cac327123e0e54767411d828e152423d801d0a3e17cc00a8315290245440d280fb1eee04742eb85d901ca2fb228fc015062a051c28f81a501f60a4c04d94811e9643b40598451127e072c0e6451f828e0a4c00a851e839b149c0e6451f8a92092218ac0150629012602484d8894b03940718ab8839310dc0e440db88fa17b206cc0db01b21cfa24ec0b112da098a243c22123da0ac426b8517068d00562a48147003a005424388e1034a1d642c380b325be2544a054487828e00541c1828f044200741b0854906f612740af88cd009a121c18b88f70e4d12760a38015090e0a3c1bd8893034a0e0c110801d0a921c9c4608d230c41121e00a88e1028d0e1696282b0862f0a3c1108361062d0dee0458e11044b1804abe41cf8cca2be200ac1cf044a005400e81470a920dec0d280fb073611e4243817502e6025404c8384890f11e40d280fb07361c9c754853f2086187c206841327de585c9cd84d908c6054c4c9447d87be171426c43b98a024d721cac24d09390e1648987772a020cec381872686f700540a38327834a1f0a12cc423083a169495c424589121112112c487039f1d7c2c9411d8a4e04742ea8b1b150e0dec5ac411d96461d3c5484015828e59dc00a404d8d6a0bea024c4890d71005600a809b12f9005600a8147052600742a48049009a1c9c821861f173626a417d86b5131200a2026c0150092051c00e854909060e541498361009a5944708847b2d2e0efcb5b8d9d2bfe1c9c01483df0bc21082026c2930192031c0898177031e01e41f085f6809300540a3801d0a9204741ca8293009a1c9c23c853d05260d84b28815f00924b8c319818502ee04b406683a1015223340e7898507be17842e741cf8a7a23dc38985ff005101360af85f709b21ad428f40498906013402484ac823b00540a3801d0a9204742bc839505260d8423c965125c61c9c376853d0c66073c1dc820f003e088c0e58259068e522c38941cf8a7a120c25784ad0dfe073c21185e10052463c112939b0bfd073e9cc8216823b051c149801d0a9211f41229650802b073c08e801502be025c1934015823a073c0a38293003a152425287270c66187c5cd893313520bec35986b5004a179c00a411d823a026c25241cd8a96208c3b58ddb11e219b45e4411d839e04740a38293003a12940e68177023e1624821853f0c3e18cc49985e3282617841c245e39d32136420682168b13051c0d2801d0a4e152c4108823233e1dac2938187033a0c7caa6938e8af30a4c2bc41cd852605740a9820f039a244a252c11d090f152423d44398d660092156c4890559073e5c4811c802b073c00a43db83962482122c043072a0a4c28f85770bee0f6c2e284870b1e083c91a8727019a0914460801f05610f6e1ca829306c2529400a941325c60334122801f0e850c9e04985e2863350ac17d418587c201e208ec11d0136051c149965101660694293854b1042208c8cf876b0312061418f8355023e05dc09d92350326269a0b2c1650a9904760a38293003a152408e8973064e0104049817302ea244c3bb950105560c6426c87271d32410a193c3610632025c049817302ea244c245950109aa0cec280850d12f6117218cc2930a9201c4929879f0aee15acaf1869720861c9a08ec147052600741b085490c860f6c08e831900824b8c1ca829306c20be411180a902e6233426c86b50e4e18cc47b92e70bfe259218cc54902e6136435986b50e4e23dc12f8261039e265a08ec3db01260f6c3218043028e0e54149801d06c2047402082f925c6007c111817302ea0d1c26c832703962484af1858924560b6a08ec147003a190c1ed8293023a) (ReplayFast.packedGroup 6 0xea62b5856d075119768bd862c8ba7174c38b86f50cb904be0978202921f188c436490b8bbe085a484d01d120f12f489b42298cea0b3c11449038a06531a117d38d045d0d0e14282810b860d0a480c33b065a41e247ed3e90dc908a692782288c7718ec14048f58d1250d4b2641818302440a476c5e10bce0092412c825050904660bc811891cb208c3b58821232a149ca868ddb26f22e7a466d37913ed23269208a050ed654549208b18917b376cb8d8a1a915b2dac2678b10913f4fd41424049809213521b7c35f06dd209614091f723ea172c1a14809844e4dc209bc483026d1f562b7856b0d811f1e53984ed14fd1ed6306892a8eb3232c09446e18e46208a308c01514b61844506466b942613b450c4523954e13b4550444b8c1a0d6c4954195a3821152094c129143a04a405d8825155504a60ca80bb0f6a19ac094844b06be009c26f88ad0de65a4450f852317a21a1ca5884e5179919ae094844b0a4a0d7c013854b1042208c8ca93792b662ab2094c44b0a4e04a401387d506fe5a44725854b0d3a20848cf87af0276033c5ec961b17a104a655d8721007209c433586e10c2a2ac49638ab50eb220840948aac88971f1c40488570de614942678a0716fe201c09a8b7d0a96222c0e2844b03c9215e13494d290131f1c2678a948f8f1f1c40488258a4e2272404ca2d140e09c44538a228f8f2aec54a8271114e2ac23afc13102ed06563da875f0176065455c835f10122e0c01385250f8e152a404c94514551f5626f80268f8f2084411919f248253dc1528bd6832b215c05d875f0f6a1f1c1af85250faa1244267890b06ba152c4108823233e1dac92082a516f20ddc06f806103291f5626784ed16fd1f1e4ee945f10ae2a521d1c809258d018603083a3030d1d7e05d875f0f8e302427384f109da300c5f78bfd13422fdc453802717091f1e3e3852714565ccc2a5951310422e0c8cf8027097e1eba3e3c4e70f8e1464005881a8f8f139c2768027144a544c5bf475f95722aec27384ed156a146455940b786b25c6c05b8187006a1d7a3dac0bb235d1da60af804c8cab2644510444b9042208c8ca886126f22de48e08bd8817702ec1d6844b034a2f0a291c5230a96208441191950ed64de45e795c917b1112e0d28a210a4e112ca898b7b0b06009c5e5892d110d112e5f28a212a26215c5bd42718a7e16420fec7490f8d02ee22583ad113e1f5422583ad004e069405d84e7184102ee36185270a9620944208769104248b43da80e52682195413886410c7e11bc05d858d03fa40ca3eac44b075a1f5444fc1a5145d1f5622583ad034a1f5232bc6570561220e05f80bd17151f563ea8b868fbb1494324854b0c02208c3ee96128f775a3c27384e518f10d461a8888288970eb446681a50cda296444f93d310de21841be8549141a22f42258a5114b6232429f87ba913f005444f48cd834a0eb4472866d27a621d440488cd12724b1c52848cd802a0d942a4872d14b621fc46648e586fa19b450688bd294e133c528860114b60d9c340897091c3261436048cd84d2294a097c197025d232630093fa918b1a843528a4a8f8f12e423446fb90c21dac1ae8ddb033a1bec059811f0c021f1a461c309181922f630794a691730d9443f48a18a7e187c3dd40b181620ada111c22326e1227e273849290af139c013473d8906056439e88572639225630094e0910f1a94725458386ca05e41c482a50b0657f4aff81b68d571aac936487f8d0e0434b9386eb0dca0aa4b0048498a76212215dc151057521e630095de908f117c79b83c910f120e6008800d02d9199633281fb040a3a6a332d0bb03f23b420b1c1630cc920ce76383f91d7d20a602883d085eb0cd419d82f490170f5c2e7480386562252155c2ab025a52f23f7c2a52db617b42e289348f8717dc01447bb86ce5c8c472478f88be11841e5842f00411e26a0389068ebf048c47e43a98c320ea2297c35d0c1614bc49540db81b617ca3acc68112011206240878e8e9f13644a7808724491d0e095813100411b863a086e086af198c1ab88a08a5707540104481890214aa39fc429293515e62bc92d68e4b14d4257472386ba20ca386c1cb2396221ca6e85708e0f1204a4194b88d5b14c430780c32b264dea1edc91b12060f6a30dc3690c36168c3894665a2161004763465984420e1c45c45d38e2e174a2fbc4250b8e10721d1c10f074516761b285f6858716741614643948602f45cb463b844e00820f4c1e910150c7e18f8dc28c434dec5094605847e15c228fc2270a3d1656152838902f2230411183652bfe165216cc33b065a0b622fbc1cb11c5178e9bd8a0c8b5b04a441045958d0257f483c81b702ce515a2c9c4290e2a11a426087cc86a35b343508c4c85df4de4568423186e620a41a895fb05de08c4aba45918e4223fa2c4d1cd10be467c3d787892d8d15e623f87d08a9b4a8c5c9451f870e4b4228ac53d0fdd144635685f2859b0b34497450786ca250a254c36529a9121e09988bc88070e0439240f58b4247f2018c03101e90e7e1df896087331c7c41c4027802a009a18bc2210a0d0a1e36d889e80b316bc02c425b86ba21fa123c38b050d08960ff860482d70d9c345870c828f10c4b81404b86aa2e4200ec4030b2100560a38361048e0a3c1c1839d028e091c1c1828f04420d842a481a51126))) (q (ReplayFast.packedGroup 6 0x168435c894f2df504de2a4805502320384376884b03a204d4124800a823305dc09d80b101c2152402a884b035a046409b881b11ea593434481d926a617cc2f685f70d1217cc11488df02da149c06f80e312bd05b62918155aa26251a09bc54900aa06b402a8549109602c41cd8ea907365af444f92b9048d04663f78ea907361a22058c0e10dda152402a884b023204d40e881550a4e152c4108823232a1dac93980b10d4613b459d411981c205dc02a8119026e146409d81550a4e152c410919f0f5d055654584ed152104de09d854900aa212c0b6829d0736206cb86411982ee152442582a526fe11cca00815f26a606b43f781d32476173449a40e18a921c9c0708119026223d208cc0e10a921c9c09b805502ee055408c84832b861a3cb2686892d0e17b49f785010b8e1af20aac83911e904662a4805501c203f41c187270452593434485a727ea17b408c828a81c3038409a815481c3149c0aa80e12b860d742a5865b243d0926b5a84e72d221bd2123c81911ba5aaa0b6c8392d560ccc153816c8453206447a41378a92015442580fd0a921c9c3f782a50d1204da0e9c4212e010746152937f02561d0a0aac8ad09da05520b6c83902da5aaca05938882ab280ca898b16826f149c4649710816302c458b412fadb617c2095c17d0a3d0466a2782d881fb152402a81ac81c32c64a898a04816354545014055a86203840588055034a152407e8173013605d404b81370232091c0d280b100aa03f40b980e10136025c09b811901264954249854908ea196c3428687062a341c77d84df02a90466249854908ea1cac35d848e81fb03840f880550a9203f4b148137023204bc37295a3294222ec23a96df226e457c88a8ecf00be1d7208cc1a501c258a409b849300aa02c42a4872b0e2d03f60708055016206942a4812b119a1a1433a86870926150407e81d1042a17a49da85df004a046423a816f091d04662a481770f3a046423c85fd22b503f63438685071605e407e86df121608640008228825702c402a81a50a921cac09581590ebe04da070c1a500aa04bc070412b8e2e124a070c54908f20a74876405580aa02c40d280e103a604aa123c2db227e1cb437541d391ce152468395a30dca4fa423d915a8257015407088e7025605d416d8045049104ae0588055034a0384473854903a60924ad682db02561cb447e829d048d09260ef94350faa1b9a0e9c0e1034a04c4480838b2c1e0a7414040e180aa02c40d2865b0d0e0384466849309ca137c0aa809b0bd208540e8c1d1071605e400082cf249e0b4c1a340e18162015434385270cb606942a480e10926137c2a5882110464654430906d26f231920aacca314be57445d7412f8a920694058872c81c30e2c0ac80d5026e04c449e81770c623e6c02385030a2601e623d845c80ab038405881a50a920154b14813709261c3caf2813528c658f409781d30a4e055415b80cb00421b3404980790a1a4cb42ba890e832f08241a141378eee26c202ac0e10162069409b8493032e149c02a812f049205560aa854a8493579415b8021012654c20aac8090166055202ac0b10a4e04d40d28493012e0f2c02a80b30a9605562938154832f02c40708137034a1c3a0aac8230ed6239445e41378716151c0ac80d50eee1cf44d885f5289e04c404b81d1127a0b7c26e84890d225af410a40f38a161b32070c1a50162038409b81352bca124c0cb85490e560a7427384e501e6149c3dd8899195103ce1c596b70a1603cc366820302aa18ea0cbc527032e152a09bd5e5026e26c2070c1a501c21c3a079c099052903860d280b10a921cac1c5815901aa1ddc07880f313621d0c14e8549127a0922058d43101c21a04310962906ce1cec06880b10a921cec070862108f220943409629034a239c249892309ca137c52f4923813617a490886e70faa0f52412c73b01a2038434086212c520694473849306ce137c41280b1abca389c09a810d025e1b34b7e833b016124869bc8c448e770384340836712e2180429397208c4303840d2868111ce1cec49096410a4e124c2a588230ed6137c3108a6692431cec0709641034a1a04473849309be2096293854b1042208c8ca876b26f2209239dc1a501c21a041c5873b053a0a9c9c480f101e6080c3a182db008a583a473c54702b21ddc36681312b8a0b6a466c38b0a8e056406a87770d9a04c404b960e904b316cb108c46832f208c3b58821232a2334a8a81968e1f124c2a48dcf09ce137c1b9852714ee461c5dd45e38bc629420cbcb0b16120c2458b40e1834a152439780e10926065c38787178a9211e438b470f86ce14fc3878711103615244128716868f0d1c11382b702ed1c5e35d916121720bac38b48258cf2184c29f86ed08f6110404d88ed023208541698176891f40740cfc4bf22c1065e0d2829d0a921cbcaaa81a50a921cbc1b3853f0e1e19e438880e109261aec40d8179104a03c4079819f032e1d0c2478441203a45841768716891f0d9c37688e70a3a123cb554825834a1524397829d01c2124c1c588250d760602070c54702b21ddc366813123c6069414e85490e5e555414e85470eee056436681310a921cbc1b3853f07521c4438786130cf20384490838b02b20a0c2e4874e92430cecb6181768c8702fc321491f949a544c5cf471789ce1bd65ce95131495) (q (ReplayFast.packedGroup 6 0x2a5c54f8355258e208c3b58dc32d2507361df952711e2047c05983a328c616a4078415984a2056412d8527039a14ec03a80e115522a741df854b0fba1b820acc25b039a01d4070815904a2149c0048a9715462a741aa854b04525ae20acc0e1039a056403a85272c36152c41091950752139c21b43a9ac360ea221bc89d1431096e070825b086e149c2a58821233e13c4b698a18886f096c03a80e109e22a9a1d4d299154d096e0e681592c36149c29d807501c213940f2854b1042208c8cf825b15525b4c50d43a5a93a16221d1d4632d6e121434940e184a20382124c863011d08a63a3882281c301d40708159039a586c1d2807504520d6429388a72a26279c273875b07460924b5c43a3a8ee0e8c0af82c6874b01d41d280e18a4e5444a8a80e0874b056403a81cd0752586c1d243a9aa2627921d2c4f104510e8ea8989e0872f217caba41cd8a4e152c4109195072e073403a94d315410e5e1cb8521265d0e5e0e6807500120d1c54b4389ad92217a0e6d513039a01d412889e8839b544c004807504a21484a8881cc85df0bbc57e436f89ce2bda1a3c52708d50c5609496ad17bd0b668a4910b086e3c82155c1510555056603a91ae816305f4058414fa33e46542a887ae828b04e40bd8f5082332fd41c382bb004103f625f8ffc81e3584c91e40c182ae053a058c53b0a3a10bc4244075834a02c406084930a8e05649a580f100ea03f4293869d0a962c7c411876b2a26046207ec0f10162030424980750a8e05649a5869d0a4e2c7c3088a5080eb02c406084930a8e05649a5869d01e2149c07e8075028909263a3886e80eb151c0ac934b02f2120c26a853d0dda365c2e6863100ea02b4219818f0afa145435c82ab004103f629384832a565cd412440f1834a02c4060849301e20b3c2a480fc828b0564b05836b1c9503c6241854702b213541c580d50c6201d40788144859f120c2a3815909aa4d2c2e681790dda49ec21680292d2e5cbc31884452c160ca44b842958ca6152a123c13307965b3c9d840c1818206941239513075a00245d1865f170d091e0d280c10a4e152c411876b069a178a060c1a50182091ca8983ad09ce2eaa123c527069a139c52c40c1848e069412480b102ae0aac2a4807901820a54293951300460eb45bd42958d9a142c293853b0012544c2a588230ed61c8c1d68bad170e19fc14a9526818315240588247034a09240ab82ab00f20e242938549059e142c28981a32612030443642cf8a4e0b3c1a68a0c859f149c1ac83ad099e152c52d88230ed619fc0c38295823e0f4a03cc53b001e003409983cb109205dc2898041013201e2124c5270492149ca89834d172509261a68a3e848f149c0ecc379110d05567fe84bd21b905160c796b6826f406c25e913481fb18cc14c872d21f902c60d280b1026e0eb407e4137834a02c4509928114a503f6a898ba481631484058846b001206945179513170d02c61b985212dfd0156b488c4e80732234ad940318b221424138872100721a0437686e50dd6070c2b486250afa17ec20186c080130acc3ac80550a9249fc2a48055001202c407e8687026a094409b889b006104de09b854900aa002405880fd2c8205540f288f31042208c8ca9379028904de2a48055001202c407e964102aa079412881351536222c47985ad153102c609b80b083a70de439f40b18162094402a81d903ca074c2738229aa2627ba0e9c0b103b20794128805503a5076605882510012015440d84730016074c47988212a2646544f7947713c1074e2738aa68163002428c825100aa15240588030838b32e42738cb282ab04d40e288bb0bd2026c7a6817709a211e4211414590c2470448f40b18e4e02c208ccbad141a57245d140fdac3606b206fcad326f22bfa018ca9b099e2b82004c0550012094429380df0062051407e403180aa002412885228013149c004837306b24a52004c15500aa094406f800904e20464b83400984a2015400488a715ad002606f81550d020154128852700721c8406886010012074c05e950d1e6a1e1c3d98239037a0b6c0b781751de600c473341d3914e279a08cc27102322b642758ad482ab0154128815482db5a44623414586ce1bb40e883a482331d043408367075225c430987ad12521b9a06fc0df0232051402a89da828b037c08c814510ae284a0a2c11901be286a08cc25101be0154070c4cf13e1018603087ae81630dbc05840df84a2149c02a80df2a262a8426f8aa301c203f64aa8a9881c31ac447540df80aa544c29140b181c2149c07e8135023202c40f280df14fe13c453296b911f229b206fc0fd026a570c32d81190a4e48e4b8e40b181c2149c09b805509ce27bc52c80b11496051406f411981fa04d40708527143628641ae84e709e2570c0f28a0f0cb6268437c8a110746219a07ec0e10cd6133c3e340e1aa2605b408c80fd0162149c0708397173d0386070854b06ee074c411411982da01542938aa902325c420b6c1d901fa02c4a898527072e2e642768b9c81630d7c0b680b083b301549c784cf0a45074e430876b1bb641b40e9864282331dac4308ddb20da04640e9c65b0df505b61529646826f0e3c07e4119817e02f454f40e181c64822058c0b1023204c447a854900aa04640d680e10dda212c0e8816f01620e6c09b8ea90be611f42f6856f0d16) (ReplayFast.packedGroup 6 0x32da32fc00914ad19660048cb48caf002453444f3801213ca27ac00909e913e600484f889f7002427d46538012312a324c00914dd190e0048af48c770024644462180122bea308c009191d17d60048ae48be3002457645e980122b3a2efc009158516b60048b008b4300244f645938012325a2c8c009190116260048c768afb00245c6456f801228e22b4c009183d15860048c3e8aa30024620454b8012285a2a4c009178115060048aa48a5700245da452780122ea2292c009177d148e0048b308a430024590451f80122c5228ac009151d14160048b4889ff00245ba44e780122d7a272c0091401137e0048b5489bb00245b944cf801229ea24ec00914f911ce0048be288db0024581445d8012329a1f6c00919490eb60048a6286df00245f5436d80122ec21a6c35910e10d1e10081fb20750d0685e81f320e5059e0b391ce863f0c7caa6431bac06135a18ac531085211a426084fe85df14e438f855885871bbc3788024856f002452b8a49060228e20dbc1b72dad0a5603883ec84d30024b3c42518b4e082c2f741d9a65a52842e386e8839f0efcaa986ff095507360e68abf0cc22b1a0e6c663039d071636a86d70d9e459a0a7c44f290d04a60048a3914ae0c3c53d40f381f603ca092c009145215844f640f38c6611e40048a2910a627b2070c6710dfe53ec01240bb824a2c12055c3d709a902361c3938926fd01e61b98880809f00243644027801202aa011c3f101190056004807d14ad00261d6802701c214940ec80e10a92013c004802311261bcc39680f3100e1494110801500f20e2c05d8365188a19242a586011042208c4d691950ed621846ed906d0166196c131800105e6080c11182b70d9a140428694cd0e2a075c34e86e306a103ce02780090046005403c838b0176009c4498365147e4de4273826914b221fc52940e1809e00240118079071602ec01388930a4e03840ec8c4e81c3149c0278009004601e41c580bb004e224c2a488a10a9620844119195245a164c49040bb82ae3d8a03cc04f0012008c44991ae809f013c01180e1051e0d8444480ba809f02ec0798807004e149403c804f075a152c60c88230ed621840ce906d023e196ca3184e5182d03ce05d804f0f0a28ba05dc0bb0a4e013c079932f2e6d03ce03c85270176009c027961b034a139c9978ac48177013c079852700f2152c41080bb104503ce1d68c22817748b48ca802701c2149c027846d075a164c60c4079809e149c03c80bb265e069455f40bb875a306a03cc4df004d013e05d825100460384013812900f20a3c1b081a51112008c4a4828f0706149c2728221002a03cc574854b1042208c8ca876b01be23c405983410b0e013c35792512b4e05cc17d40f380460a3c1c188d480f3094409480e1002a11741d68527004e139401185492e1231ec2a58821104646540a7876b26f22b84a938c4f023e0aac0ab96b700f203ca094c25108ba149c09481a5038a197c9978af0838b4cbc4f841298a4e04a432f836d190904a6293834d14b502ee05d825100460384013828f06c2139c2728527052a04a44448ca9039a1e040a781a5160904a601180e1004e139c00a81c50ca20b0c0d281288587009c0d2849c838b071432f8a7e852b009c26f84e701c2008c1288cbf0ca206941b740bb804e139c0708015052a094405d852704a20eb43dd854b2442073205dc3ad01750a56128802709ce137c22e8cbe84a30a541b18023070603841478c6b0586009c27382950046038400a852704a2187c2c381a5016623c43c09195029e0bba128c295004e139c0d282508587009c2738295004603841478221002a0d8c1d19627034a094430f87030b1e391c136831b26722fd2128c25113de197c5774295875a0a541a383550a4e008c070802709ba14f433f964f062a0cec16184ce862b13c432f8473062913c651f969113c5137601384df03b2311a1a3c347075a038401384e506d2137429e885d252219fc4428615036e4ffc373804f11ed1376070802709be149c52984f12902410c36c854b1042053cb6b8ad8868f267414ac02709ce03841a3846d0529133e257811f0f0511ae0718a44862b2b5c65e925f258d02ee2358c8280eb5a4451f4023804e008c0d283ad062a133c01188cb00ea11b405d8be70a4e152c32488230c021dac27284dc899f149c26743159196149c01180bb0a96208c3b5836d0629133e46580230176152c411876b06da133a278c65f18f911b62a488b4830b48b423641298a4a1e345774023804e1414278818504a2152428a85270046152c0948abb104619243b588610c02549c46788f08a2b0384b27866d09ce2ae2282c02704a2061433684df156513c60c282510cda04a432f8ab089db566c4f1412b86ca04ac0e882a528024dfc295445d88ba23ea275c223014a46ea14ac52714b20a546414347868e322a26ecbdb0a4e549c47883bf023e02cc07844cf86aa5a321a0c221051e0d842c383410e61009e01380e0893b139c4f7448fac5e21b223ad18311e105ae152836702d61a2cae74473ad223112235c8c719311176ad88822816302c442441978b4e065a21bc53b0f1d0ea61af87ee837714340dd43a382f6196219dc17912f10b0e08d86568447031c111425b8a7a1f9a114c33b093906ee28281ba82b300ec16140e184a2056403a80e10012))))) (q (q (q (ReplayFast.packedGroup 6 0x13940c480b303ba152c172821c8407004c379872683bb0a4c23a406180c251da0e9c1170b42004c393866d070600c417084cf08765a4415a92730eb615bc43788750a32224c3b587930c92152c3d7852d06b204ec0d1c187023e0c2c272921b09de0eb208bc1a501cf04a4009c0e7034a004c33a811701ce0adc32f81dd09ca0d940d1866d03a612740e5874b1086238a0eec3070cbd074e1c586ed0d020bccaeb820303a60c1c27241d384420a3414041a3ab9a197a08dc34f2c9255d432d8601105a4e8c08f94930a0d004e08d865f01ce068c08b85950ade0d3c0ee81d3061a139418b858f00250776a5d866c83a70a3418684e48347127408d811701ce197c1b9858322da15ba08dc1a501cd045e2a580e7034a4a0432f40e781ce195c2d0877b035a168407386570cda00c41c183f70a5e1272073c5a10d0a06b408d866d01ce127414b8116823706b42d0811b04e2224c24e854b246e470208dc1ad0ade0d5413380310706168408d8949073a152c1b1849d0a661ed208dc7212a0e127442f865103ba152a073c5330896039a08bc55d0a9503961aa834f0ad1033607180e50cd5007e0728472802b02fc292852a8023004404285270b260cec00a865f0d12007c450904329161b64b6b401f8b22197c00f802711a615a200fc7810f16465491692a30e2a52a4329831501ae1e443084011810a149c2c986ed0cbe0e2c00f801107460bcc3298569022e151c344861125461a94437876b0236164423c80cd017e3ca49f48f248237593cb56863a822f021429385930676045c1d1865302361bb41c581790346035c0e983790b22526c29f91ee8b27002432f457f8a2a0c442d64525817a030c32b4505900213f636980512e51075633781d5288913ae1b9837d08e51236149830b09c9121e0e5825d1be619bc1d044758e1a246c24e442b986a0c0462f43d389321a3a167c6190b690616023936a820f1ce41e7804702ed03568f49378810b197c05e808508e603940838f490eca13f40c24085859e18ec356859101aa124c32f80bd004e15a41a9801504ca021432992a310de21cc3b587492a1a060c27e811f08d2518c2464085859e18ec32f86ad0b2200541328487017a009c2b48353045a055c15586cd0a165cbc1e99271077e047c0ba85890306188404287870a0a2104aed8214859f197c8dc8781232a4a8c38a8f230ca503561c5865f28be164c013856901aa035c23a85911e920b3c296863a81cf534c98f919d01ce21ba201c5ed0bee17ca1d4c61d07824c620f3c08f2e0a079c74b4399906610141fd912c872f12ec25e9022871314e430d435f8dca1164375435ba9960f3c8d98970807300e41c84303873205bc49342d78e3e326a14fc53910610a46951865284e7466c8e042378a3e2c6458382e7162d08be23882ee80730a943ec80390fb50746152969c837b1b3c8b541038646040a027c525037e1582018c27d052215fc0e8828f009e152c27281bd0cea0c0c185856f099e1c8413888ff034a195c28185010b4200c4b3f937a837b0d8c37681bd0ade0c44267961b034a19242d082772d590746148857f073607420eed1c10939074624e84e5046e0774147804f04e6074433a81a50b420e24aba41d1845e0742139c54b0ade06fc83d84eb248641fa117c38306be0a9411782d683a3139426783110bae15bc1af9401075239140e84237851e152c300829f0c1a12741b1839b0e2106f60e89400809f09f4147804f281e53cc0de854b053e183424e81db86c625c20dec04f0ade0a3ca0781db29e60e6c7e982c122e1013e1398027093a0a3c2a5804f000206f4306808306b655d442f8865232a1ecc11b821b08064a8c33a4273804e06f41af804f051e152c1cd871104e6195a027c027009e06942d0404f8c0210ac0279507072d10ae01386010d160a3c2a581bd04e6195c13884cf0bae10aa310c10b2302060a148c291035615fe13e866c89d715acb4a41cd8dae13ea05dc1cd0175130e8578ff70986434a163d2430cb90a7e16593510cae183c2a5427d873601f20b3c28f0b42009c14f846d06c247c4437857f04fa0a3c2d08027053e11b41b091f1107e21bc11081670e2a18fc320869d2d4d09f614785a1004e0a7c10f416786c20a4c13683170bbe088413e91f323e2190c43782c702ce47dc0b984eb121624ea2c3c293069319ac2d080fb0c66192a14fc5df052e16b4821861f06c2161c11080c721ea0c1414f85e90ba20d222bfd2a30bd10a7e14b85ad053e15ce18285e8853f5204a069043052e16b430f829f0c42138c32182ab062213a428a85f51736026c275802102b60bec9da8216853f0d54821865b052e16b430f86ed06c2057c17d869d062214542b9866b0b0e0c5c2bf874b25be0a7c0de940b0e2a047c3de4475817e14c423a448d87b21622094c129091a1af401384ce8d7b1af4094848d0612009c33a41299ad21a2409446bd8d12197a030c86f10ea46643b588610f26523c03043578a660d5a35cc2a91a851abe20b804727551a4636b8686839308cc0e440a38936028c93484f48d1f0ffc40b920b09e50026004887c843f002410f424b8012092a345c0090fbd10ee004843a8c0f00243034689801221da03ec00900f91236004848c8d0f00249d646858012229233ac009149119b60048a288cd7002455b46618012) (q (ReplayFast.packedGroup 6 0x124428490488a930f742e0902c8a8f16e423c852ba7d60f72284c64d0a1114862908523a0961b3c303452187ae01ec1d884210a421b0c36d90490803125c9b2920b080114861eb807b076210842e285210bce0c82290c3d700f60ec421093ef2092147e24b93650fd2496c28cc6d50801142607386968a0f006c178870889ff06ac00344f3962e157459144ab8956590c56c44ab8356190a0e9c38703a507f615682ce839f0efc37681cf016212ac21680950f85060e003854513c6060c52d94d310de13cc52985010a16108a0c1c183000e13cc52981fd0a861d6c2a289e30e3e5a443c48a3e8307001c2a1875b14b213e452c80070a861d6c28681fd0306112c27dc4712539060e05980070a861d6c52c818309f3138c529418394b2001c2a289e306fe150c3ad94b910de1dac0fe850b08965adc08f8135145e0d540c141fd94a214c400384290a8a278c2a1875b29a621bc43981fd0f9913ce003854513c65694003854513c613e44ba84f30276150c3ad9691147e1dacb569429145d13e600385452cae278a279c0070a8a0dba277ca8523f22b7a274c0bf15ad139e4f18ad70c122b820bdc17d02f60eaa23ac475073a280a272c047022d0c7e281894f28561cd2082c0bf01c604143b28767233e1dac18f44e19f0e12f47de44df9e3612f477744cfa2660fcc88843b58a6a0ed2130c36504c10fde2a183f72959133686c83f321bd12b61fc90d4894b451c1f9912a893b12f49ea82fd20811236868902905e245e21f8c3f109e511e61f884f887770fc41dd440187e213ea1eec3f107b9080e200820288eb176410143ff87fe080a22ec4ef0405112e27482028877138410143fb87f6080a1fcc3f904050fd61fa820287e70fcc1014405880a080a1cec5d50405038633e80e0872f0e5c1ce41d586ca07520e6c405039906ee28d81ba86af14f41ab44398b4a1aba14fc29f01cd109618896fa85cf0b9c07344238a661c8a118c533046108a61958228868b0b0c1a244038b4a20a20f2c4932c3607921fbc5350a86213424197290b9a12b4929800d01e505869a5848302c10fb61f682eb05d23d0a1f6cf3d1ead0b8e91282e30e150f6e005849329fe07920a9c48300ee4d2c0a980b087b31aa449243cf8bd216b418285de876712f425d9000875b171446843a59ff612fc87043a38a6e097c3cc8460873b404425f913a873322cc101438b885a18b21c2c903299a118426b842d08710e0626384cd08890dde5a287ed15090dbe98f89e286db12941c289ee86b32d1c0938b2886af19dcaa043498806058a19dc20f0fd60bea18ac8ed0431058e0b1842504050c4629c80e685e70004828947d087e49ea172c3d904050ade462875a856b108c1cc8202852f174c10142778766080a027c027009e004c2be829704ed013e13b82b3037e0c4415e82bf0026013c39095d90a9109de0d2802704ee004c28f42778a460af42918353017a145413b8182852f06fc0d2828f8fc2177a140c53b0a660d743b588610e460624aba851310f1080e1019643149e16243f081a715a9092e05f94f0840706ac0d28281075a092c2fa807d28be11743908203016e59a41b796bb0622137a140c01306d909c6241906484d309a48b486cb22f109a636886c722d508761bf919f232a1ebc38c92e902761a7442684928407080cb218c78840706ac1f641dd870e010c0e9c2f30255068e281927482d7150c35b41679106560a092c0bf017a2eca08bc3d10eea0f3a079d1b30b5e0374907842d07a103ae1c396d880c31504a2f846c8027033c0738013000e01840d287e103e2177c0b380eb0e4215fa009c0cf034a5034009834880c3069403080e7000e145413785230062148411086512a0e13fc3c0870311a6139a030c007034a01841348061034a09bc2c340eb88da18242f84061800e0694073806104420a4c72380d72d76177c0b383550fca17c2030c1a5019e001c073806101d60694009816681d703cc39080eb0cc219442f840eb8c1211b4075855081e715842d6865901d709dc46940e7804e001a067c07d000d02de36180070d120694030c007004e004c2b985de80271f84003c6850026133c08b85a1000e19d405b82b3019e14cc1ae843b00c1033e05b800701ce074c08b8013093a206c32485a10cea0ddc267843b0e3221bc43a876b0f261ebc06783590a96520444980f2819f04ec29681a2816f001c33a80e7022e168400984cf0ade0d5405b843b024a0e0c14786fc816f15bc1aa854b0ade19d42d084cf08761574092803107061bf2003c1dd096e039c0e981170b42004c2678685000e15bc1d2849d06c650241378030800f074c0ee80e707020b8425b81170b421a144ac82a5116219cc018849d0ed6057c28c816b0dda033c324869d0d661ad429692732332009443a80eb0f261ebc05b854b0c2a001c28494fe83bb039c0e981170b42004c267875b040615bc1ab849d06c616840ee86a1281200c413381248407133c0ee88b1093a206c271864883bb5a4433a41d381ce004c08b81d30cea0774336821d0b42133c101856e843b077433681d30cea045c45485a084075aec18884e483bb045c13785a083a7045c2d08013099e074c101849d06c65a4418593d30eb61394437931f0ed60c142b785190c9214b40ee83590a9612341ed41dd8a5a4f4c437876b0616) (ReplayFast.packedGroup 6 0xffc89e85f308da47f436784a480af1184481845f047a10b402b8734836f286427f8a0d069e0c241878a0b141206dca5d8a06836f055c45489da82af069c0034129a1ae0ffc8724011834a04a40d28011000e039c067800904ca14f40728157232202120abc88506d21c4c30a81b6810b02142934011834a039c072801109d65b5c34e85250c7615a438e96ac8023069407380e502ae004417d85258d3a148e1b9918d29b50ece8f4823a874b0ecc1d24515887e014484696d48507083414145078a6e419a253c3f320c50056003801301a20054785446da3ea11b42d285e70ad6129c9a2910f04063b2a253c5a50bce123c1068382891f435c1f990dc88e711cc770446d8bce11ec2ab85e50bce4aac2368edd0b4a080c8934473840644a2236d2ab0c5243f2231c52307f6080c8844433a5be496423143af8b7e141a1c1c3831d6a0fec882438384060fcc75f43639b2e5282191c829211a15ac18ac219002e494a188c4d30dba0ad2182c45902c10b661ce82d8857f1c7c62e42b99fca39f40fa8ff284734684b3742198ada0f2421941db83b6140c29a812f0359076e8da81d7a22a080c767412f8c621e42083c50302be140407384d70d6214dc29a81070ed20c442a981d702c60a1c09780e70a6a057c2a98537020e075c10c412f82be0a94b71857b0652082409741d781ce057c18f41bf9f6e436c34890f0832f11cc00881ac81bb0acc2a081db01ba11b4306819721e6199c15f82b90956000c938848f0a820d4c05981bf06fa129a0cbc54101ba11b430683530cb61bdc43287b3032e02cca7581be832f150406e846d0c1a02f478740dd83b60acc2a0807d06c61c8429f89710b5a08e497d866b0706037421681d72a120c14a7782890b1e02dc40c83af032d0c162d6857f060a17a404d83af0629075e938843f0491037629f886d242e1184a8c947f03ae037487742398a824bec0df41db8a8217c4292860f1e1e4fec0dfc541016601f40df8721064611b430682390f6220fc31f41bf8cd600c40df82b30b5a145418285e901a20d0c879866303b611b228ac66b006206fc2a082b30c1a183c23685f106c625c428a8343ac6e0d0a28ac2b3079d0d0e1c183af1e22083c2d196a906850c8e2a08353016601f4390846d0c1a0afc37b931710be0c8ca7441bf8a820acc28a869b037d161e15a855709bb13741fd8586869b047c1a6458f84ce00c478845898c9a32aa2c3cec5080a44f22c1c4050c8115ce1fd90e28adf1bfc4d544cd87f60fcc75144ad899a0ffc256455da00612f487141bf837e000a2a5c3250b211526a23824a826f04dc25f84bb201d14ee29d84bf09763d0229dcf6d097a3d0a295ce65080a3c82291cebd07e63b12290ced507fe3af228ccf7107f23daa26eced507f23b12221cf1507fe3c82200d7292de61c921f7c49b0daa495a19dc0a9067504e616681388677110c2194321a4ca205210ccea70406435a109cea707f643720b8d651000d000e0b88e8500061b0c02d840507f6080c822808f208240fc2e3931a80b71374001876f02e23a14190821300b641142e280030d8605c47428409207e1d7482485a3276a463c268833a842707c40b88e850642016c8228003042605c47428409207e08648249365092e1fa492d83f08433016c9f7904480b71b5c001c3ef1fba000c174902c800705c47428401208a081420283ef1fba016c00180230ea218d49f1902c800705c47428401208a10141f78fdd00b6000c019903f093a12f410c449d8f4211e2200c1711d0a0fbc7ee840120964f5424e8479101a18d4427902c893b05c474284012096181c8208203207e083c48c440182e23a144bb81711d0a0c841f78fdd093a14640b88e8500b6100228cc17108b112760b8820e8803102481f80330802008c824875524b615221f7c1711d0a0c840b88e85093a40fc10183ef208a103404744dd82e23a1402e902c893b0fbc82281711d0a12740b88e8507de411420483218642410224ec3fb28ca41021f7c1711d0a0fbc81f801d20590fbe0b88e85080a0c8410cd041080e023a109c6c3042505c604782190832103c20a9045208240fc3488f8d07de086420c90450dae105481f840f208216e43488f8d02e23f7423c80690a550fbe25e81711fb90866af383ef20820fe482283f3207e4d3421c853b011e10fcaa789111b16119410c83da88cb150c93d42198432500a1f5c04707d50fbe0478917208d0fae1e8856b2689086625b849c8427084c36b90448427112c1098411280a4102109c76f042612dc36a93b52091084e22590450d96412c10990450dae41147428405043206ac1028a031696069c1a78a9106e2023c238946716c1084e82286d707d63f7425e9041208a084c205903f0d0e05d47c64213842618dc26e43eb82e63a14190904107de0faa190c32107f50fbe19083ef20810c864bb83211fba1fcc816432188ca05bc02f8f8d005e008c3aa925b0642412424d85188643148c03d89850a4240fc1eb82b50b4a1b6c19085ec8a9311e425b93b488cb148481f841308ca155c826450983461cd2232c509097a3f74291807b208a086436b820509ba40b42a48837266a11940b78f8c8a93216482486d9209914262918521207e017c03d8509082641142a3c6d70a8d142682683d7056a169436e85490fea496c23c83f10daa))) (q (ReplayFast.packedGroup 6 0x45c00342d78a0a001a169c2d7000d0b46a678006858b0c0c00342b19056001a117c22f000d0a861d48006852f0bbc00342918b02001a147c84d000d0a261cf800684fb19a4003426d916e001a12bc797000d091e369800684775ca40034231ae62001a10fc799000d086e9a8800684334bac0034217a632001a10ad231000d07fe2a1800683fb14d400341db8a8a001a0d5c1ab000d069e0d3800683a311c400341bb8e3e001a0d6c559000d06962ab80068337155400341978aa6001a0b8c54f000d05ae29c800682af14dc003412f9906117463e4103800e155c02740e78ad64eaa072c37d06f22abc0e88ac881c34974b2d40dd8c162b5a060c07127c902de1bb89f8815b0a3410b408588420a5a03ec20103e63fca030c587000d00263ab80078012001a013c5f308da17aa009c1c30b461b92008c013099a4352001c0110005007e8428013899a080c752401183e607fc74940098012009c009801f00220d5403087e101ba150430080bd294e040c31f406184fa002200fc01f001201f43908027056606943f083ce803f002400981a50fc20182004c0e7032e06b413380e700fa0214008865306ea02dca858009003e18cc2a580ad2936158c8218873084e174436c874901c2202c23740b781ce002403e872f0022194c1ba8027054202140bc82670566039400f854b0f6e410c10d86710db2230406082b111ae0fb2013c0e700fa009c2b4812f0aa21c842b080b700220a3a097c02701ce15a4009945f0af9039e073838f01ca4642056c23b0521029605680a52461049614682848237122c39a41078c5603d42c38175020d03be1a38340809b2e3c1628bba80634c340fe4015806211ec00a855700610056026803108f600c400a815f109a52bc36986b524a6044400b80ef087e010c23240ef8da65ca427e854300860492026c031002a56840af847b009a03bc0ba831909b201e407a8107820e1b441fc812f1f81041e1f78fce81eb45141fc9168817345141f99128809b057c05c804d0b0e118c067c1852da901360269252817300c400a95a102be557c34180b9009e1e642bd40b980f20bea027c521080a080c88e403182be00c402780b90a8619a40b585090ab21ad4a158537020e494c0ed800d0d06045c0b140b981ea013e01881ab019d00c6ad0815f017213640188079056900c60af80b909b20054ad0803103e2013ca5780ef02ea01e497f80b102363ef4097c49b24ad046e1f983f9221640647e1947d027e023a058d13307f24532027c0070172057c26c8011002a568403c92ff0fc216b2018c0b10236004c02792bb0061013e009800701ce50740278002823703d4058c15f0172136435a8015055a568418f94af0356200c05885f30e521c4c47b829d095902c605887288173057c18c815f05f61ad426584c505be494c08d80b8824b1ce41e88219211902e60668163008602e422388be817304bc05c9651042e3aa404682568173568409780b90aaa06ac0b186b5002a0ab40af8729024a0da44c04125853a0a6410a942924e102e605c81ad073605c208dd5a100f102e60d680132e1d01e62f9846d23f900560af80b9008600542a1855700f22134a5686b52856494c006946901e7058c07980cd9c461014671407982be0bec05c811b0e0200542ab86b528d201e4a15925302c600341ad40798172005408d86b528d21acc38086ff0aae06ac0d395a102be1cd415a851302ea02c403c96a328fe1a5c31685b1019a034445f88d90082146404e826d06da117425580e3146a0c3c52940cd819a0bd413140cd819a110c5db812505b200e208dc0b9002a06acad08728819b034422e8bb7088502c6023835a802b00440d6811b01ce055c24182ab000e004405c80432b42057c009847b043e005437f82470512023c02793c7016210dc1dc9663068603347ad415782365684a3f951908f618b4874411b81720e6c07ac011035902e606795a102be150c05c80f50a6a19a49a594ad03561acc35a87f702ee04d4401811b0d262cf4a7c821523ea066c98181568337180c0abc29b21f9046e91282cf08ed03d605c95a102be05dc0d5947101ea0a5c0b1855305f61acc35a87f724a61a0c16882d31ec650a410a8335066e0ce46cb81bb076e48ac2b6833b04c60a648788f4b08e903d608d815701ea13620abc5a30b8e17aa08dc54302361e7c17d8683244e0a1a08dc5a309b2135435982870a060b8a05cc0b902be0c6426c86b50d660c7c08d82cf1006489208dc15f0a860c7c23b85588173057c18c94af2b4218ac0af831909b21acc08387690a861564ad0847701720b3c91340b982be13640ba94af054a02e469740ef82ea534405cc3292dc501e615280790ed2150c0af955f29a2066c7b182fb26060cd435987e3004a18cc18c96330bfd01e62a1815f026a52b418c955e80cb0d74a60886510821ffc42f922d232a182c298842929a6255c38a85bd27a652a4a6187d10c7211a405c83f509820194077876307b900e601c84ff14a100e60ab89e7069e01e4519803914da0b9c5358309148622a4a5d8a22807301e4519815713ce00e45218231142257ec29983072d9227ec3c0811a80730d3c0ab89e706e201e401c8a3280f313fc0ab89e714a20d2ca5d8a23061a0c044fd8a4308a601e45084525a02e12fc8a344eb93f609dc4fe4265a212) (q (ReplayFast.packedGroup 6 0x81c04780c3045a0a4c6738a530f360c2492d84f4818710d40688a130186110a053c0f9013609dc21a81150062029c0688a130492030c89f8442814f026c00a8a450062053412f80a705f105360e58a35060213fc52940a7814e00c41c7825d146a0d841808a5281f3026c21a811503e200c407c820d04160dec04790d704ee0534116890504be339c17c80a701520e3c3cd825d24b60da425b84f50d861b3c36a862b22be4574267819b1b2d053621a80f9041a03444c140f98136024c07c8435022a053499580f2829b026c21a811501f2024c88583f3265644b207cc09b086a045407c910e82630fcc89640f987fe452a079c3f907fe4412066c0490117171c0134049819a5af4066808b0eee00a401881ff01f217140c5918f00f21ee4024842501e503e60d380cd01161ddc014803103fe1364269939b027605cc0ae8489026203e430281a30e5210943808517029a0e3414d863301f62304a7d822911da20bc1c1414d8c0a0a342f9825906920534199827905aa07544899484829b1094460828b05924b7ca2240f9829a576c41e884502fa46543a680f90a9905f641e883f233e1dacb6991b9095504c626c81730261053698f89e113de0c244f1413185663a9c8448f1f21d5041675290871e3e4382079c09b02ba10740ff84c9050e0b6ca4280b724f9033604581ff02de13642e2804881171ddc014803103fe00540af8769054a0d1c1a584d90a06144c28b808b02ea04c420e85a5068a0f541c280db0e524c0c212885b041e09043199458815b14b40f4849e81171da40af96bd243617b2014c48303fa07fc04580ad02ea05bc099934b06aa17340148043072603340798d9702c60c5416b4029815a05bc1aa81ff26961734099813502ea022c13e81fd00620f840c7817d0052058c6bc83c50586365c394843101521bcc14880250c5a20441b486451d964bfc0478bb7044a3c9a014c17d0b9a07f4a3682470ace1bb44cd8028815b022c241823b067602b41e3810528da095c1aa85c502be463a082c483067602b41dc840b020a13440bb41058476120c19d85af015a0ee41ef82c3078e09f40ff828f022605f4907843100521ca2056c483067608ec04581ff00860e4c1ad834107720334007800d05fe483a045c48303fe022cb5c823b0676010c1c983cb02a60ee42e6934501e5022e13e848303fa07fc0ba816f026a04b49a5808b2d2e0efc0e7856702c5022e0b7835503fe4d2c2e6813302ea09f4241803100860e4c07980cd05be058c19c83c9085a00948fb872905220ca41968811051625ac874403183fe0ed404580ad0062120cb4b972f0476010c1c9844502ea0332018c1ff0116055c0d6824b076a06ac0a686ed0c3e184c30c8105030a07140db931f0276036c23e88ed243600c4024848907c202dc3a1928103d907163f0824a830b041412583b52c060e7a082c105030a05cc0e284d92a8a0df20e2c105015a061412583b5035650ac0e287e12c8629620c2c105029a1bb404582b502c60334a658381030904160a686ed01160414b5f82b502c6091416783e107864c041c041058116053430c861f0dda02b40ff824b076a06ac0ba81730132026c14e81df04da0b3c24482af020909b61ef84d90d3a5514069826d2ce20a12136d2ff09e506464b191a31295053604581ab03fe055c0d683b50e51041605b83b503fe044c01084d507c20f3c1c994cb02c502de0ab817d23ad02b60ff808b02ae06b41da81ab25b5022e1da81ff015a0edc045827c815b092c05687e1007102b6300824b015a17442148531015f07fc2bc883d0c7102b60d5889504960ed405692ff00f6320c0828a58815b07fc1da80ad076e225412581ab02c60ad42d583d507ae061409d84d1038a320c0c88a58815b0fb444a83b5034e06ac0ff81fd090609f4a9683b907be0f84161808b048e08ec136840b02de04b40c7934b02fa365c13885f9089202bc3828625004a0ab40a6838d015a238c74180b6815b02b4a13408b8dfe4e2c3138271026a0d9419e808b049e0b521f6c3ed03fa120c13e93cd07721bfc1e780cd04e10fb644a81ab076a07fc1db956902c64bfc4868c8a84e307fc13843cf83fe50ac68143b9868e05cc15a439383fe009c03c8392876f259c693816b0359092e0d581a72c860ed40ff824b0e520ee4273424b8356069cb2189e3076a2b7c30081ff0dda05ac0d686ff0e0a1b5c31c883d107e46543b587fd0e361c5412580e50d3a2b5c0a989a2876b069c0d5860103fe0a5c1db83b529c22b821dcc15703590ed63f083b4876f18041ae8533234d0ed60ff8297034e06ac30083b52aea217c43491950e9a5ba4a6989e2876b590c52d43a389060cea122c2b502c61bb40ff83a307860f84167930104890ea67b884051cd50e8e23e96be873f009c03c877084e307f4138438f81a2029c8c9438983fe483a1bed14b07f244c21bbc5cd289e0712052cc8b168e321c1858015188d001e05280068237046c0034107820e001a02bc057000d0dd6283800686e30e24003436da44e001a15fc2bf000d0d6e272800686ab52bc003434b8a12001a1a3c735000d0d0e27d800686830ed4003433ba7c2001a19cc465000d0cd62008006863f0fdc003421d843a001a18cc3a3000d0c36914800686074f7400342ef8e4a001a16cc76d000d068e0d18006822f) (ReplayFast.packedGroup 6 0xf400a95f928fa46cc16d804100b63efc82e913903e604fa02dc2e903f61ea44fb8a8301c63ce2020cf8520223f8480a81fb2c7500f60028173007e00ac1aa8439023605d425b8415075600c401e901120261b5c2dd81fb0b1a038423c403d813e10540d983470a060d5421c84b700ce0ba401e8fbf021e4e1c24e87790daa1cdc89c803b11d2015c82e80c726a500f636b93e3064211e2015c04700e2102c04e40138be61444009895c800b016c0028071007e00f404e804100560054b308175074605cc0d381ab096e0264039902f1fbe3bdc0d98067021e0ba40a587790e6e02847a3877f20ad01ce0d581a702ea05cc01f83a3007a0054002966100e20274020805b013200ac25b82bd014e3aac052845d093602a45998a03167e048c16d8571016a0ba41758eed201602f405f85cd0c9a2c5c0398b60816b06c47f68f01028202d405e87330f2a0702054c20103e6426484f85c70d7d029e1d19661013207fc1ec80a7040207cc9de9098814f0af4038809d008200acb3080a701762cb44fe8b4705b60b9c32d8b6b0a6602a205dc071013a00ac05386c3057a06c403d849b092a02ec4fc8359150a0c7417381230f8a1f245a6926701b209ac0e040bb80e20274b3080bb018628144a989d8818702ec02080a8817706ecb9540a9ad962cd42b886c32d9602a417482ed1e02428405f80bd0b9a2d8c039823681530d3c54983730471029e36182bd16762c9c59b90c5092a0b9cb658b4081333e0c7c78f9f03e60ba459b8a8313ee2cec1a7852d04ea061a02dc00500e200fc01e809d008259840b9817507fe026402d81a51f9e00f4002817502e600fcb30801500e20274020809900b606941d181ab096e1264052942b0dd1029605280a706260c1c63140a796760c245b4405b87fe00541d1803108be023c02d8fc281334ef4002405b89320af402d8f03039242ca02dc1f309d62d6c59d80bf05d23bba01ec005081e05ec04c841107be00fc0b98175096e00f47dc805b1bfa401c087909903660ba40339387093a1de436186d50d9e447488c911b0336365c0538737006a00ec78b905301520c9c98940a782ea027c1d58165231d016e25b86d708f2203431a840f200a4f8c84b403d800a103c0188099082205d401f8173096e00f402d84b70dae11e440988370abe3e8a02dc4b702e600fc2088099081e00c401e81751f8500f624c83d3007a0fc440792230ee60eec2c5859f0b2e407c0669070800b00fc0b98175096e029c04c805b0836069405d80c309320f4c01e83f1101e488c3b983bb0b16167c002901120ba033606693c4800b00f424c83f1101e488c1dd859f0b16156c40692b10ee60f4c1ee800500d24efc7f280cd85660782061cfcf096e1b5c23c880d10264ac441b855f1f8216e41ee80691efd02ee053805b0836069488e80a700b6106c0d284b70dae11e440692b1221205cc25b85b907ba01a4806405b82e6029c04c83470a26140c26c803f02ea06ac0ff8419006206b422d86dd0092036c9f795910e520dc414e805b0c7a03440b38f0a814f05cc26c803f0a22012c0d2804d81e604c4885404b81860fcc1ff913c802f003c00b809c807f05cc0ba809b014e10d405d817d034a012c26c81f1009a1b0c066820b0db602e4097859b094e3f6401f9743038d033606183f31f821a1c89e404d873e030c1f98fc1227a0994343404b8126025c04d80bb02fa042c01080a7034a05d41d18157002a05cc0d381ab00f64ef4a159253079e1ba42bb856b00960b8ca408451009a033407c404d809a28649408a58809b06fc14c880901ae04243b28767233e1dacb6984ab23722a9a025d2530aea15ac9de804b0c46244c07d828d037d012e9de942b0dd2494ca27837702ae10ccb0989130166012c0f581be80970b6c02580e72cde1f6c3b592810099039e4b1848d189902ee04d8093012e05cc05d942b24a60a3c07340bb8126025c04d81850216029c22781ff036a0bccaa781a5087e055c0b98175034e06ac1aa843923661c2c05d891306320fa407d40bb8dd60b6c02580f5032202ea0c2c09b012e05cc0c28355031f10e49d5818ba3ea0df20c2c09b0086024c0da809702e605d4929831f01cd05f601880a7013605cc0ff89ab079e13520a6c4ab01c628d2085c173021504be3618fbb201a428c24d812985820682085c48b079e046a07cc6d7223903361ff81bc818744241fc911c814f029c04d8476814f05d404d8097022e0e8c00a81ab0062030c05380f9029a0334097810b08ba0c2462d410b825e01ec656852d0216081c094410b82fa042c8c096ec82fb02cca228bb6829b0e8c097842b061e230a053c0c302ea026c04b8117007205d41d1809b002a05cc0d580a7200a053452582e9212d053622e8a450612294a061c1ff052e05d404d8097022e0e8c0d380c3007205343f08af0829b026c04b8175022e0e8c06180390062069c0d5964315ae31f4b3491f328be2f7460c8ba3051a072c1fe82108187053405380c282bb07fc0fe848304fa06ac0ba8d0300523d3c121414d813600c421a860b022a029c88640c383fe0a5c0d580f9013610d408a80150126025c0188a5b149a0c0451e8777221a296c1808a3d069e10d416581cb06ca0e843a58263145a25047b28f3f212d029e07c809b086a045400a81f1096e09dc52280a7041a)))) (q (q (ReplayFast.packedGroup 6 0x87c2d98053284e077c49980250b9a043c0ff833900ee4ea2087c1ab0d3207c414d80910c060cdc0b881f1087e4234907967a81b300640f8815701b2043c2d98053284e077ca3e93970d1a240ca6681ad07363854394410f83e200ac0f340d983e200ac5188e828033006487481a521f900660f8802b003216cc31b4019a656003400c92f903fe07c40158f452756036466b927a810f16ac043410b883a0e0a07cc1d102c502ee25f80ba814b05cc0ba810b014a045407c840f035600f424988af021e1a4486f84bd1ffd045608581ab082a102c0b9803d02aa124a085c0a5035600f4249810b2722045486f84bd02e63ffa08ac03d27220fe40d290e2821706ac01e8493014a43941fc90dd05fa05cc07ec0fd21d502960d5810b022a12dc8908173074a02941de855c822b12dc890841902e60552087d0d5097a3fe2085c03d092504260b1817501f3435c87286911f5d010607c813303fe0102081c2b9097e3b4c85f81f520e9040620c85c5014a17ba07cc1ff07460f2c020c04102a503d63bd8a2081e7069402780efae3e118a009c1f1007a03bc0f881030dbe004ca32846281df0694477400b860608c400585c72e3e519405b40eb82d6086c30d829c81cf16bc10c931314624e5c23093fc81c3038420282b8819714ac4b783a9097e040473d40b182ae1182014c1ab005100ee01d8313060e292a01dca59061628fa01ac1ab013e05cc01e8493026e00d42e485c506f900d6249813702ea00ec07780348077011c0c7403581ce124c09b86c105c205d401a84e1034e011c1e4884705560094b5480b11266244c3198093011a51249cb808f0e8a00ea058c4932d520b8409b80cb1f3608ac0a381f10c66391c42a8207011e00ee01d86d9121100ee01d86c3016100d60738493026e011ca6584570b56490c07782cf0d82009401a82ab0bf64dc401080930bde0df201ac2e109c2039c22b84df006a011ca658157034e1b0c8d280fb23a2089c0f88387260603ac14182a51b76023c07984a10163431405840f3826e090c48440ef890a193417740e7808e04544c793cb07a20afc2b5815d052a062a071c2e52285038673b83ff1cf9036e081816281b310b4217802507ca0082068c1ff060903368f984aa818707fc0d640bd82ae172c1634091853a18bc14d400f801e02440d280bc817f502c19a40bd87f64502048c1a51db5020e28a8402801f003c04182031d91020e0d2800f04063b6a007c00f017a024405f80cd01a2199485d81570106452421f80c30946036490683db097e407a06cc5bf010612dc0ff851d098e407c178801b0f4a4c943e9891d09ee3f2ca38916281a3033400780bd0122020c2e3971f0f3e519400696d5067202dc9cc40cd817a445c2e3946520125c7c25b80bf2136003c0ab80910106009c36180b71b2e128c06685ef03e20ebc323911f0dbe448a066c5a720d2415432381f5075d02de0ff83d9085a08f40e18024801f02f40488083001e11dc886400f904e07fc05b8117001e003492982ff0ad60f3490782d6812338ec70085a5012102fe05e8eb91da216942e380bf1a260f4205fc5a519da020cb8f879f001a4eac19c843f1d9102f604185d1080a3ae46768ec9017a3b5ca388e6f019a055c21f80c309463a6c05f84b703fe0bcc28e81f7098e21ec73f40cd8b5e0e9c1e8800f001a209c17f8388817b3b246768083017a128c01bc03701861734a5080b724a6003408b40c382ae10fc1b140bd9d9233b42e880830c8e02f40ab843f1d3602fc25b81ff05e614740fb84c7017639fa05fc3db241a12fc73f40bd8da233b42e8808320a23a2c3f8849103ee0564737882703fe02da05dc6c5014d02de1918738816b3b3c1fd913681530e2c23040a78c8e0eba052c56b0386009a050c173026d027e01e9390802f005c0d391a481330e0c0b9800b046202642e29361041a123a04cc1ab01320834835409982ae06b40ff8073874a124a005c383000a0e0c0058073041a17cc0b986dd026d01ce1c1800b00e617cc0b986dd074901ce23683bd02e60e92035c5f305620a72034c06f1072027202dc05b034a170c2e2917680c706ac249405b8b8a44d41fd83f31d9a444c1068439284217cc12b81e500de04da020c1ff0226132405b403f80c64d1a01ec03f000a05cc015835500b6105408d83ab0062019c020803d087205d425b90a71f4240c436b91d524d211e2033d353290a031c1ba405b808200f40028173007e00ac1aa8439008e05d4a3e91b3206242ac7f790a71f42080409f4041807a00140b9803f00560d5421c804702ea069c25b804100b657e4a3e91b305b60fe47a99035217a0af424d814c80b712dc0b98005007e00ac1aa8439007a105485886d70b7211e440692b107ba01a47f840419efe3e94034854707f100f601e85c100d605cc01f800500560d1c28183550872046c0ba81ab096e010420a83ab07ba00c43fa87f9264a496c93284790daa1b5c02d82e9103e4e1c0f98fb11f9a3e544748c7100ad016e20a802b068e140c1aa8439204223a402b80c7053a3ffa020c03d000a05cc01f802b06aa10e40238175034e12dc00a83f92bf251f48d982db00823e247f29021057a07ccaf8404185b60ba402081f301de0e547ca404185d255b44fb8a8301c63cea01ec00502e600fc01583550872011c0ba81a7096e) (q (ReplayFast.packedGroup 6 0xa12000c01103a2000c000800b03e216cc029942726a60d9400b8223003e022400982b5007a05d404a817b0d3e59ec010802503a6172435d8931050a039c28682d8804b07c49a99427004200048de80a504f6173a010c1ab03e20a6c05240138022000c2d981f126a6005ca1380530002105c00981d30049004e00581ab000616cc0f893530022005c00f81d10112509c2ee80490b8a170c20b80130122594415b90fa8027002c0d5801103a2055c0d380030b6607c49a98017003e0224a1385dd0092171420b836b071a004c51894cd035a46ac821948902ee04ec01d401f802e004400181f126a6014c2d981a703564e5c01080a5003e0e34012c1d10c66009c4c282fb02a2056c489401f802207440f880030b664e5c01080a5284e014c319801f004e0a944c282f6803f00840f8801103a2002c00185b3272e06ac05282b526a6005c11194270566014c0ab801f0c66044c0138493130a041425d90ea8043000c0f885b3272e00440e8800b0026029415a4013800600040f8942726a6074c00b82230566014c2d98157002207440d5800b082e007c0898285092609649f486c3020a004c30381f92121007e00f849311c20e9200fc0c3075a136200bc011077e000c0f89353284e014c2d981d1034e06ac0058d2301f6088400b82b5003e019c07b91cf0042327c012827f004e261423e8072804b05dc44b8138804308840ab846104c2146c13c82cd2815007e00881d1034e03ec00181f126a6005c00582b5035628c449d80310c3e170c4c285dd092647fc8d58180802f055c00881d1034e000c0f880952d5249642308a31014900460018001001607c40089635002e509c9a981a71a4603ec095806128fa509c0d381352c6a17cc0dc80bf02ed005e012810a8023000c00581f1002e007c085804d002251242f9913f02420a1425988da803f005c001800b03e2509ca3e93530d1a007c0f8942726a60d94a3e81ab0e52043401a8333056a51240488212803f51f40f8942726a6055c0d68e270be600841be40178006000400581f1002e16cc029942728fa4d4c21f813506ca06940b88021004e007c0b9802b0222483ca68401f803e0182015c03d10fe17ccb0e4021834e06ac0f894490c6601840ee803d00d2124c9f484c303f60e5a00fc5f301a222e200bc003001607c40088017003e0084012c1a508c500860d381ab007a05d40348493050a06946dd829d049a03c402582510202016c29d843b097612fc255846b05d63fba00fc00b03e251240d2804a802f002c0088003035607c400b9449010a01140ba809d011a01bca1481a5053a4c4ca4086eb0962041a008c1ab03e20a6c0528010802f0e1c04882848007000c00b80a4800f001c8d240178006008400581f1003e07c40e8801703e20744a24810103560a6c01e8493034e02441c380690f5606940f984c2803f00ac00f85c5035600f40508492803f069c0d5829d003e0a6c012893b0b4a0dc4118845f2d5202640488929235500ae0d5829d2ab6007e2b68575085a24cc30b8b4f03de0c0a009cea509763aba001c7bf004206ac00580030056124c0f881d10be6004c00f402b804207440058003096e03ca001c1f103a211640d585a50bde00ac26c84930f56000c02d84bf097607cc7f7402b83a207c4226843f089e17cc0d58157103a000c035829d034a05c40b7941f06be51141988058804306ac0058021007a124c0158173040207ec7ed9030805706ac010803d092605cc015807d03e612f4853402ba0ba12f47f24021856a0744030400b80aa07c4060802b001600840388e82818307c4005802100e201540e88215042e143421780c10b9a058c16c80d3073603640ba861f04a64ec439486e7046a0b5415383aa8183002c01081f100e2074406040d987360a72060c163007a5592038c5c70812085410b842d12524fca010c07100aa00840d581f1053a034a038c1ab004201540f8829d277a000a010c00b03a2055c06c80210b8e24ec8bd8929004a0dc40e886a70461008606c80c70192015400581d103e2036c0388021035605d401e81a70182107c069809104aa0ccc4d581e281b7036407c800a81b307c4015805500161024741408982ae009449d921880ab07c4005808900a9021e0ab8086811307440ab85c70812169c0128087885a45ec233830c80ab002c0e881f100aa01c42058045007a48ec2b581df00ee042202ac1ab0002002c0e8815703e2058c1df83c10786509c9a987611d524e5c0448365047e240c83394cd08c2245421380250b9a0f7c1f1849324fa1a5434f836b053625348df82792c0a04ec043822f00aa0364278405592de036406d8055032612040b640db8d4a2b2206cc34f07221f643ed919f232a064c92080de810f07c401dc03b1d56064c8cf87d912de228c1a84077849e093410b4027804a24cc0ef400b83e2002cb308076801700640058027007a01de00c800b01b5009e9c894a1241a06ac24980e1020612fc1ff84051d75002e00c81f12e3e4ef42e385ef0b4e002c01380130005002e00c81f1027a002c045401983e224640f8802b003201dc2e592f92656021c00680d9021e1f2c08a91f5275504560ff83c9108e120c1618446821f16cca3e9397108d036697c81ff03e200ac06c876105e501de03b80d983e200ac741407781b210fc00c81f10002) (ReplayFast.packedGroup 6 0x1eb2181a70356001c3ad801b14b213e4005801b035600fc01d8729077e00241ab809b000227e2005c02d0356001c3ad803f003629644f1922f01ae4ba40058387002621d43c98193027607442718a53077e02f417a828a807f06ac00d80070eb6112c52c403b801e06ac01d401b801e06ac00d803b85b200ea00dc1a7035606ec52d89e3000e1d6c0d58891263e4674a69814310de21840748194800f00b40d58047096a06ac02280070e5200b40d581a713c601141378a21007e00044fc8453141a22a4517835329a621bc3b596ad0036294a023c13b02d20dba022c015005900fe00784890d660c6a016c00f035628fc1bc8891005a011411781a714b6278c38d931f007e4672022c02d035628fc1bc8891034e278c01d81bb0e364c7c8ce8a5b007f21bc0a080e904e6115201dc1a713c6580c001402d834e06ac51f83790e3621d43c9886f0ed6278c27689750f5e124c09d803b0e5200fc52981ed0a5a0d9c0d28031052200b433c80b300025c6c4fc84db141900fe0d280288077001c00140178fae005a01bc1ab01c90086010874e8037006c003403382ae02a2016c15700ad00ae0e885da80170634005402783560122012c1bb1e1100860b5807e801b06ac006401f82d622aa00ec1bb280d006e0e8825a80330d94243401386fe0dcc4f1400f8356590c0074011869e148a007c1db001e00440ff84930a1a14042858adf0d421c54277844b09c621bc4398875013612ac3a48423002e2b8456b81d106860efc00987c0802f14c4214800509721f3a009c61f0511004600896430305004600781ff0926076c287850d0a16590c0088ae109ce479454d801710de201465e871b27a61c541b58aaf0d3a0aec0e98bf5157a47cc25586ab109200040098a84802f003cb2181db00222b848f28a9b0a660d7427385010a161dac43084230312061caba89a30166047c30094cd10d651140e8947c80270c5c06380d706860e62008c1bb00221e043c3919510820202008c2e70376590c00781db0a02142c4d1885d0cfe2a6c1a684ae801f541c3ec87e11146060a006c039034e1f8456b400b81da1952002c42908d1000e0068003000a027c0254005801a4ef4001800b001a0014031801100f21b6c05c8101041607c400740118006129425d85248017000c006800b00220134002806305fa067a008c00d277a000c00680051212018a001c00d0016000c01e80632722241a001c00d008e05d400181f1002206bc9a689b3000100460f8821f20a216cca138001055219ecb3d4003801a553c0cb803d07b605c40ba8477087e4e44008821f0922010c005844b097a387c7e090af000604a48a24011801a00f423b9391087e553c0cb83db02e2010c00584bd001e387c0019144801f002c21d844b097a42bc0629062801b003405a81d7002245442028ece801b004c00684dd001e013c0218036801f33dc2028e42801b004c027800b003612fc03181ff09b2135c9a58489043e0cfc0a7800f002e46cc006932b1dba101483b8f2f21821664119811c802f006c25f804f04d2005c00c401b9dc610148b54019803210147708e911ce606a40514019a2d241dc7978fcf0466028a00bc7390032005c20290c1014e45a200bced51dc202ec750401380260f5c231800b097a018c1aa80ce8027002c009801708c601440298fc120c600740d584930a4a01e400d8458803b002c1cf84d90a22006e36d81f1027e451200bc013001a4982009c0170026080c07781ff096e118ca268e6d0116171c021800b0036168c36d85ef269608f44a781f11d423b8c361803f0b7e0acc1f381451ce5006e10180ef03fe118c04583d9096e33dc36185c70086002c239849709ea203431a847702ae02dc0008ea11b2e006c77140178b4a4f2c2268219002e022c1cf80790a4a0f6a00bd6d50922169410c93cb089a010c00586c3002e387c1aa83db0a4a116436d81f1228a438c1048171215e418c0418fd90341005e9e596d5087e51cc2e88043289a5c7c0ff816106721ac40bc94231b960ba42c289e0802711dc231808b0d8651347b4800b1d7a171c704804302ae5c7c85184b703fe02dc6cb83d90a3a44ac000847f00360bc41d787a50f4e191c992925b266a159427a802d0159002e6c28d83203a002c0e88017204a004c80b85c724c2022c9de971f001a3a040ff80b724f6080cb6a900c8027407400581d100260fec740401387ae005c812901d0356004c21e9002802f407400581d107fe0fe4202900d202e3a0401e85b68017007c7c5800b1d02005c812901d003a1054348900c803f002c0ba8e80801701ec0bb8017204a407403d800b202e02146bc90290da2007c6d88fe8803f005c812901d00f6002c0428d792052405c00f820510b1007e00b9025203a01ec0058085043e124441a925b0399007600b902507fe0fe4202900d202e0fac7404017a03a005c20c8476802f3a0480e847720064074209900d081a06ac00b801327de147c81440138026405a00bd01d08264034019840d202e017c0f8820900463fdc7f487531de2167c933826725064ab2009d02b09b212ec24940118f3e5c7c006827d2da9002e7fb8e81080a3a04203900d0dae0072003c1ff05b1000e32785af0a3a483c3d14001801607c4001801103a2069c000841b0216021c2d3913f1252001c01080772572))) (q (ReplayFast.packedGroup 5 0x2e00781d1077e002c2fb8357059d00de01480358d8600060d38000806704dc26c84928003590c000400589d20012007c00f05b100b6007815280570c94002402591a60012010d1b90009007ea868004803b003c26b4015801e1472009c00f035900362cb83ba801317441d94003800a2abc07d89910c664bf40d28f7c800306ac00287e1000a000456f82e70376000c15882d1003e00344d186010a91000e00782e7157a06ec009822f0012000c25589a302e605bc09387871ce621042c1401395361ab40064001800e2b7c57080050c122b5ca2f8a9b0026124c00a8001016603240638ddb0f0246549e98cbd155e0a8c08c4001800a182456b945f153600740ba8001157a47cc255802b006a4ec2000c17506ca1ae40008a85095216740498097135d007600284930c122b5ca2f8a9b003a00ac15084ab23e62af41b28021023e1ae40008089150a17842ce81cb12d61c32010d5d9033a196c3c0803729d1007600282e5003a483434c94a12e3e032a00ec2b5226203fc2e18032802b124c0d281d100060b940ec81731d8a018407194490c660a342b94013800a182456b945f153600f400981a503a2000c021801502de010456484ab254647cc4378abd0ed621843a08ddb2aea41b400080b30c02196c16e8a848027003c002860915ae055c0d680310026376c05980b11206109c18883d708d22014140899f0955004e00280310c122b5c3c0878b232a21a49e98715254641b4557869d1592196c47580152b2e033455e40078fc2001600981ab2c86001c52d81bb0009001e0038065007100160d59643000a00843ad4005801e06acb2180070072069c4f185310852534c98f886f10e604ec00240138356590c0038039003a29640098a53004a14c40d389e30a5e087452d87810ff6206c2f18a2f003e549c300811f07460ec4a6140258eb6590c0d5801d0043296435080070072005e38a801710e9004eb2181ab003a296400380390a52069c00980210eb610a43834021ac8606ac0d389e3003a001c01c8529004200940f640218356590c0038039003a069c4f1852f14b614a452c8367053e0db433c85a90c0203d421486ad263e46740578a0d0276035c2eb8021024a27e2012c00f0356590c00380390852534c023886f10e600163e6874908fe02ac002401d8356590c00e8a53000e00e40d389e3002614bc52d82e72c1228ba00ec1ab2c86001c01c81a713c614bc52d82d3058a0b4419583290eb6178c03a92850f01006e2fe862c8017003c0ab81d1077e26ac0e7812d0675000e00782d900050026007815705a60afc33f801d03760a5c19786130dd6110401285c50689) (q (ReplayFast.packedGroup 4 0x74c001400d806a193434b85890b46058a005c007035600440058ad7002e124a005c0010356124c00581d10895002e01a80010356001c0ab8493006e004c394800b09c612aa004c001229e001c000800909c6069c25581fd0026006c00a800d0031006e3508000801b00d400081ab006e138c0b785d11f8e3b3401786d522ba4b6c25190b700ba07e401187530ea2488c31a800d22264e6489a80d525c1006600381ab006a000400484e3034e12ac25b81fd00261ca400a80330b8e4e6407e803b03e2082417d808f0082444c80d806d1d9900560d58001006e05cc0198411229d002e0058175007d002601a800100c6002400c81a700520054365800703560ecc564800311d606644d1401580c600f48b0819b000e38cc718803700c60f7c8ac801b002a131c80d81490efa1e9c76690b710a247aa00cc03700120f840d38001006a06ac00386a306f200a412584ab0e3221bc3b58039000613bc4d180210eee2a6c14680190b39002600081ab000e00cc01381a702be453c0048ac8804f00041bc86a30e3221bc3b581a7006a00040d5800704ae453c0138309134500de0008049006e0112024c001000e069c023c45d0955011622580628083001c00080350d42223a01fc1d1001e0efcb5b856f096100ee01a93f301d617b201cc3090001) (ReplayFast.packedGroup 3 0x1a7000206ac0038003000a00240e886a109261a8c34e964315922b5c273815f0d5a00ac376828f003a2a6c55781d3095611fc0bf89a2801306ac000800508ee0024225849280130004003804300061a740168046800b000c34e8008800700d400381ab0022000c0028ad70a6213bc356802b0e2a2a6c557886f051a1dac3fe802529ce20ec55e40038002000c0e8839d23d5000e01a81ab000e00440058031006e002400680030e522b8400780dd22ad003601a81ab000e00a4255852d15365d1c00f4003806a001c0d58037007a2614376803100520da4148918f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40730 : (runProg 6 (evenMask 217) (s40730,get4 s40730 0) p40730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h40 h44 h56 h63 h64 h72 h76 h80 h83 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R Z7341 u24 24),(R u1 Z3 1)⟩,⟨(R u28 Z1004 28),(R Z4794 u72 72),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u44 Z1833 44),Z5574,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨Z153,(R Z3986 u72 72),Z7564,Z153⟩,⟨(R Z1195 u83 83),Z5194,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u45 Z2084 45),Z5720,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2985,(R Z6778 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z354,Z4294,(R (R Z7686 u24 24) u64 64),Z354⟩,⟨(R u28 Z1414 28),Z5304,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3197,(R Z6961 u83 83),Z3197,Z3197⟩⟩,⟨⟨(R u14 Z689 14),Z4514,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,(R Z7176 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7385,(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R Z4815 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),Z5605,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2781 u120 120),(R Z6600 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4022 u72 72),(R Z7595 u83 83),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5215,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z5776,Z2170,Z2170⟩,⟨(R u63 Z3005 63),(R (R Z6817 u64 64) u83 83),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u14 Z465 14),Z4344,Z7761,(R u14 Z465 14)⟩,⟨(R u29 Z1470 29),Z5335,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6114,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3303,(R Z7010 u40 40),Z3303,Z3303⟩⟩,⟨⟨Z768,Z4568,Z768,Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6386 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,(R Z7218 u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7503 u24 24),(R u65 Z62 65)⟩,⟨Z1124,(R Z4839 u72 72),Z1124,Z1124⟩,⟨Z1953,Z5645,Z1953,Z1953⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),Z6668,(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z263,Z4202,(R (R Z7622 u64 64) u83 83),Z263⟩,⟨(R u28 Z1323 28),Z5241,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2203,Z5854,Z2203,Z2203⟩,⟨(R Z3051 u127 127),Z6850,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z529,Z4403,(R Z7790 u64 64),Z529⟩,⟨(R u93 Z1496 93),Z5361,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u78 78),Z6172,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩,⟨⟨Z904,Z4664,Z904,Z904⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z6432 u83 83),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,(R Z7264 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7537,(R u1 Z99 1)⟩,⟨Z1145,(R Z4862 u72 72),Z1145,Z1145⟩,⟨Z1974,Z5688,Z1974,Z1974⟩,⟨Z2958,(R Z6712 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z308,Z4248,(R Z7658 u24 24),Z308⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨(R u44 Z2244 44),Z5996,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3099 u108 108),(R Z6882 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z550,Z4462,(R (R Z7817 u40 40) u64 64),Z550⟩,⟨(R u93 Z1528 93),Z5387,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z6230 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3382,(R Z7116 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z933,(R Z4772 u72 72),Z933,Z933⟩,⟨Z1800,Z5536,Z1800,Z1800⟩,⟨Z2664,(R Z6476 u24 24),Z2664,Z2664⟩,⟨Z3619,Z7311,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7357,(R u1 Z12 1)⟩,⟨Z1028,(R Z4800 u72 72),Z1028,Z1028⟩,⟨Z1847,Z5584,Z1847,Z1847⟩,⟨(R u56 Z2747 56),(R Z6566 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z163 u12 12),(R Z3994 u72 72),(R (R (R Z7570 u24 24) u40 40) u83 83),(R Z163 u12 12)⟩,⟨(R Z1199 u83 83),Z5199,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u109 Z2121 109),Z5733,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,Z6800,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4308,(R Z7740 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u28 Z1420 28),Z5315,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2317 109),(R Z6056 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,(R Z6972 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4526,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5433,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R Z6352 u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,Z7182,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7396 u64 64),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R Z4821 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5611,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2785,(R Z6612 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R Z4031 u72 72),(R (R Z7601 u55 55) u83 83),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z5786,Z2182,Z2182⟩,⟨Z3028,(R Z6823 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R Z483 u12 12),Z4362,(R Z7767 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),Z5341,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6130,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z7014 u40 40),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z813 80),Z4582,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6398 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R Z7224 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R Z7509 u24 24),(R u65 Z66 65)⟩,⟨Z1131,(R Z4844 u72 72),Z1131,Z1131⟩,⟨Z1960,Z5657,Z1960,Z1960⟩,⟨(R u49 Z2901 49),(R Z6676 u55 55),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z292,Z4214,(R (R Z7627 u55 55) u83 83),Z292⟩,⟨Z1342,Z5247,Z1342,Z1342⟩,⟨Z2231,Z5962,Z2231,Z2231⟩,⟨(R u28 Z3056 28),(R Z6858 u40 40),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R Z535 u12 12),Z4422,(R Z7803 u40 40),(R Z535 u12 12)⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨Z2435,(R Z6184 u83 83),Z2435,Z2435⟩,⟨Z3335,(R Z7087 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z908,Z4684,Z908,Z908⟩,⟨Z1755,Z5519,Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R Z6444 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3586,(R (R Z7271 u40 40) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R (R Z7542 u40 40) u55 55),(R u1 Z103 1)⟩,⟨Z1160,(R Z4871 u72 72),Z1160,Z1160⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),Z5695,(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,⟨Z2968,(R Z6736 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R u39 Z315 39),Z4260,(R (R (R Z7663 u24 24) u40 40) u55 55),(R u39 Z315 39)⟩,⟨(R u28 Z1368 28),Z5275,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u44 Z2250 44),Z6008,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6909 u40 40),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z557,Z4476,(R Z7841 u64 64),Z557⟩,⟨(R u93 Z1535 93),Z5400,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6242 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,(R Z7136 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z957,(R Z4777 u72 72),Z957,Z957⟩,⟨(R Z1813 u103 103),Z5542,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,(R Z6484 u24 24),Z2674,Z2674⟩,⟨Z3637,(R Z7319 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7364,(R u65 Z21 65)⟩,⟨(R (R Z1037 u83 83) u92 92),(R Z4804 u72 72),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨(R Z167 u12 12),(R Z4005 u72 72),(R (R Z7576 u24 24) u83 83),(R Z167 u12 12)⟩,⟨Z1232,Z5205,Z1232,Z1232⟩,⟨Z2136,Z5740,Z2136,Z2136⟩,⟨Z2993,(R Z6805 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z429 u13 13),Z4318,(R Z7745 u40 40),(R Z429 u13 13)⟩,⟨(R u28 Z1428 28),Z5320,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,(R Z6979 u24 24),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4535,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6364,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,Z7206,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R Z7492 u83 83),(R u1 Z38 1)⟩,⟨Z1105,(R Z4828 u72 72),Z1105,Z1105⟩,⟨(R u109 Z1917 109),Z5618,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6622 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z244,(R Z4042 u72 72),(R (R Z7606 u40 40) u83 83),Z244⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z5802,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3035,(R (R Z6828 u24 24) u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z499 76),Z4378,(R (R Z7772 u40 40) u55 55),(R u76 Z499 76)⟩,⟨(R u93 Z1488 93),Z5347,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6148,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3316 u120 120),Z7029,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6410 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R Z7232 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7523 u40 40),(R u65 Z70 65)⟩,⟨Z1135,(R Z4850 u72 72),Z1135,Z1135⟩,⟨Z1966,Z5665,Z1966,Z1966⟩,⟨(R u113 Z2928 113),Z6684,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4228,(R (R Z7631 u64 64) u83 83),(R (R Z297 u72 72) u78 78)⟩,⟨Z1352,Z5255,Z1352,Z1352⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨(R u44 Z3066 44),Z6869,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z541 76),Z4434,(R (R Z7807 u40 40) u64 64),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z5375,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2471 80),Z6200,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3351,(R (R Z7099 u40 40) u83 83),Z3351,Z3351⟩⟩,⟨⟨Z923,Z4702,Z923,Z923⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨Z2628,(R Z6456 u24 24),Z2628,Z2628⟩,⟨Z3594,Z7285,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,Z7552,(R u65 Z118 65)⟩,⟨(R (R Z1171 u24 24) u55 55),(R Z4886 u72 72),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z2067,Z5708,Z2067,Z2067⟩,⟨Z2973,Z6761,Z2973,Z2973⟩⟩,⟨⟨Z340,Z4274,(R (R Z7677 u24 24) u64 64),Z340⟩,⟨Z1380,Z5283,Z1380,Z1380⟩,⟨(R u44 Z2259 44),Z6020,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6928 u55 55),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4490,(R Z7847 u64 64),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),Z5406,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3405,(R Z7146 u40 40),Z3405,Z3405⟩⟩,⟨⟨Z989,(R Z4782 u72 72),Z989,Z989⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨Z2678,(R (R Z6492 u24 24) u64 64),Z2678,Z2678⟩,⟨Z3644,(R (R Z7324 u40 40) u83 83),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7371 u40 40),(R u65 Z25 65)⟩,⟨(R Z1041 u92 92),(R Z4810 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1863,Z5599,Z1863,Z1863⟩,⟨Z2777,(R Z6588 u55 55),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z182 76),(R Z4010 u72 72),(R Z7591 u83 83),(R u76 Z182 76)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5210,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2151 44),Z5750,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,(R Z6812 u83 83),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),Z4330,Z7756,(R u65 Z447 65)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5325,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7000 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4548,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1648 80),Z5447,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),(R Z6372 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,Z7212,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R (R Z7497 u55 55) u83 83),(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),(R Z4833 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1945 u40 40),Z5635,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),Z6654,(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u14 Z256 14),Z4194,(R (R (R Z7611 u40 40) u64 64) u83 83),(R u14 Z256 14)⟩,⟨(R u28 Z1311 28),Z5232,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u44 Z2191 44),Z5814,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3047 u127 127),Z6843,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4396,Z7784,(R Z510 u78 78)⟩,⟨(R u93 Z1492 93),Z5353,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6164,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7044,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R (R Z6420 u40 40) u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3540,(R Z7249 u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R Z7530 u64 64),(R u1 Z89 1)⟩,⟨Z1140,(R Z4856 u72 72),Z1140,Z1140⟩,⟨Z1970,Z5670,Z1970,Z1970⟩,⟨Z2942,(R (R Z6700 u55 55) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z302,Z4235,(R Z7646 u24 24),Z302⟩,⟨(R Z1356 u92 92),Z5261,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2239 u108 108),(R Z5984 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3079,Z6876,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z545 76),Z4448,(R (R Z7813 u40 40) u55 55),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5380,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2482 u108 108),Z6216,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3359,(R (R Z7106 u64 64) u83 83),Z3359,Z3359⟩⟩,⟨⟨Z929,(R Z4768 u72 72),Z929,Z929⟩,⟨(R u39 Z1770 39),Z5530,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2647 56),(R (R Z6464 u24 24) u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3614,(R Z7291 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3923,Z7559,(R Z139 u83 83)⟩,⟨Z1182,(R Z4892 u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5714,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2979,Z6770,Z2979,Z2979⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4280,(R (R Z7682 u24 24) u55 55),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1409 u92 92),Z5296,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6028 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6951 u40 40),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4502,(R Z7852 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5419,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z6274,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3424,(R Z7162 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u28 Z997 28),(R Z4788 u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u44 Z1826 44),Z5567,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2713 113),(R Z6540 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,(R Z7333 u24 24),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R (R Z7342 u24 24) u64 64),(R u1 Z5 1)⟩,⟨Z1005,(R Z4796 u72 72),Z1005,Z1005⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨(R u56 Z2736 56),(R Z6556 u55 55),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z154,(R Z3988 u72 72),(R Z7565 u64 64),Z154⟩,⟨(R Z1196 u83 83),Z5196,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u109 Z2110 109),Z5722,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2986,(R Z6793 u83 83),Z2986,Z2986⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4296,(R (R Z7687 u24 24) u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1415 28),Z5305,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2314 109),(R Z6050 u83 83),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3198,(R (R Z6963 u40 40) u83 83),Z3198,Z3198⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4516,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z5428,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R Z6290 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,Z7178,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7386,(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z4817 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u108 108),Z5606,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2782 u120 120),(R Z6606 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4024 u72 72),(R (R Z7596 u64 64) u83 83),(R u1 Z200 1)⟩,⟨(R u29 Z1266 29),Z5216,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2171,Z5777,Z2171,Z2171⟩,⟨(R u63 Z3006 63),(R Z6819 u24 24),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u14 Z466 14),Z4350,(R Z7762 u64 64),(R u14 Z466 14)⟩,⟨(R u29 Z1474 29),Z5337,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z6118 u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3306,(R Z7011 u40 40),Z3306,Z3306⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6388 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,(R (R Z7219 u40 40) u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R (R Z7504 u24 24) u40 40),(R u65 Z63 65)⟩,⟨Z1125,(R Z4840 u72 72),Z1125,Z1125⟩,⟨Z1954,Z5653,Z1954,Z1954⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z6670 u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z4206,(R (R Z7623 u55 55) u83 83),(R u14 Z267 14)⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨Z2209,Z5855,Z2209,Z2209⟩,⟨Z3052,(R Z6852 u55 55),Z3052,Z3052⟩⟩,⟨⟨Z530,Z4404,(R (R Z7793 u55 55) u64 64),Z530⟩,⟨(R u93 Z1497 93),Z5363,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6178,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,Z7066,Z3327,Z3327⟩⟩,⟨⟨Z905,Z4666,Z905,Z905⟩,⟨Z1751,Z5510,Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R (R Z6434 u55 55) u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3581,(R Z7266 u40 40),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7538 u64 64),(R u1 Z100 1)⟩,⟨Z1146,(R Z4863 u72 72),Z1146,Z1146⟩,⟨Z1975,Z5690,Z1975,Z1975⟩,⟨Z2959,(R Z6719 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u39 Z309 39),Z4254,(R (R Z7659 u24 24) u64 64),(R u39 Z309 39)⟩,⟨(R u28 Z1362 28),Z5271,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u44 Z2245 44),(R Z5998 u40 40),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3100 u92 92),(R Z6883 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z551,Z4470,Z7834,Z551⟩,⟨(R u93 Z1530 93),Z5388,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2496 49),(R Z6232 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3385,(R (R Z7117 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z934,(R Z4773 u72 72),Z934,Z934⟩,⟨Z1801,Z5537,Z1801,Z1801⟩,⟨Z2668,(R (R Z6478 u24 24) u55 55),Z2668,Z2668⟩,⟨Z3620,(R Z7312 u40 40),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7360,(R u1 Z18 1)⟩,⟨Z1031,(R Z4801 u72 72),Z1031,Z1031⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨(R u56 Z2748 56),(R Z6568 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z164,(R Z3996 u72 72),(R (R Z7572 u24 24) u83 83),Z164⟩,⟨(R Z1200 u83 83),Z5201,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2122 109),Z5735,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6801,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4313,(R Z7742 u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u28 Z1422 28),Z5316,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,(R (R Z6974 u24 24) u40 40),Z3205,Z3205⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4528,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6354 u24 24),Z2522,Z2522⟩,⟨Z3458,(R Z7187 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7397 u64 64),Z35⟩,⟨(R u93 Z1088 93),(R Z4823 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),Z5612,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2786 u120 120),(R (R Z6614 u40 40) u55 55),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4032 u72 72),(R Z7602 u83 83),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5222,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z5797,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3029,(R (R Z6825 u24 24) u55 55),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z488 76),Z4364,(R Z7768 u64 64),(R u76 Z488 76)⟩,⟨(R u93 Z1485 93),Z5342,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6132,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3313 u127 127),(R (R Z7015 u40 40) u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4584,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6400 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3517,(R (R Z7226 u64 64) u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,(R Z7510 u24 24),(R u65 Z67 65)⟩,⟨Z1132,(R Z4846 u72 72),Z1132,Z1132⟩,⟨Z1961,Z5658,Z1961,Z1961⟩,⟨(R u49 Z2902 49),Z6678,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4216,(R (R Z7628 u55 55) u83 83),(R (R Z294 u72 72) u78 78)⟩,⟨Z1343,Z5248,Z1343,Z1343⟩,⟨Z2232,Z5964,Z2232,Z2232⟩,⟨(R u44 Z3060 44),(R (R Z6859 u40 40) u55 55),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z536 u12 12),Z4426,(R (R Z7804 u40 40) u55 55),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5370,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6186 u24 24),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3337,(R (R Z7095 u24 24) u83 83),Z3337,Z3337⟩⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨Z1756,Z5521,Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R (R Z6446 u64 64) u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,Z7278,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7543 u40 40),(R u1 Z104 1)⟩,⟨Z1165,(R Z4873 u72 72),Z1165,Z1165⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z5699,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨Z2969,(R Z6740 u40 40),Z2969,Z2969⟩⟩,⟨⟨Z317,Z4262,(R (R Z7665 u24 24) u40 40),Z317⟩,⟨(R u28 Z1369 28),Z5279,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u44 Z2253 44),Z6010,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6911,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z558,Z4478,(R Z7842 u64 64),Z558⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6244 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3397,(R Z7137 u40 40),Z3397,Z3397⟩⟩,⟨⟨Z959,(R Z4778 u72 72),Z959,Z959⟩,⟨(R Z1814 u103 103),Z5546,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2675 u120 120),(R Z6486 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3639,(R (R Z7320 u24 24) u83 83),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7365,(R u65 Z22 65)⟩,⟨(R Z1038 u83 83),(R Z4806 u72 72),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨Z2768,Z6580,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z175 76),(R Z4006 u72 72),(R (R (R Z7577 u24 24) u64 64) u83 83),(R u76 Z175 76)⟩,⟨Z1238,Z5206,Z1238,Z1238⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨Z2994,(R (R Z6806 u24 24) u83 83),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R Z7746 u40 40),(R u65 Z440 65)⟩,⟨(R u28 Z1431 28),Z5321,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,(R (R Z6981 u24 24) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4536,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u80 Z1640 80),Z5443,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2526 49),Z6366,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,(R Z7207 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R Z7493 u40 40) u83 83),(R u1 Z39 1)⟩,⟨Z1114,(R Z4829 u72 72),Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z5620,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6624 u40 40),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R Z4044 u72 72),(R (R Z7607 u40 40) u83 83),Z247⟩,⟨Z1307,Z5228,Z1307,Z1307⟩,⟨Z2187,Z5805,Z2187,Z2187⟩,⟨Z3041,Z6839,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z500 76),Z4380,(R Z7773 u40 40),(R u76 Z500 76)⟩,⟨(R u93 Z1489 93),Z5349,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6150,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3317,(R Z7030 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z6412 u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R Z7235 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,Z7525,(R u65 Z71 65)⟩,⟨Z1136,(R Z4852 u72 72),Z1136,Z1136⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z6688 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4230,(R (R Z7632 u64 64) u83 83),(R Z298 u78 78)⟩,⟨Z1353,Z5256,Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R Z5978 u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u28 Z3067 28),Z6872,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u76 Z542 76),Z4442,(R Z7809 u40 40),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z5376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2476 80),(R Z6204 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3352,(R Z7101 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨Z1762,Z5526,Z1762,Z1762⟩,⟨(R u56 Z2633 56),(R Z6458 u24 24),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3595,(R Z7286 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7554,(R u65 Z125 65)⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z4887 u72 72),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5710,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2975,(R Z6763 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z343,Z4276,(R Z7679 u24 24),Z343⟩,⟨Z1386,Z5292,Z1386,Z1386⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6022,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3158,(R Z6931 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4492,(R Z7848 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5409,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,(R (R Z7148 u40 40) u55 55),Z3413,Z3413⟩⟩,⟨⟨(R u28 Z991 28),(R Z4785 u72 72),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u44 Z1820 44),Z5553,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2679 u120 120),Z6534,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3645,(R Z7326 u83 83),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7375 u40 40),(R u65 Z26 65)⟩,⟨Z1042,(R Z4811 u72 72),Z1042,Z1042⟩,⟨(R Z1865 u108 108),Z5601,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z187 76),(R Z4011 u72 72),(R Z7592 u83 83),(R u76 Z187 76)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5211,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2152 44),Z5754,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2998,(R Z6813 u83 83),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),Z4332,Z7757,(R u65 Z452 65)⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5330,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u109 Z2326 109),Z6096,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7001 u40 40),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4556,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1652 80),Z5449,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3493,(R Z7214 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7498 u83 83),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),(R Z4835 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1946 u40 40),Z5636,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z6656,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z4196,(R Z7618 u83 83),(R u14 Z258 14)⟩,⟨Z1315,Z5233,Z1315,Z1315⟩,⟨(R u44 Z2197 44),Z5840,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3048 u127 127),Z6846,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z512,Z4397,Z7785,Z512⟩,⟨(R u93 Z1493 93),Z5356,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6166 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4654,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5491,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z6426 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3542,(R Z7256 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7531 u40 40),(R u1 Z90 1)⟩,⟨Z1142,(R Z4857 u72 72),Z1142,Z1142⟩,⟨Z1971,Z5673,Z1971,Z1971⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨Z305,Z4236,(R (R Z7651 u24 24) u64 64),Z305⟩,⟨(R Z1357 u92 92),Z5262,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2240 u108 108),Z5990,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3080,(R Z6877 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z546 76),Z4450,(R (R (R Z7814 u40 40) u55 55) u64 64),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),Z5383,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z6220 u55 55),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R (R Z7110 u24 24) u40 40),Z3372,Z3372⟩⟩,⟨⟨Z930,(R Z4769 u72 72),Z930,Z930⟩,⟨(R u39 Z1784 39),Z5532,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨Z2652,(R Z6470 u24 24),Z2652,Z2652⟩,⟨Z3615,(R Z7307 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3946,(R Z7560 u64 64),Z141⟩,⟨Z1183,(R Z4895 u72 72),Z1183,Z1183⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5715,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2982,(R Z6771 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4285,(R (R Z7683 u24 24) u55 55),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1410 u83 83) u92 92),Z5298,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6030,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6954,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4503,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5420,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R Z6280 u55 55),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z998 28),(R Z4790 u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u44 Z1827 44),Z5569,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3671,(R Z7334 u24 24),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R Z7354 u40 40),(R u1 Z9 1)⟩,⟨(R u28 Z1009 28),(R Z4797 u72 72),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u44 Z1838 44),Z5578,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2742,Z6560,Z2742,Z2742⟩⟩,⟨⟨Z160,(R Z3990 u72 72),(R (R Z7568 u24 24) u83 83),Z160⟩,⟨(R Z1197 u83 83),Z5197,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u109 Z2115 109),Z5723,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2987,(R Z6794 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4302,(R Z7733 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u28 Z1417 28),Z5310,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2315 109),(R Z6052 u83 83),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3199,(R (R Z6967 u55 55) u83 83),Z3199,Z3199⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4518,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),Z5429,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),(R Z6292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R Z7387 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z4819 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),Z5608,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2783 u120 120),(R Z6608 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4029 u72 72),(R (R Z7597 u40 40) u83 83),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5217,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z5780,Z2179,Z2179⟩,⟨(R u63 Z3018 63),(R Z6820 u24 24),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4358,(R Z7763 u55 55),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),Z5338,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z6120 u83 83),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3309,(R (R Z7012 u40 40) u55 55),Z3309,Z3309⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4578,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6392,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3503,(R Z7221 u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R Z7506 u24 24),(R u65 Z64 65)⟩,⟨Z1127,(R Z4842 u72 72),Z1127,Z1127⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨Z2893,(R Z6672 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z270,Z4210,(R Z7625 u83 83),Z270⟩,⟨Z1332,Z5244,Z1332,Z1332⟩,⟨Z2229,Z5956,Z2229,Z2229⟩,⟨Z3054,(R Z6855 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z531,Z4412,(R Z7795 u64 64),Z531⟩,⟨(R u93 Z1498 93),Z5364,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z6180,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,(R Z7083 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z906,Z4668,Z906,Z906⟩,⟨Z1752,Z5515,Z1752,Z1752⟩,⟨(R u113 Z2603 113),(R (R Z6436 u55 55) u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3582,(R Z7269 u40 40),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R Z7540 u40 40),(R u1 Z101 1)⟩,⟨Z1147,(R Z4866 u72 72),Z1147,Z1147⟩,⟨Z1976,Z5691,Z1976,Z1976⟩,⟨Z2962,(R Z6723 u40 40),Z2962,Z2962⟩⟩,⟨⟨(R u39 Z310 39),Z4256,(R (R Z7661 u24 24) u40 40),(R u39 Z310 39)⟩,⟨(R u28 Z1363 28),Z5272,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u44 Z2247 44),(R Z6000 u40 40),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6893 u40 40),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z554,Z4472,Z7835,Z554⟩,⟨(R u93 Z1531 93),Z5397,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6238,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3392,(R Z7129 u40 40),Z3392,Z3392⟩⟩,⟨⟨Z941,(R Z4774 u72 72),Z941,Z941⟩,⟨Z1811,Z5539,Z1811,Z1811⟩,⟨Z2669,(R (R Z6480 u24 24) u55 55),Z2669,Z2669⟩,⟨Z3632,Z7314,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R Z7361 u64 64),(R u65 Z19 65)⟩,⟨Z1034,(R Z4802 u72 72),Z1034,Z1034⟩,⟨Z1850,Z5589,Z1850,Z1850⟩,⟨(R u56 Z2749 56),(R Z6570 u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z165 u12 12),(R Z3998 u72 72),(R (R (R Z7574 u24 24) u55 55) u83 83),(R Z165 u12 12)⟩,⟨Z1228,Z5202,Z1228,Z1228⟩,⟨(R u109 Z2128 109),Z5736,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,Z6803,Z2991,Z2991⟩⟩,⟨⟨Z406,Z4314,(R Z7743 u40 40),Z406⟩,⟨(R u28 Z1424 28),Z5317,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2319 109),(R Z6070 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,(R Z6976 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R Z1604 u127 127),Z5438,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2523 49),(R Z6356 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,(R Z7203 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R (R Z7489 u24 24) u83 83),(R u1 Z36 1)⟩,⟨Z1095,(R Z4824 u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5614,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6616 u40 40) u55 55),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4038 u72 72),(R Z7603 u83 83),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5223,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z5799,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3033,(R Z6826 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z489 76),Z4370,(R Z7770 u40 40),(R u76 Z489 76)⟩,⟨(R u93 Z1486 93),Z5345,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6136,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7024,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4596,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6402 u24 24) u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3524,(R Z7229 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R (R Z7511 u24 24) u64 64),(R u65 Z68 65)⟩,⟨Z1133,(R Z4847 u72 72),Z1133,Z1133⟩,⟨Z1962,Z5660,Z1962,Z1962⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4220,(R (R (R Z7629 u55 55) u64 64) u83 83),(R (R Z295 u72 72) u78 78)⟩,⟨Z1350,Z5252,Z1350,Z1350⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨(R u28 Z3061 28),(R Z6861 u40 40),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z537 u12 12),Z4428,(R Z7805 u40 40),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),Z5371,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z6188 u24 24),Z2469,Z2469⟩,⟨Z3339,(R Z7097 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z921,Z4698,Z921,Z921⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨(R u113 Z2615 113),(R (R Z6448 u64 64) u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,Z7280,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7544 u40 40),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z4874 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),Z5700,(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,⟨Z2970,(R Z6747 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u39 Z320 39),Z4266,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u39 Z320 39)⟩,⟨(R u28 Z1370 28),Z5280,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u44 Z2254 44),Z6012,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6922,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z564,Z4486,(R Z7844 u55 55),Z564⟩,⟨(R u29 Z1554 29),Z5403,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R Z6246 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,Z7143,Z3399,Z3399⟩⟩,⟨⟨Z960,(R Z4779 u72 72),Z960,Z960⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨(R Z2676 u120 120),(R Z6488 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3641,(R Z7322 u83 83),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7367,(R u65 Z23 65)⟩,⟨(R (R Z1039 u83 83) u92 92),(R Z4807 u72 72),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1857,Z5595,Z1857,Z1857⟩,⟨Z2769,Z6582,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z176 76),(R Z4008 u72 72),(R Z7588 u83 83),(R u76 Z176 76)⟩,⟨(R Z1249 u120 120),Z5208,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2149 44),Z5744,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2995,(R Z6809 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R (R Z7747 u40 40) u64 64),(R u65 Z441 65)⟩,⟨(R u28 (R Z1434 u12 12) 28),Z5322,(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z6993 u40 40),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4542,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u80 Z1642 80),Z5444,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2527 49),Z6368,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,Z7209,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R Z7495 u83 83),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),(R Z4831 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,Z5622,Z1924,Z1924⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6626 u40 40) u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z249 14),Z4190,(R (R (R Z7608 u40 40) u55 55) u83 83),(R u14 Z249 14)⟩,⟨(R u28 Z1309 28),Z5229,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2188 u108 108),Z5808,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3045,(R Z6840 u40 40),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z501 76),Z4386,(R Z7774 u40 40),(R u76 Z501 76)⟩,⟨(R u93 Z1490 93),Z5350,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6154 u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7035 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4616,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,Z5476,Z1733,Z1733⟩,⟨Z2575,(R Z6414 u83 83),Z2575,Z2575⟩,⟨Z3536,(R Z7236 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3856,Z7526,Z87⟩,⟨Z1137,(R Z4853 u72 72),Z1137,Z1137⟩,⟨Z1968,Z5667,Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R Z6692 u55 55),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4233,(R Z7643 u24 24),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1354 u92 92),Z5258,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2237 u108 108),(R Z5980 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 (R u28 Z3068 28) 44),(R Z6873 u64 64),(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u76 Z543 76),Z4444,(R Z7810 u40 40),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5377,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2477 80),Z6212,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3355,(R (R Z7103 u55 55) u83 83),Z3355,Z3355⟩⟩,⟨⟨Z926,Z4722,Z926,Z926⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R u56 Z2645 56),(R Z6460 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3596,(R Z7288 u55 55),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,Z7555,(R u65 Z127 65)⟩,⟨(R (R Z1173 u24 24) u55 55),(R Z4889 u72 72),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5711,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2976,(R Z6766 u83 83),Z2976,Z2976⟩⟩,⟨⟨(R Z347 u72 72),Z4277,(R Z7680 u24 24),(R Z347 u72 72)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5293,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6024,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6947 u24 24),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4494,(R (R Z7850 u55 55) u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1564 29),Z5410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R Z6264 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R Z7150 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z992,(R Z4786 u72 72),Z992,Z992⟩,⟨Z1821,Z5554,Z1821,Z1821⟩,⟨(R Z2680 u120 120),Z6536,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3647,(R (R Z7328 u55 55) u83 83),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R Z7376 u40 40) u64 64),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R Z4813 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z5602,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R Z190 u72 72),(R Z4012 u72 72),(R (R Z7593 u55 55) u83 83),(R Z190 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5212,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2156,Z5768,Z2156,Z2156⟩,⟨Z2999,(R (R Z6814 u55 55) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4334,(R Z7758 u64 64),Z455⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5331,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u109 Z2328 109),(R Z6098 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7003,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u80 Z758 80),Z4562,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1654 u92 92),Z5451,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,(R (R Z7215 u24 24) u83 83),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R (R Z7500 u64 64) u83 83),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),(R Z4836 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1948 u40 40),Z5638,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 (R (R (R Z2863 u24 24) u40 40) u55 55) 56),(R Z6660 u55 55),(R u56 (R (R (R Z2863 u24 24) u40 40) u55 55) 56),(R u56 (R (R (R Z2863 u24 24) u40 40) u55 55) 56)⟩⟩,⟨⟨(R u14 Z261 14),Z4198,(R Z7620 u83 83),(R u14 Z261 14)⟩,⟨(R u28 Z1321 28),Z5236,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u44 Z2198 44),Z5841,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3049,(R Z6847 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z524,Z4401,(R Z7786 u64 64),Z524⟩,⟨(R u93 Z1494 93),Z5358,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R Z6168 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z7055 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨Z1737,Z5494,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6428 u83 83),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,(R Z7257 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7533,(R u1 Z91 1)⟩,⟨Z1143,(R Z4859 u72 72),Z1143,Z1143⟩,⟨Z1972,Z5675,Z1972,Z1972⟩,⟨Z2947,(R Z6706 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z306,Z4242,(R (R Z7652 u24 24) u40 40),Z306⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨Z3083,(R (R Z6880 u55 55) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z547 76),Z4452,(R Z7815 u40 40),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5384,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2492 49),Z6224,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,(R Z7112 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z931,(R Z4770 u72 72),Z931,Z931⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨Z2662,(R Z6472 u24 24),Z2662,Z2662⟩,⟨Z3617,(R Z7308 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z147,(R Z3982 u72 72),(R Z7561 u55 55),Z147⟩,⟨Z1184,(R Z4896 u72 72),Z1184,Z1184⟩,⟨(R (R Z2082 u72 72) u120 120),Z5718,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2983,Z6773,Z2983,Z2983⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4286,(R (R (R Z7684 u24 24) u55 55) u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1411 u83 83) u92 92),Z5300,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u61 61),(R Z6958 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4504,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5422,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3428,(R (R Z7169 u55 55) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z999,(R Z4792 u72 72),Z999,Z999⟩,⟨Z1828,Z5570,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6548,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3672,(R (R Z7335 u24 24) u40 40),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z7356,(R u1 Z11 1)⟩,⟨Z1027,(R Z4799 u72 72),Z1027,Z1027⟩,⟨Z1845,Z5579,Z1845,Z1845⟩,⟨Z2743,Z6564,Z2743,Z2743⟩⟩,⟨⟨(R Z162 u12 12),(R Z3992 u72 72),(R (R Z7569 u24 24) u83 83),(R Z162 u12 12)⟩,⟨Z1198,Z5198,Z1198,Z1198⟩,⟨(R u109 Z2116 109),Z5732,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2988,(R Z6798 u40 40),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4306,Z7735,(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u28 Z1418 28),Z5314,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2316 109),(R Z6054 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,(R (R Z6970 u64 64) u83 83),Z3201,Z3201⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4520,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2520 113),(R Z6350 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3455,(R Z7180 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7390,(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R Z4820 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R Z2784 u120 120),(R Z6610 u40 40),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4030 u72 72),(R Z7599 u83 83),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5219,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z5781,Z2180,Z2180⟩,⟨Z3023,(R (R Z6821 u24 24) u40 40),Z3023,Z3023⟩⟩,⟨⟨(R u14 Z478 14),Z4360,(R (R Z7765 u55 55) u64 64),(R u14 Z478 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5340,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6122 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3311 u120 120) u127 127),(R Z7013 u40 40),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4580,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6396,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R (R Z7223 u55 55) u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R (R Z7508 u24 24) u55 55),(R u65 Z65 65)⟩,⟨Z1128,(R Z4843 u72 72),Z1128,Z1128⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R Z6674 u55 55),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,Z4211,(R (R Z7626 u64 64) u83 83),Z283⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2230,Z5960,Z2230,Z2230⟩,⟨(R u44 Z3055 44),(R Z6857 u40 40),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z534 u12 12),Z4414,(R Z7796 u64 64),(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),Z5366,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R Z6182 u83 83),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,Z7085,Z3331,Z3331⟩⟩,⟨⟨Z907,Z4682,Z907,Z907⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨(R u113 Z2604 113),(R Z6440 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,(R Z7270 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R Z7541 u40 40),(R u1 Z102 1)⟩,⟨Z1148,(R Z4869 u72 72),Z1148,Z1148⟩,⟨(R u39 Z1990 39),Z5693,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2965,(R Z6730 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z314,Z4258,(R (R Z7662 u24 24) u40 40),Z314⟩,⟨(R u28 Z1365 28),Z5274,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u44 Z2248 44),Z6006,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6905 u24 24),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z555,Z4474,Z7840,Z555⟩,⟨(R u93 Z1533 93),Z5398,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),Z6240,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3393,(R Z7133 u55 55),Z3393,Z3393⟩⟩,⟨⟨Z945,(R Z4775 u72 72),Z945,Z945⟩,⟨(R Z1812 u103 103),Z5540,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2670,(R Z6482 u24 24),Z2670,Z2670⟩,⟨Z3633,Z7318,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R Z7362 u40 40),(R u65 Z20 65)⟩,⟨(R (R Z1036 u83 83) u92 92),(R Z4803 u72 72),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1851,Z5591,Z1851,Z1851⟩,⟨(R u56 Z2750 56),(R Z6572 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4002 u72 72),(R (R Z7575 u24 24) u83 83),(R Z166 u12 12)⟩,⟨Z1229,Z5203,Z1229,Z1229⟩,⟨Z2133,Z5738,Z2133,Z2133⟩,⟨Z2992,Z6804,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R (R Z7744 u40 40) u55 55),(R u1 Z408 1)⟩,⟨(R u28 Z1426 28),Z5318,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2320 109),(R Z6072 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,(R Z6977 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4534,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7205,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R Z7491 u83 83),(R u1 Z37 1)⟩,⟨Z1101,(R Z4827 u72 72),Z1101,Z1101⟩,⟨(R u109 Z1906 109),Z5615,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6620 u40 40),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u72 72),(R (R Z7604 u64 64) u83 83),(R u65 Z239 65)⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2185 u108 108),Z5800,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3034,(R Z6827 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z495,Z4374,(R Z7771 u40 40),Z495⟩,⟨(R u93 Z1487 93),Z5346,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z6138 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7026 u64 64),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z830,Z4602,Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5466,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6404 u24 24) u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3527,(R (R Z7230 u24 24) u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,Z7522,(R u65 Z69 65)⟩,⟨Z1134,(R Z4849 u72 72),Z1134,Z1134⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨(R u113 Z2927 113),Z6682,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4226,(R Z7630 u83 83),(R Z296 u72 72)⟩,⟨Z1351,Z5253,Z1351,Z1351⟩,⟨Z2234,Z5974,Z2234,Z2234⟩,⟨(R u44 (R u28 Z3062 28) 44),(R (R Z6862 u40 40) u64 64),(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨(R u76 Z539 76),Z4430,(R Z7806 u40 40),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5373,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2470 80),Z6196,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3341,(R Z7098 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z922,Z4700,Z922,Z922⟩,⟨Z1760,Z5523,Z1760,Z1760⟩,⟨(R Z2626 u83 83),(R Z6454 u24 24),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3593,(R Z7282 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R (R Z7545 u40 40) u64 64),(R u65 Z116 65)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z4884 u72 72),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),Z5705,(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,⟨Z2972,Z6759,Z2972,Z2972⟩⟩,⟨⟨Z321,Z4270,(R Z7676 u24 24),Z321⟩,⟨Z1376,Z5282,Z1376,Z1376⟩,⟨(R u44 Z2256 44),(R Z6016 u55 55),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6924 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4488,Z7846,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),Z5405,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z6248 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3401,(R Z7144 u64 64),Z3401,Z3401⟩⟩,⟨⟨Z962,(R Z4781 u72 72),Z962,Z962⟩,⟨(R Z1817 u103 103),Z5549,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u120 120),(R (R Z6490 u24 24) u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3642,(R Z7323 u83 83),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7369 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z1040 u83 83) u92 92),(R Z4808 u72 72),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1860,Z5598,Z1860,Z1860⟩,⟨Z2770,Z6584,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z181 76),(R Z4009 u72 72),(R (R Z7589 u40 40) u83 83),(R u76 Z181 76)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5209,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2150 44),Z5745,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2996,(R (R Z6810 u40 40) u83 83),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z446 65),Z4328,Z7754,(R u65 Z446 65)⟩,⟨(R u28 (R Z1436 u12 12) 28),Z5324,(R u28 (R Z1436 u12 12) 28),(R u28 (R Z1436 u12 12) 28)⟩,⟨(R u109 Z2324 109),(R Z6088 u55 55),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6995,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4546,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1646 80),Z5445,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2528 49),(R Z6370 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,Z7210,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z7496 u83 83),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),(R Z4832 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,Z5633,Z1943,Z1943⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6628 u40 40) u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z255 14),Z4192,(R (R Z7610 u40 40) u83 83),(R u14 Z255 14)⟩,⟨(R u28 Z1310 28),Z5230,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R Z3046 u127 127),Z6842,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z505,Z4394,(R (R Z7775 u40 40) u64 64),Z505⟩,⟨(R u93 Z1491 93),Z5352,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R Z6156 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R Z7040 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4650,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5478,Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R Z6416 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3538,(R (R Z7237 u24 24) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3857,(R Z7527 u55 55),Z88⟩,⟨Z1139,(R Z4854 u72 72),Z1139,Z1139⟩,⟨Z1969,Z5669,Z1969,Z1969⟩,⟨(R u113 Z2939 113),(R Z6696 u55 55),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z300,Z4234,(R (R Z7644 u24 24) u40 40),Z300⟩,⟨(R Z1355 u92 92),Z5259,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2238 u108 108),(R Z5982 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 (R u28 Z3072 28) 44),Z6875,(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨(R u76 Z544 76),Z4446,(R (R Z7811 u40 40) u64 64),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z5379,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2481 80),Z6214,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3357,(R Z7105 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z927,Z4724,Z927,Z927⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨(R u56 Z2646 56),(R (R Z6462 u24 24) u40 40),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3613,Z7290,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R Z7556 u64 64),(R u65 Z129 65)⟩,⟨Z1177,(R Z4891 u72 72),Z1177,Z1177⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5712,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2978,Z6769,Z2978,Z2978⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4278,(R (R Z7681 u24 24) u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1408 u83 83) u92 92),Z5295,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6026 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6949,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4496,(R (R Z7851 u55 55) u64 64),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),Z5415,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6272,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3422,(R (R Z7151 u40 40) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z993,(R Z4787 u72 72),Z993,Z993⟩,⟨Z1822,Z5557,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6538 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,(R (R Z7331 u64 64) u83 83),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7383,(R u65 Z28 65)⟩,⟨Z1065,(R Z4814 u72 72),Z1065,Z1065⟩,⟨Z1867,Z5603,Z1867,Z1867⟩,⟨Z2780,(R Z6598 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z194,(R Z4016 u72 72),(R Z7594 u83 83),Z194⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z2161,Z5772,Z2161,Z2161⟩,⟨(R u63 Z3000 63),(R Z6815 u83 83),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z459,Z4336,Z7760,Z459⟩,⟨(R u29 Z1468 29),Z5333,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z6100 u64 64),Z2329,Z2329⟩,⟨Z3302,(R Z7008 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z759 80),Z4564,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,(R Z7217 u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7502 u24 24),(R u1 Z45 1)⟩,⟨Z1122,(R Z4838 u72 72),Z1122,Z1122⟩,⟨Z1951,Z5644,Z1951,Z1951⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),Z6664,(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z4200,(R Z7621 u83 83),(R u14 Z262 14)⟩,⟨(R u28 Z1322 28),Z5240,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u44 Z2199 44),Z5850,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3050 u127 127),(R Z6848 u40 40),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z525,Z4402,Z7789,Z525⟩,⟨(R u93 Z1495 93),Z5360,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6170,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R Z7056 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z894,Z4662,Z894,Z894⟩,⟨Z1749,Z5500,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6430 u83 83),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,Z7259,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,Z7536,(R u1 Z92 1)⟩,⟨Z1144,(R Z4861 u72 72),Z1144,Z1144⟩,⟨Z1973,Z5677,Z1973,Z1973⟩,⟨Z2953,(R Z6708 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u39 Z307 39),Z4246,(R Z7654 u24 24),(R u39 Z307 39)⟩,⟨(R Z1359 u92 92),Z5265,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2243 44),Z5994,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3089,Z6881,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z548 76),Z4458,(R (R Z7816 u40 40) u64 64),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),Z5385,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),Z6228,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3375,(R (R Z7114 u24 24) u55 55),Z3375,Z3375⟩⟩,⟨⟨Z932,(R Z4771 u72 72),Z932,Z932⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨Z2663,(R Z6474 u24 24),Z2663,Z2663⟩,⟨Z3618,Z7310,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z148,(R Z3984 u72 72),(R (R Z7563 u55 55) u64 64),Z148⟩,⟨Z1194,(R Z4901 u72 72),Z1194,Z1194⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨Z2984,Z6774,Z2984,Z2984⟩⟩,⟨⟨(R Z352 u103 103),Z4288,(R Z7685 u24 24),(R Z352 u103 103)⟩,⟨(R Z1412 u83 83),Z5301,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6036,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3195,(R (R Z6959 u24 24) u83 83),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z688 14),Z4506,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5424,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),Z6286,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3430,(R Z7175 u83 83),Z3430,Z3430⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4793 u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u44 Z1832 44),Z5572,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2731,Z6550,Z2731,Z2731⟩,⟨Z3675,(R Z7337 u24 24),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40730 ok40730)
