import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 7379409281792660979736) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 1008916274136858696) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798631) (lf 8707691955289546227748) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167489035) (lf 864780748853870616) (lf 5167489035) (lf 5167489035)) (node (lf 61026184060967) (lf 9298167903037351002136) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285802504204) (lf 1071934784895041550) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1657385143260479536) (lf 8781713142954398154832) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46732801155093) (lf 918839888039215168) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 783720898397323308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667591) (lf 1044949473161969744) (lf 7986667591) (lf 7986667591)) (lf 1139544861982818492)) (node (node (lf 101715094462613) (lf 94567664304172) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 9298113871936450363438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 8707601870102859120652) (lf 15101305037) (lf 15101305037)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 127555698213028) (lf 6641611576436974796824) (lf 127555698213028) (lf 127555698213028)) (node (lf 15369674957) (lf 8265105231896812109908) (lf 15369674957) (lf 15369674957)) (node (lf 15638241481) (lf 7305703377987562766374) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891648401540) (lf 783713201077731358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384971431) (lf 7895990176750040891422) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 792718756635082774) (lf 44535523106831) (lf 44535523106831)) (lf 7852433461)) (node (node (lf 954862087250813060) (lf 1135017065582231619) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796967) (lf 864785691690139692) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1108015258960576620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304157438144)) (node (node (lf 10551960982613777367054) (lf 864790094165835828) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564827) (lf 963869282075787316) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 8781397854696597929998) (lf 14967038111) (lf 14967038111)) (lf 3522863))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 26941055131661) (lf 9297969744653746339864) (lf 26941055131661) (lf 26941055131661)) (node (lf 126457260597382) (lf 114359611817992) (lf 126457260597382) (lf 126457260597382)) (node (lf 8389500973) (lf 8707755012281399296048) (lf 8389500973) (lf 8389500973))) (node (node (lf 711647915559436422) (lf 1008895937332641822) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524526737) (lf 9297978755151535980574) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448841) (lf 1098968479434702884) (lf 5436448841) (lf 5436448841)) (lf 16577880247)) (node (node (lf 100615985504407) (lf 1135030259721961539) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 9298167914032467279916) (lf 135802102669463) (lf 135802102669463)) (node (lf 794649) (lf 1044917583901540360) (lf 794649) (lf 794649)) (lf 3227913)) (node (node (lf 1297089473536049176) (lf 918839886764146752) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953559221) (lf 8265060179407863906358) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1153018271562596372) (lf 1892581) (lf 1892581)) (lf 3473723))) (node (node (node (lf 9740205143286557491204) (lf 112159850332227) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 7896107267041817853976) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 936825696562053132) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 9003074054247129382960) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 95662746656814) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 8265060166213724373022) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1062946279485440048) (lf 16309215443) (lf 16309215443)) (lf 1007731)) (node (node (lf 1253401) (lf 810734804009386014) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 8265006131814288850990) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1062950674377408520) (lf 1826971) (lf 1826971)) (lf 3391773)) (node (node (lf 15369412773) (lf 1135019265948090444) (lf 15369412773) (lf 15369412773)) (node (lf 12953575583) (lf 7896125303430559924288) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 9076626829067826954262) (lf 16443580645) (lf 16443580645)) (lf 3375437)))) (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 11879637157) (lf 7895918115857467949080) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151800) (lf 9298122893429356281928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 1153030367264423972) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 89620398850072) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 7379472335485979164702) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871693) (lf 698140415546802196) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395719213236274) (lf 8781713156148537688168) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 83418980840614172431630340) (lf 954868685058244672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 9297942734051098345516) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 1098992668690514000) (lf 65426780905495) (lf 65426780905495)) (lf 17248936159)) (node (node (lf 12349284502) (lf 1135001673762045996) (lf 12349284502) (lf 12349284502)) (node (lf 516139) (lf 7896026217641687826484) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 9002803818478277361676) (lf 16980353229) (lf 16980353229)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 783709903281045528) (lf 3154485291) (lf 3154485291)) (node (lf 125358017413252) (lf 129752774959212) (lf 125358017413252) (lf 125358017413252)) (node (lf 15906726091) (lf 9003074048749571244070) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863536647) (lf 819741998096760862) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781505959783715651750) (lf 7379508364282998194206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 1044920335768289302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664461525)) (node (node (lf 47832447000599) (lf 1135019264605519939) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 7527172396562072010796) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167513) (lf 1108016360619688046) (lf 5839167513) (lf 5839167513)) (lf 3219847)) (node (node (lf 999886538786652302) (lf 954862086713409588) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855787295240175770) (lf 8265096207105371308084) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794705) (lf 8781713106670514438158) (lf 794705) (lf 794705)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 8264961083723387158552) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416071) (lf 134150821412872) (lf 5436416071) (lf 5436416071)) (node (lf 139104127639725) (lf 1153030368069730352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460909) (lf 7822284265248361283614) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 891803996086911014) (lf 123709085556937) (lf 123709085556937)) (lf 1112522164304265398)) (node (node (lf 118209782161559) (lf 810731505474502680) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9297969756748374245422) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 936838887815544840) (lf 761931) (lf 761931)) (lf 3457291)) (node (node (lf 1368227) (lf 1008911879311720512) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 9298113876334496874550) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 9002839851673342902292) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 1188989885655097348) (lf 117657408553027) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130303739076749) (lf 7822338305145354944536) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 1098963530625744908) (lf 5302214667) (lf 5302214667)) (node (lf 131407344877742) (lf 1153056756349190192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 1135002771931029550) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 1008893184392675358) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 140749300785200) (lf 1744981) (lf 1744981)) (lf 14020088513050675347516)) (node (node (lf 1677910025) (lf 918821195066474526) (lf 1677910025) (lf 1677910025)) (node (lf 3825639449) (lf 8265042160611307880494) (lf 3825639449) (lf 3825639449)) (node (lf 999920077649821850) (lf 1044949469739221000) (lf 999920077649821850) (lf 999920077649821850)) (lf 3522845)) (node (node (lf 8412526040113556504708) (lf 138548129792078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 1008911876090347584) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 1153051257046138902) (lf 1941733) (lf 1941733)) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 15637815463) (lf 6641602569237720039448) (lf 15637815463) (lf 15637815463)) (node (lf 581699) (lf 8265105227498765598796) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 9002947946860493013028) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 963859940656201752) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957880799342247591950) (lf 7895981169550786134046) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906611405) (lf 891797948303196180) (lf 15906611405) (lf 15906611405)) (node (lf 16577880275) (lf 9076870070726705397868) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 1008911876090232867) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 7822230229749414133804) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1099005862830047336) (lf 135804116164759) (lf 135804116164759)) (lf 140753999085758)) (node (node (lf 1269899) (lf 900815592649981998) (lf 1269899) (lf 1269899)) (node (lf 1007659) (lf 7896071253637961613364) (lf 1007659) (lf 1007659)) (node (lf 6510338079) (lf 8707800028486463782924) (lf 6510338079) (lf 6510338079)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 9297942723055982067736) (lf 11611234443) (lf 11611234443)) (node (lf 47834058006599) (lf 85222083428360) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 8560118009296671146032) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 918823944785068062) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 7896017198347805163550) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1107970730551590934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135041812513980596)) (node (node (lf 47832447049751) (lf 138546787237955) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 7822338316140471222316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839069209) (lf 792714901499052040) (lf 5839069209) (lf 5839069209)) (lf 3416479)) (node (node (lf 253977) (lf 864791193677463606) (lf 253977) (lf 253977)) (node (lf 532541) (lf 7379562420672666271798) (lf 532541) (lf 532541)) (node (lf 123709958095056) (lf 8707538824106122330132) (lf 123709958095056) (lf 123709958095056)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 86871082819614) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 864774696573861912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 698139315498287116) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 9002947953457562779696) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114910844559501) (lf 918828892922937388) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446912544912) (lf 7527172388865490616350) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329734856) (lf 1071947981182058534) (lf 123159329734856) (lf 123159329734856)) (lf 974953)) (node (node (lf 118208171532423) (lf 918817896531591192) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 7896026214343152943150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 936845484885409800) (lf 1007691) (lf 1007691)) (lf 3195149)) (node (node (lf 55528894341157) (lf 954873081829687368) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 7527172407557188288576) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 9076861015148939018260) (lf 1925283) (lf 1925283)) (lf 3506497))) (node (node (node (lf 9597722763) (lf 138548129792067) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 963853888912998424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656552321162) (lf 738675560569667598) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449944145) (lf 8560226107782356140102) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412517) (lf 9298113863140357341214) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416787) (lf 140749837656120) (lf 16443416787) (lf 16443416787)) (lf 141304224719085)) (node (node (lf 1677893641) (lf 1008893187614048286) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 8265060175009817395246) (lf 101717107974297) (lf 101717107974297)) (node (lf 794717) (lf 140753058463752) (lf 794717) (lf 794717)) (lf 3473695)) (node (node (lf 10846928735012479320070) (lf 1008923973939626070) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (node (lf 1876133) (lf 7305703376888051138596) (lf 1876133) (lf 1876133)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 15637880997) (lf 774702704026288152) (lf 15637880997) (lf 15637880997)) (node (lf 13758963845) (lf 1008922871206674510) (lf 13758963845) (lf 13758963845)) (node (lf 1908841) (lf 8781713118765142343716) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 1134990677303123992) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 6715398556030482104350) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139655) (lf 1071941933398343700) (lf 44535523139655) (lf 44535523139655)) (lf 2007157)) (node (node (lf 810731505810817156) (lf 1135012667535679552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 7084369473998944649260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 1071986464089030764) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249050849)) (node (node (lf 761869) (lf 963865987433283630) (lf 761869) (lf 761869)) (node (lf 1548459) (lf 8265042163909842763828) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 9003074034455920082956) (lf 15101321431) (lf 15101321431)) (lf 3408175))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 15771984011) (lf 810731501045317656) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 96767425511432) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 9076626843361478115376) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938927759) (lf 954852741804097566) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477613) (lf 7379517371482252951582) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 891802896575283236) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 87421443301523) (lf 1135023662652096579) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 7896161321232462676012) (lf 101717107957911) (lf 101717107957911)) (node (lf 696393) (lf 1062930883167813640) (lf 696393) (lf 696393)) (lf 3547567)) (node (node (lf 6510092319) (lf 963870385479794742) (lf 6510092319) (lf 6510092319)) (node (lf 8389107765) (lf 7896107283534492270646) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652176) (lf 9002749779680795328532) (lf 140752589652176) (lf 140752589652176)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 98966986424372) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 9298023787849274884120) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 792718755963994124) (lf 7047028745) (lf 7047028745)) (node (lf 1067481769849749676) (lf 8781695110963702595632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256140) (lf 1135001675037114412) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282405043) (lf 9298059819944828796958) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 828759098861748272) (lf 5839167571) (lf 5839167571)) (lf 958521)) (node (node (lf 7896026205551489900690) (lf 1008889889079164952) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 7527136368864564609070) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1098975073886666760) (lf 1810635) (lf 1810635)) (lf 3424531)) (node (node (lf 12148121765) (lf 112159850348620) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 8265042170506912530496) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 7674584207470803320854) (lf 7047258149) (lf 7047258149)) (lf 3227975))) (node (node (node (lf 13624500363) (lf 783715955561054232) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 8265096191712208519192) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 936833944174329870) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7315726385) (lf 9076861042636729712710) (lf 7315726385) (lf 7315726385))) (node (node (lf 3556941843) (lf 864791194952532022) (lf 3556941843) (lf 3556941843)) (node (lf 93089501971846011145191444) (lf 6715398563727063498796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416725) (lf 1071965573368102982) (lf 16443416725) (lf 16443416725)) (lf 1153060609204256988)) (node (node (lf 3825410057) (lf 819749699845537836) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 1008901980485697582) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 140753326931976) (lf 8389369933) (lf 8389369933)) (lf 3244321)) (node (node (lf 11745419399) (lf 6420178589958019465240) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 7822338331533634011208) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 9002803831672416895012) (lf 7047274535) (lf 7047274535)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 7526983234382605828120) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 1135017065582280776) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 1153022670682914852) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020005381) (lf 864774695835664408) (lf 3020005381) (lf 3020005381)) (node (lf 61026184060943) (lf 6641602572536254922782) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432139) (lf 1098963530759962638) (lf 14027432139) (lf 14027432139)) (node (lf 1657385143260282928) (lf 9003074071839315427408) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3556941829) (lf 918839882200670272) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740197) (lf 7822203208151649861676) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 1062963871671484496) (lf 5839052823) (lf 5839052823)) (lf 17249001711)) (node (node (lf 101165338640532) (lf 954857688666898476) (lf 101165338640532) (lf 101165338640532)) (node (lf 499763) (lf 8265105211006091182126) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 9002749775282748817420) (lf 16980386013) (lf 16980386013)) (lf 3162407))) (node (node (node (lf 729663413244969092) (lf 3457393) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 127555698294950) (lf 7084333434206809341976) (lf 127555698294950) (lf 127555698294950)) (node (lf 14295867525) (lf 9298122900026426048596) (lf 14295867525) (lf 14295867525)) (node (lf 128108541542600) (lf 9002803832771928522790) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 810737553727979550) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 8264925058224903012382) (lf 131403384971407) (lf 131403384971407)) (node (lf 61029271347279) (lf 828747553654112278) (lf 61029271347279) (lf 61029271347279)) (lf 68727329169461)) (node (node (lf 1237015) (lf 112155421147203) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 7896071249239915102252) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510272597) (lf 140753327317100) (lf 6510272597) (lf 6510272597)) (lf 3162371)) (node (node (lf 105014031999119) (lf 900818891184865332) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466539) (lf 1008905279020580916) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1153018271159943182) (lf 1826975) (lf 1826975)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 7379517368183718068248) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575462789254) (lf 127553751547912) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315497005) (lf 8781541988576371720240) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 1008893184392585246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953460911) (lf 7379562407478526738462) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 1107975678689460260) (lf 6510223437) (lf 6510223437)) (lf 16577781975)) (node (node (lf 118208171548823) (lf 711652313672171544) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 7084360467899201519662) (lf 100617327796375) (lf 100617327796375)) (node (lf 598041) (lf 1062931982679457800) (lf 598041) (lf 598041)) (lf 3260681)) (node (node (lf 303139) (lf 105562780581952) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 1008906378532208694) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 7674674278363839266836) (lf 1925349) (lf 1925349)) (lf 3506491))) (node (node (node (lf 1188989884648439812) (lf 9664315459) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915728511141) (lf 8265042148516679974936) (lf 103915728511141) (lf 103915728511141)) (node (lf 127557309112518) (lf 1044920335097200652) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449731119) (lf 9076861030542101807152) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 963865983540813870) (lf 3422740499) (lf 3422740499)) (node (lf 16308920467) (lf 9298077834343338311710) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1071953478740197424) (lf 14430134419) (lf 14430134419)) (lf 1007723)) (node (node (lf 1677910037) (lf 819742003264143390) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 9298023799943902789678) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 936857579513495560) (lf 1728715) (lf 1728715)) (lf 3440925)) (node (node (lf 99517413499013) (lf 116557896908878) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 8265060184905422045248) (lf 1581247) (lf 1581247)) (node (lf 1908965) (lf 1153030366324899862) (lf 1908965) (lf 1908965)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 12416508069) (lf 8264852997332330070040) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151792) (lf 9298167929425630068808) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 8560226089090658467876) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 83568118751256) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 7527046288075924013086) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513101) (lf 738675560972320788) (lf 15906513101) (lf 15906513101)) (node (lf 16577896691) (lf 9003074085033454960744) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 954868679756505152) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 1107999867945271376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248936127)) (node (node (lf 12349284500) (lf 810743600102408238) (lf 12349284500) (lf 12349284500)) (node (lf 1007679) (lf 8264961099116549947444) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 1153018271025725452) (lf 1826911) (lf 1826911)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 3154468875) (lf 7822203197156533583896) (lf 3154468875) (lf 3154468875)) (node (lf 125358554284164) (lf 130852286586990) (lf 125358554284164) (lf 125358554284164)) (node (lf 15906726059) (lf 9076861025044543668262) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 864780749256523806) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 7527082316872943042590) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100948774286038799349235726) (lf 1062934734277804054) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664461493)) (node (node (lf 30238650327059) (lf 116553870327875) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 7822320301741961707564) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272585) (lf 140753461534830) (lf 6510272585) (lf 6510272585)) (lf 3227907)) (node (node (lf 999903581552459926) (lf 963869285968166964) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 9076861011850404134926) (lf 141302345490641) (lf 141302345490641)) (lf 3473717))) (node (node (node (lf 2617434119) (lf 89620399390744) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416781) (lf 9297978751853001097240) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 135250333057032) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 8560226095687728234544) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 810742501865848876) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 7896071241543333707806) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 936839992360697894) (lf 114912724066449) (lf 114912724066449)) (lf 7986913385)) (node (node (lf 100615985488019) (lf 819738704729260056) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 7379517380278345973806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 140748494503944) (lf 1007709) (lf 1007709)) (lf 3490059)) (node (node (lf 1400995) (lf 1135012668878323776) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 8265105215404137693238) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1153035863748902932) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 1138699) (lf 123156242235488) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 7896125281440327368728) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772262603) (lf 1107970729880502284) (lf 15772262603) (lf 15772262603)) (node (lf 7449976937) (lf 9003074058645175894072) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 1134993975838097438) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 936849887965347896) (lf 5704933397) (lf 5704933397)) (lf 14020088513050675216444)) (node (node (lf 204823) (lf 86871082909726) (lf 204823) (lf 204823)) (node (lf 4362543129) (lf 9298059828740921819182) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1062963868517138440) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 1368103) (lf 963886878154211412) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 1135012667535769664) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 6494001601647080685604) (lf 15906676901) (lf 15906676901)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 15637880999) (lf 7084324427007554584600) (lf 15637880999) (lf 15637880999)) (node (lf 614467) (lf 9298122895628379537484) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 9076734923155465437220) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 1008895936929988632) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 8264916051025648255006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738445) (lf 936833944576983060) (lf 14832738445) (lf 14832738445)) (node (lf 16577880243) (lf 9076897092324469669996) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 7896017206044386557996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 1108013062084804712) (lf 135804653068487) (lf 135804653068487)) (lf 140753998954686)) (node (node (lf 172045) (lf 918829991159496750) (lf 172045) (lf 172045)) (node (lf 11585104751533025017898) (lf 8265006135112823734324) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6376054863) (lf 8781587004781436207116) (lf 6376054863) (lf 6376054863)) (lf 3506477))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 7084360455804573614104) (lf 15772000427) (lf 15772000427)) (node (lf 98530627489893313900199942) (lf 85222217662472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458493610) (lf 8707691961886615994416) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96216999387275) (lf 918821190502998046) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622125) (lf 8264952079822667284510) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 747687708499165220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135041812513849524)) (node (node (lf 84022336846697872777953286) (lf 963886874261880899) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 7896125292435443646508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712729) (lf 828743699054886920) (lf 712729) (lf 712729)) (lf 3449251)) (node (node (lf 532511) (lf 900819990696493110) (lf 532511) (lf 532511)) (node (lf 8389140541) (lf 7527136373262611120182) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 6493992585651732906004) (lf 140752589668572) (lf 140752589668572)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 94568939913260) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 7822284261949826400280) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 698140415009931276) (lf 7047094345) (lf 7047094345)) (node (lf 139104127393965) (lf 9076734929752535203888) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96766755192972) (lf 94568939372588) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466419) (lf 900806792127774750) (lf 1466419) (lf 1466419)) (node (lf 114912656949392) (lf 1098969578946330662) (lf 114912656949392) (lf 114912656949392)) (lf 974905)) (node (node (lf 118209782210711) (lf 83572548026392) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 1044931877552914440) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3244301)) (node (node (lf 10773132750418740527108) (lf 963880281084444744) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 900825483825446976) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 1153051256911921172) (lf 1990819) (lf 1990819)) (lf 3522881))) (node (node (node (lf 13624254603) (lf 734173610880778264) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1008889885857792024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 747682759824424974) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 8707800060372300988486) (lf 7449944113) (lf 7449944113))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 8265105202209998159902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916693) (lf 936857584546742342) (lf 14295916693) (lf 14295916693)) (lf 141304224719069)) (node (node (lf 204821) (lf 1134993977180651550) (lf 204821) (lf 204821)) (node (lf 12953526455) (lf 9298077843139431333934) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1071986461069115400) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 10847144907794593103878) (lf 1135024763506229334) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592313) (lf 8265105220901695832128) (lf 4362592313) (lf 4362592313)) (node (lf 1892455) (lf 7674638258362913259556) (lf 1892455) (lf 1892455)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 15637881009) (lf 7822194189957278826520) (lf 15637881009) (lf 15637881009)) (node (lf 15369674953) (lf 1008923970718318670) (lf 15369674953) (lf 15369674953)) (node (lf 860261) (lf 9076861023945032040484) (lf 860261) (lf 860261))) (node (node (lf 918813498284261508) (lf 774708756708950046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524477583) (lf 7084333437505344225310) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139599) (lf 1098963531162615828) (lf 44535523139599) (lf 44535523139599)) (lf 7852679253)) (node (node (lf 954846693886673028) (lf 918844280247222339) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1071986461941547116) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050817)) (node (node (lf 1279072875734794252) (lf 1008901983707070510) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1548443) (lf 7896125296833490157620) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 9076861010750892507148) (lf 1843423) (lf 1843423)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 7822230218754297856024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 96765278027784) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693645) (lf 1153022671488221232) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911371) (lf 954849988058832926) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 7822239229252087496734) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436465229) (lf 1044925283906158628) (lf 5436465229) (lf 5436465229)) (lf 7986896951)) (node (node (lf 100615582834835) (lf 1008923970718318659) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704851481) (lf 1071938082556772360) (lf 5704851481) (lf 5704851481)) (lf 3383707)) (node (node (lf 532505) (lf 1008906381753581622) (lf 532505) (lf 532505)) (node (lf 499757) (lf 8265042165009354391606) (lf 499757) (lf 499757)) (node (lf 843877) (lf 1153011674492731412) (lf 843877) (lf 843877)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 100066498052150) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 7527172385566955733016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399367) (lf 828747552983023628) (lf 14027399367) (lf 14027399367)) (node (lf 1135037413930401964) (lf 9076843016143592292400) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114361021636750) (lf 819750800632234030) (lf 114361021636750) (lf 114361021636750)) (node (lf 12148170899) (lf 918821190637289502) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 891809493645049904) (lf 7718215763) (lf 7718215763)) (lf 860217)) (node (node (lf 7896026202252887867526) (lf 1134990678645768216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 864786791201767470) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1107982273275625480) (lf 1810587) (lf 1810587)) (lf 3195157)) (node (node (lf 11611185285) (lf 954875280852942924) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 9298059838636526469184) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 1153011674626949142) (lf 7315693605) (lf 7315693605)) (lf 3260743))) (node (node (node (lf 7453250302387237781643) (lf 783709902542848024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 9298113859841822457880) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386380) (lf 1044920335231418382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315529777) (lf 1153051260267364422) (lf 7315529777) (lf 7315529777))) (node (node (lf 5704425491) (lf 1008906383028650038) (lf 5704425491) (lf 5704425491)) (node (lf 93091568025198314593337380) (lf 7084333445201925619756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 1098987171132375110) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153060609204256956)) (node (node (lf 204809) (lf 864785696119324716) (lf 204809) (lf 204809)) (node (lf 106115288703129) (lf 1135002771931119662) (lf 106115288703129) (lf 106115288703129)) (node (lf 761933) (lf 8707529812508821061644) (lf 761933) (lf 761933)) (lf 3178789)) (node (node (lf 15503581351) (lf 6641539518842936737816) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744825) (lf 9298077857433082495048) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927751) (lf 9076590807967389319204) (lf 7449927751) (lf 7449927751)) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 711652309242986520) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 8265096218100487585864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 7674737337554715590692) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489029) (lf 900809545872900120) (lf 5167489029) (lf 5167489029)) (node (lf 25841409253391) (lf 6715389548831227346974) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 1107970730014720014) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385142991847472) (lf 9076861048134287851600) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5704425477) (lf 105564055650368) (lf 5704425477) (lf 5704425477)) (node (lf 134702591025331) (lf 7895990184446622285868) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986667543) (lf 1062963869524000848) (lf 7986667543) (lf 7986667543)) (lf 17249001695)) (node (node (lf 10268885140) (lf 963864887921655852) (lf 10268885140) (lf 10268885140)) (node (lf 499755) (lf 9298122879135705120814) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 6789194529629104635916) (lf 14832804045) (lf 14832804045)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 127555698294948) (lf 7379481339386699038744) (lf 127555698294948) (lf 127555698294948)) (node (lf 125358554317000) (lf 9298167936022699835476) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449976939) (lf 8707800042780114944038) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 810734798842003486) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 9297942726354516951070) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 891797948437413910) (lf 61028331806735) (lf 61028331806735)) (lf 139104664576213)) (node (node (lf 30238650343447) (lf 954875276826345539) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 8265006130714777223212) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 140753327054956) (lf 5839167561) (lf 5839167561)) (lf 3187075)) (node (node (lf 122606218043535) (lf 918833289694380084) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466523) (lf 1135006070466002996) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1153035863346249742) (lf 1843297) (lf 1843297)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 7527091320773662916632) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200121478) (lf 129752774836232) (lf 126458200121478) (lf 126458200121478)) (node (lf 68726792233005) (lf 9002902917461288992816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908618) (lf 1134996726899245086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702673) (lf 7527136360068471586846) (lf 11879702673) (lf 11879702673)) (node (lf 6510223433) (lf 140748495478820) (lf 6510223433) (lf 6510223433)) (lf 16577781943)) (node (node (lf 100615582834823) (lf 774702708455473176) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418967) (lf 7896017207143898185774) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792315561036808216) (lf 140747554865160) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3293449)) (node (node (lf 319523) (lf 954868683783176256) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 7896161326730020814902) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 8707691946493453205524) (lf 1990885) (lf 1990885)) (lf 3522875))) (node (node (node (lf 9740205143286557491204) (lf 116557896908867) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 9298059816646293913624) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1062934733606715404) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1153051258790969392) (lf 16040943791) (lf 16040943791))) (node (node (lf 10109185075051545919507) (lf 1008901984982138926) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8929043885775664726162) (lf 954849988058923038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 1098975076504469552) (lf 16309182611) (lf 16309182611)) (lf 2072701)) (node (node (lf 13745439023113) (lf 864777999537930270) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 7822320302841473335342) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 1044943972181000200) (lf 1728667) (lf 1728667)) (lf 3473693)) (node (node (lf 125906229502117) (lf 117657408553038) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9298077853035035983936) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 1153035863883120662) (lf 15638241445) (lf 15638241445)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 9297870665461944008728) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231119024) (lf 1008918473160114252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 8707800041680603316260) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 954852741401444376) (lf 112709673787531) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 774706002561171486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432077) (lf 747682760227078164) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 9076861061328427384936) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235091) (lf 963875884313002048) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1062977065811017832) (lf 135804116164807) (lf 135804116164807)) (lf 16577847487)) (node (node (lf 1302683) (lf 819750799357165614) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 9297978767246163886132) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 8707691942095406694412) (lf 6510338135) (lf 6510338135)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 7895990173451506008088) (lf 7181033515) (lf 7181033515)) (node (lf 125358554316932) (lf 85221546491912) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040943819) (lf 1153051258119880742) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879698046982) (lf 864777994370547742) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715651726) (lf 810734799580200990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364581849158054887438) (lf 1071941933532561430) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 139104664330421)) (node (node (lf 47832446984211) (lf 117653516173379) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 8265042159511796252716) (lf 65424633159703) (lf 65424633159703)) (node (lf 794711) (lf 792710503452475400) (lf 794711) (lf 794711)) (lf 3293443)) (node (node (lf 999903581552459918) (lf 1008905282241953844) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 9298122882434240004148) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 1153051256509267982) (lf 141302345474257) (lf 141302345474257)) (lf 3522869))) (node (node (node (lf 4764917767) (lf 83572547936280) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 7379562404179991855128) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 17181138952) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590605) (lf 8707800048277673082928) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059469) (lf 819749701120606252) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 8265006123018195828766) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 1044926383417786406) (lf 123709085556881) (lf 123709085556881)) (lf 974965)) (node (node (lf 118208171532435) (lf 864774701003046936) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 819750794927980590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007711) (lf 792724797103849480) (lf 1007711) (lf 1007711)) (lf 3522827)) (node (node (lf 1466531) (lf 918844284810657864) (lf 1466531) (lf 1466531)) (node (lf 1135012671898681516) (lf 9298122883533751631926) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 8781695095570539806740) (lf 1892515) (lf 1892515)) (lf 3440961))) (node (node (node (lf 1006739467) (lf 123154966773827) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 8265060162915189489688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 140747891376140) (lf 13758980235) (lf 13758980235)) (node (lf 7449976913) (lf 9076861034940148318264) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 7896161313535881281566) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433429) (lf 1062950677531951160) (lf 7852433429) (lf 7852433429)) (lf 14020088513050138345532)) (node (node (lf 31337759301641) (lf 954849992085504030) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 7822338317239982850094) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 1062977062656868360) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 30239724199943) (lf 1008922874427998292) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564847) (lf 7896161332227578953792) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 7674593222366639472676) (lf 2007269) (lf 2007269)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 7379472332187444281368) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 9298167931624653324364) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1153035864822644772) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 1008889885857701912) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 9297933719155262193694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480269) (lf 1044920335634071572) (lf 15906480269) (lf 15906480269)) (node (lf 16309182643) (lf 1153055660864077932) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136316053) (lf 1008911876090257472) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 8264952087519248678956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1108013059937321064) (lf 135804116066455) (lf 135804116066455)) (lf 140753462083774)) (node (node (lf 761877) (lf 95667175931950) (lf 761877) (lf 761877)) (node (lf 1564861) (lf 9298023803242437673012) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 8707908114877520871436) (lf 6376054815) (lf 6376054815)) (lf 3522861))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 7379508360984463310872) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 90170355646472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8781478938181588418608) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 89620801503262) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288719405) (lf 9297969747952281223198) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 792723704772952100) (lf 1712209) (lf 1712209)) (lf 1103514964915290292)) (node (node (lf 84023517438318590189256710) (lf 1008922871206674499) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 8265060173910305767468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510256201) (lf 936830091722391560) (lf 6510256201) (lf 6510256201)) (lf 3482023)) (node (node (lf 794655) (lf 918834389206007862) (lf 794655) (lf 794655)) (node (lf 4094074925) (lf 8265006136212335362102) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 7674584206371291693076) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473719))) (node (node (node (lf 13355835527) (lf 94567664214060) (lf 13355835527) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 7896071238244798824472) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416009) (lf 738675560435449868) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413930598604) (lf 1153035865627951152) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358941237388) (lf 954857689941966892) (lf 114358941237388) (lf 114358941237388)) (node (lf 3691421747) (lf 7822320294045380313118) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734800) (lf 1107976778201088038) (lf 123159329734800) (lf 123159329734800)) (lf 958569)) (node (node (lf 6715326495144419672198) (lf 954846693550620696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 9297978763947629002798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1062946276330831880) (lf 1827037) (lf 1827037)) (lf 3162383)) (node (node (lf 10773348923200854310916) (lf 1008916277358231624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 7822320312737077985344) (lf 4362592287) (lf 4362592287)) (node (lf 1089999768121016482) (lf 1153055654958497812) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3547567))) (node (node (node (lf 11476787339) (lf 711652308504789016) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1134990677303214104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 792718756098211854) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449747505) (lf 8707908146763358076998) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 1008905279020490804) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 9298122870339612098590) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482325) (lf 1044943975603830854) (lf 16443482325) (lf 16443482325)) (lf 141304224653533)) (node (node (lf 31337759285257) (lf 783720902826508332) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 954858784151945262) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369941) (lf 1099008059235991560) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 10847144912192639614982) (lf 1135030261064368224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575921) (lf 9298122889031309770816) (lf 4362575921) (lf 4362575921)) (node (lf 7449944167) (lf 8560081973902582349860) (lf 7449944167) (lf 7449944167)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 101166882275492) (lf 8264916047727113371672) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295834757) (lf 1135024762163740750) (lf 14295834757) (lf 14295834757)) (node (lf 860233) (lf 1153051257985663012) (lf 860233) (lf 860233))) (node (node (lf 918828891648401546) (lf 774706001822973982) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221903) (lf 7379481342685233922078) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784583) (lf 738675561106538518) (lf 52232238784583) (lf 52232238784583)) (lf 8389566549)) (node (node (lf 954862087250813074) (lf 109956397858883) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424645268) (lf 7379562415175108132908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 1099008061853302892) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17248821441)) (node (node (lf 1302559) (lf 1135002773273673774) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 8265060178308352278580) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1153051256375050252) (lf 15101321375) (lf 15101321375)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 126458200129735) (lf 101165472088072) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315693613) (lf 7674737344151785357360) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911367) (lf 963859941058854942) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 7896026205547059920926) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 1062939682415673380) (lf 5436465225) (lf 5436465225)) (lf 7986667575)) (node (node (lf 118207768879251) (lf 1135024762163740739) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 8265105209906579554348) (lf 101717107859607) (lf 101717107859607)) (node (lf 696345) (lf 1098959680723648520) (lf 696345) (lf 696345)) (lf 3178761)) (node (node (lf 794649) (lf 1135007171320184886) (lf 794649) (lf 794649)) (node (lf 8389107757) (lf 9298059833138968330294) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 8707655917696434176020) (lf 843843) (lf 843843)) (lf 3391803))) (node (node (node (lf 891803995751956615) (lf 105564056191040) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 97318390292645) (lf 900803493592891416) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 891797947766325260) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 1153049059767681072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114361021636748) (lf 864786796906020910) (lf 114361021636748) (lf 114361021636748)) (node (lf 16308936883) (lf 7822338308443889827870) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 936845489918836784) (lf 14430150867) (lf 14430150867)) (lf 1693418338862825528)) (node (node (lf 7896026205551489900678) (lf 774706006990356510) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 7822284274044454305838) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 140749299908616) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 15369347237) (lf 963882480107700300) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 918839882334961728) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1153018271696814102) (lf 7852564517) (lf 7852564517)) (lf 3293511))) (node (node (node (lf 1155085) (lf 810737553325326360) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 8265105198911463276568) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 1062934733740933134) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047094321) (lf 8707908152260916215888) (lf 7047094321) (lf 7047094321))) (node (node (lf 3556974613) (lf 1008906378532118582) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025198314593337364) (lf 7379481350381815316524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1107994370387132486) (lf 1761367) (lf 1761367)) (lf 1153060609204125884)) (node (node (lf 466969) (lf 900814493138354220) (lf 466969) (lf 466969)) (node (lf 12416622745) (lf 7896161322331974303790) (lf 12416622745) (lf 12416622745)) (node (lf 1024093) (lf 6789140486433576091660) (lf 1024093) (lf 1024093)) (lf 3195173)) (node (node (lf 12282290311) (lf 6715326495137909162008) (lf 12282290311) (lf 12282290311)) (node (lf 106115557171377) (lf 954873077803106376) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 1153018272636338212) (lf 7449927719) (lf 7449927719)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 7822131139562495524888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545776) (lf 8265105225299742343240) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 8707755005684329529380) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167751181) (lf 918817891968114712) (lf 5167751181) (lf 5167751181)) (node (lf 61026049810471) (lf 7084324430306089467934) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980237) (lf 140747891392526) (lf 13758980237) (lf 13758980237)) (node (lf 1657384043480219696) (lf 1153051260938453072) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5704687637) (lf 105558351306816) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573477) (lf 8264925065921484406828) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 1071971070926241872) (lf 47834326425623) (lf 47834326425623)) (lf 17249001663)) (node (node (lf 101165338640532) (lf 1008900884195442732) (lf 101165338640532) (lf 101165338640532)) (node (lf 516147) (lf 9298167915131978907694) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 7305703363693911605260) (lf 16980353237) (lf 16980353237)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7527055291976643887128) (lf 1400875) (lf 1400875)) (node (lf 116561924391044) (lf 9298167937122211463254) (lf 116561924391044) (lf 116561924391044)) (node (lf 16040960235) (lf 8781713119864653971494) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863536651) (lf 819744752982736926) (lf 43433863536651) (lf 43433863536651)) (node (lf 7010555477762724118670) (lf 7084360459103108497438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 936833944711200790) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576181)) (node (node (lf 47830836387863) (lf 1008918473160097859) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 9298023798844391161900) (lf 65424767508519) (lf 65424767508519)) (node (lf 712789) (lf 1099009161364930670) (lf 712789) (lf 712789)) (lf 3195139)) (node (node (lf 855771350710796430) (lf 98965710815284) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 7896161325630509187124) (lf 1400987) (lf 1400987)) (node (lf 6510321745) (lf 1153049057485979662) (lf 6510321745) (lf 6510321745)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 819738700300075032) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 130852286480392) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 9076689893756261417008) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206245908614) (lf 1134993975838007326) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783057) (lf 864777995108745246) (lf 106114751783057) (lf 106114751783057)) (node (lf 12396644407632502292552) (lf 792724804284579878) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16577650871)) (node (node (lf 118207768879239) (lf 783709907710230552) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 8264952088618760306734) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 792723697592205320) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 1351843) (lf 963875883037933632) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 8265096208204882935862) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 8781478922788425629716) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 1188989885655097350) (lf 117658684096598) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103915460010125) (lf 918817892102406168) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1071941932861472780) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 1153055656837546032) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1008901980485607470) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 963857187447881758) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 1107982275759226928) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 14020088513050675347548)) (node (node (lf 31337759301653) (lf 900806796556959774) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 7896107279136445759534) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1062958370958917640) (lf 1663131) (lf 1663131)) (lf 3490077)) (node (node (lf 125905692565637) (lf 123154966773838) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 963875879145553984) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 9076861016248450646038) (lf 16443613413) (lf 16443613413)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 12416589991) (lf 6420241640352802766872) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620096901296) (lf 7896161338824648720460) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 8781587017975575740452) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 954846689523949592) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 7822194193255813709854) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 792718756500865044) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 1153051262549065832) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 963875879145463872) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 810742496161595436) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1071984265065775208) (lf 118211661586583) (lf 118211661586583)) (lf 140753999085790)) (node (node (lf 1269907) (lf 864786795630952494) (lf 1269907) (lf 1269907)) (node (lf 1007667) (lf 7379562419573154644020) (lf 1007667) (lf 1007667)) (node (lf 6510338127) (lf 8707754992490189996044) (lf 6510338127) (lf 6510338127)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 8264925054926368129048) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 85221680726024) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9003083055948826001446) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593105863866925062) (lf 900806791725080606) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 7822230222052832739358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 1098963531296833558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135041812513980628)) (node (node (lf 30238650327047) (lf 123151745400899) (lf 30238650327047) (lf 30238650327047)) (node (lf 93694038668630720082395158) (lf 9298059827641410191404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712777) (lf 675621309442588680) (lf 712777) (lf 712777)) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 1135006071808557108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 9298167918430513791028) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 7674521155976508391444) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 89620802043934) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 7527136356769936703512) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528713) (lf 698136016963354636) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590573) (lf 8781587024572645507120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559503) (lf 864785697394393132) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460881) (lf 9298023791147809767454) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 1062940781927301158) (lf 123709085524113) (lf 123709085524113)) (lf 7986913337)) (node (node (lf 100615985488007) (lf 900803498022076440) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7822239238048180518958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 891809487940616200) (lf 1007699) (lf 1007699)) (lf 3178765)) (node (node (lf 1351717) (lf 109960827093064) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9298167919530025418806) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 9003074038853966594068) (lf 1990891) (lf 1990891)) (lf 3473729))) (node (node (node (lf 9814001136676590682123) (lf 138549405024380) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 8707709976289488486564) (lf 9298077831044803428376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 698140415144149006) (lf 15772246155) (lf 15772246155)) (node (lf 7449976881) (lf 1153051259327840312) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161207443) (lf 918833290969448500) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 8265096195010743402526) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 1098979474550980664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 114852565098911132447113276)) (node (node (lf 1677910025) (lf 963857191340261406) (lf 1677910025) (lf 1677910025)) (node (lf 12416639157) (lf 7896125293534955274286) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 1071984262045827080) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 56628540203047) (lf 1135023663994601556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564831) (lf 8265096213702441074752) (lf 1564831) (lf 1564831)) (node (lf 16443547813) (lf 6789194542823244169252) (lf 16443547813) (lf 16443547813)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 15637815461) (lf 7527046284777389129752) (lf 15637815461) (lf 15637815461)) (node (lf 14295867593) (lf 963886874261880910) (lf 14295867593) (lf 14295867593)) (node (lf 15503777959) (lf 1153049058962374692) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 1134996726496591896) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943849737030778894) (lf 6641611579735509680158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 1062934734143586324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019665060905138) (lf 1153056760375722092) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136283269) (lf 1135012670153392192) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 140753058881640) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 135255903944894)) (node (node (lf 499725) (lf 954858788178526254) (lf 499725) (lf 499725)) (node (lf 1548467) (lf 900818886755680308) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 8781713105571002810380) (lf 6375989279) (lf 6375989279)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 7527082313574408159256) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 91269867290632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 9002839867066505691184) (lf 7315742765) (lf 7315742765))) (node (node (lf 96216999387271) (lf 86866653634590) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 44535523156041) (lf 828752501791981604) (lf 44535523156041) (lf 44535523156041)) (lf 1135041811574325428)) (node (node (lf 84023517546408279848181766) (lf 1135023665269669972) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407757334) (lf 1008900880974069804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794709) (lf 1044916484389896200) (lf 794709) (lf 794709)) (lf 3514795)) (node (node (lf 6509813785) (lf 954863186225037366) (lf 6509813785) (lf 6509813785)) (node (lf 499765) (lf 9298023804341949300790) (lf 499765) (lf 499765)) (node (lf 140752589668560) (lf 8707601874500905631764) (lf 140752589668560) (lf 140752589668560)) (lf 3506487))) (node (node (node (lf 11208417415) (lf 95668451541038) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 8265006119719660945432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 747682759690207244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 8707908134668730171440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936845489248256140) (lf 1008900880973979692) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691405331) (lf 8265042151815214858270) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 140748629696550) (lf 1728595) (lf 1728595)) (lf 7852597305)) (node (node (lf 7895918115861830975622) (lf 963853892805378072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 7379562416274619760686) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1071953475719790600) (lf 1810643) (lf 1810643)) (lf 3244303)) (node (node (lf 10773348927598900822020) (lf 1135017066924834888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 7896107289032050409536) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 6493992586751244533782) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 13624270987) (lf 774708756306296856) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7896161310237346398232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285802504266) (lf 891797947900542990) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315726417) (lf 8781695123058330501190) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677893651) (lf 1135006073083625524) (lf 1677893651) (lf 1677893651)) (node (lf 64324987297813) (lf 9298167906335885885470) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832803989) (lf 1062958374113345606) (lf 14832803989) (lf 14832803989)) (lf 141304224653501)) (node (node (lf 1677893641) (lf 810742500590780460) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 963865983540903982) (lf 12416639129) (lf 12416639129)) (node (lf 761941) (lf 1108015258624950280) (lf 761941) (lf 761941)) (lf 3211553)) (node (node (lf 12282355879) (lf 6346391613663047041048) (lf 12282355879) (lf 12282355879)) (node (lf 4362543153) (lf 9298167925027583557696) (lf 4362543153) (lf 4362543153)) (node (lf 7047274567) (lf 8781442902787499622436) (lf 7047274567) (lf 7047274567)) (lf 3244369)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 127555161342116) (lf 9297933715856727310360) (lf 127555161342116) (lf 127555161342116)) (node (lf 15369576581) (lf 1135030259721961550) (lf 15369576581) (lf 15369576581)) (node (lf 15638257865) (lf 1153055656032239652) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 783715955963707422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 7822203200455068467230) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 747682760361295894) (lf 61028331806791) (lf 61028331806791)) (lf 8389566517)) (node (node (lf 954862087049461892) (lf 963880277192015939) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 7527136367765052981292) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1108015261108060268) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224555201)) (node (node (lf 2080563215) (lf 819754097892048948) (lf 2080563215) (lf 2080563215)) (node (lf 1564843) (lf 9298077846437966217268) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 7674584203072756809742) (lf 1827031) (lf 1827031)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 8264952076524132401176) (lf 26941055131685) (lf 26941055131685)) (node (lf 117661167575174) (lf 108862053597192) (lf 117661167575174) (lf 117661167575174)) (node (lf 8389501005) (lf 8560181059691454447664) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 1008893184392323102) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783085) (lf 8264961087021922041886) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223439) (lf 1071946881670430756) (lf 6510223439) (lf 6510223439)) (lf 16577880279)) (node (node (lf 87421443301511) (lf 1135030262339436640) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 9298122878036193493036) (lf 135802102669479) (lf 135802102669479)) (node (lf 794697) (lf 936831191234035720) (lf 794697) (lf 794697)) (lf 3211529)) (node (node (lf 794689) (lf 900825488254632000) (lf 794689) (lf 794689)) (node (lf 1024061) (lf 7896125297933001785398) (lf 1024061) (lf 1024061)) (node (lf 106994141370981130044981282) (lf 9002803822876323872788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440955))) (node (node (node (lf 1188963496369373188) (lf 105562780491840) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577771) (lf 7822320290746845429784) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 936833944040112140) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413527748780) (lf 8781713125362212110384) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1204243) (lf 918829986596020270) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 7896125284738862252062) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1044931880975925296) (lf 14295916691) (lf 14295916691)) (lf 1024123)) (node (node (lf 7896026205551422750854) (lf 783713206245113886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 7896071250339426730030) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 936849882931986440) (lf 1827019) (lf 1827019)) (lf 3375389)) (node (node (lf 12148056197) (lf 1008918476381487180) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 7822338327135587500096) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 7674674279463350894614) (lf 15906709733) (lf 15906709733)) (lf 3342663))) (node (node (node (lf 3020005387) (lf 819744752580083736) (lf 3020005387) (lf 3020005387)) (node (lf 26941189316623) (lf 9298122867041077215256) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 1071941932995690510) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657385143260479568) (lf 8781695128555888640080) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5704458261) (lf 900825483422752832) (lf 5704458261) (lf 5704458261)) (node (lf 93091568025196665124454420) (lf 7527055302971760164908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151175) (lf 140750777180230) (lf 5839151175) (lf 5839151175)) (lf 1153060608667254972)) (node (node (lf 3825410057) (lf 918828891647868972) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 8265096203806836424750) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 7305649320498383061004) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 15503646887) (lf 7084261376612771282968) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728441) (lf 963880277192065096) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 7674674287159932289060) (lf 7986798663) (lf 7986798663)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f6e009800f02a93f662fc804b03e90c7602a844086330c741cb83189faf15fc7eac5990b613f4e0a185a10a353f4626486b29f9f1184585c5e30c4505760ae8b95077a2c2a0aec3b3075a0ebc58b415982ba00640ac46b781ce0462359c57f0b61197e35b85c50d65196e32f85c30cb53f361ca87190e293f2e4218791904a1e423cac7d50f293f2611482929f8f17c40f44fc589e615a241ec293107a20fc3cc4fc380e202627e0c68b0d613efe34585ed0d613ef67d98fba840f0f9c1f582069f77166c2d84e4f87ca0d2a0eac1c3005a093c0ea4e4d9c9a393c3358e4a9f170e4c7c5883a9dd3063477485689f7307247dbc615040d3ed638e85b69f6715fc2c0842c8b730b241e183e3081516de2dc85550b6d1f161c987d50f891ece41987b29f6316742d84faf80e2026a728c1910135030603880c09c7339447254e319c7238c27d6c1cb0462008a7d5c7030d2d3ea67d18fa79f1e019a7c9c0451f253dbe7518f6e864f0c9c0fa4fa58c063e8e20884349f43104402784369f3f0e6c1d3826c9f3b072430885d49f3707d47ccc0c70e793e5e7cb89af0d3a26a27cbc69f0d4227ba7cac0630efb1df441c873e8f4720b43d14f93882210d47c8c0631f1f1f5c41b873c9d57006400e80c08ff320cc3fc4e538dbe3aaa728ce510d96394a7c6c5d50d2215a25d8c36306d62ec27c5c8490f7520c61e983f88e671ccc4184f8987661ba27c3c8370fad3e160da89f89f07070c0ea4f8192ca06c44a646e98dbe1ba27bfc943036625327bec2a70cd11b9e36f86e69ef7255c4a5813112853de60fc86689eef3ddc619816318613dde0b8816919113dd636f83b90dd13dce30286229ee30dec3904f6f86fe04627b6c669045e0ea2346c68d0ad100be17985d9005e075a7b5c6ad0df93da61f781aa8143168c1f78714813b027400880a09d7f0f9c75f4f678b3e1b1c3894f658d521a942ea4f63877a191437641ab831a06aa7afc3e30b361c74389860d078a160c2a4c6ff0c4e0482240c59b1ebd11ee23d854909013d862bc863f1d553d7e38e8f5d87c61c52207c5890dfd048637e86ff0d16179c2ea411d823a004c090440d881e0e5420647298072109a393c00d0e521c9a7adc62d08e13d3602c8f4c9eb30afc77b4f4d8a2a184c2224e5b8a2a3d32718ce310da6396a71cc6db0da238e27abc3ed0e2d3d562f184249ea717640ea4f5189ba047a7a7c4f109ea15a27a6c3491e5d3d2e34583410d913d2617083a89e8f161424b4f4585b20d327a1c01d02ad3d06073815a9e7f116c2204f3d838e00ec0114f3b89ba15a279cc45d103912462f4849108593cde41c875a9e6b31fc2b44f338be200ec2144f3190721df2797c68b0d913cb622f881d8c12110203dc19100f5201640e88049e57185c1544f2983b6008a793c57d0ae22d02792c01d02bd1dc639a87709e471fac41d4f21840e184430a87169e3f185c2204f1d8392081a78dc0ed02a93c6607381549e2f13242d84f15821a044c0114f138b9e1ac2787c37f1e1d3c461bf83c31e1f0b242024f0d8c2e1112400c1c90c2e081a3a9c82d0ea51ff63c687eb90921faa3d6c68b0d5d1ce639c87ac8fe321243fe47358e6a1fc23c7c83f0f1d1ede2858801102a1eda3f7c7b310661fba785c3c31d491d8e3d488330ec53c260c6819101813c1e34f83b90dd53c1631386569e070b0c77a4f018f5220cc4204eff8e661ecc1994efd845e0aa277dc6070c451cc641e86410e6220843434ef99dbe1904421868310471cd44114edf87763b7a77bc3c308093bce1db8ef29deb0dfc2024ea186f63a82776c1cb039a0ea2752c22f04e5273e2368568902f0f2c32987008e77205c26684c90b561c6438e89cf1d4a26fc39d8eec9d8b1b7c762473b87620d9c4eb89b30dbe15f434f86eb10761cec3d78ed31daa06340d5812302863bc435e89d29de71b7c2be869f0dd53bc61e88ec89ddb13242668ef1099a132477689a29de33bc44eb864112f91d8641f87609de30ec44eb89b312fa1b7c2be83d106c20ae43768eef9dae0fe2776c3c7045e0af40ec8eeb091e09ba775c1d9078e09b20d6c0bd03593ba607781aa8f4f20fc3d34ee785aa0bf2772c42300453b8e75486869dc3190412b4edf8afa19043764edd85b23b6e11783c707513b6636f83670d3e0fe43748ed79d4e1f2a4e7c9cf1d4b3b5c4df45478dbe0ef43208683103e208439d87310fd620f437685471d493b5e76a8ebf1da5273e4e789bf1dab06cc4b349cf831a06ac0d680a3137e273c769c1bb129d273e7688143139d3b461e983d11695273e4d983610246273c4eb899113a6198c1d982b71d9f1af4766c3f90f2f1f2439d87970f5e3b2e149838d06653b2616a83329d8f0ddc0c44ec58afa1baa761c37d1d8304540c54ebf831a05040d54ebd8c0a3aee2f086229d7317b42154eb78ef6031e41b8782818b031400b80c6902f1334264871d1d6d1f4e39c87d28f431ce43d047258e4a205c2df4eb7937e06cc1f789668f3b20943ce4eb58526207c759c8490f2d3ac607380229d5f06340d64ead89ba13ea755c6830dda3aa64108ea7907e20f23b5c8490ed51dce40a87729d4b15242574ea386f23a861e084049d3f0f1c13747678712095a39bc7370ecd3a762e785c9031a06ac0a181410d913a6e15b86630d093a6631983a70ad1) (ReplayFast.packedGroup 6 0x1b7c78346eb8dbe1baa219c41108651bb636f86ec80df1f5403747b98faa1ee23bac7d50ee91da63ea87688f7f20543df4749902a1d223f3c8150fe51f1e40a87e68e5f1f1c39747478f8e1d1a396c8130e591f7640987dc8e57209439547e5904a1f92072c83301c91ea641987a88d1320fc34447bd907e1ef23a5c83f0e951f8e41f87e28f8321243e047af90921eba3fbc82d0fed1de641687788ea320e43a84723906e1c8a344c82b0d1116fe40d85be900f20642df45539022154a3e1c80d0aa51f0640385528f7f203c2a947bd9012154a1c9c7c307251d663df83928e9b1f041c9474b8f7a0e4a072c75901c901be3a6806e8e931d2c037472b8e9201ba006c72b00191c8e391800c8e5b1cb4006472f8e5e00327b3c5cf0cad3d66301804f1dbb12847d14ec58c1e10f270ac0492069384e02790029c23113c80c42078392081a707c1c71f8d07562ed81d49c1b013c7d24e058b363f326ffc3df1eb103ce0c780f28477072c11d41e9838e07a2172c1cd05c906a60c681a8835f06340d741a7831a069a6f9c3bf1d89110e309844284bf072c12f4ded87d23d9a400c05b1001205e2c488169bb312342144db587460e7c1a64d9f89ba145a13bc139004509c6138839904ed352630784408faf189c32a478b8bd2406a3adc3e51db91d163e3878a886b183431385d4800b352400284591a921f5c6f680430e8a37fc21a8d49000a1b4436a8e131c22385428a8dd90eb6414a3ebcdf31bfd1d6e0b7800500523fb4070873f10721c0c3ad8e0f0fae19ac70647d78bda402437884e91f7e0b9c08447459bfe10d427e8d49000a381420885f7008a10dc3eb88370e7a1b547088fed1b6a001436890411c2510d66ff8d49000a1b4436a8e131c2238548278ded038a17e402190511bb20d0479787030c26383c7028ff90822367c0288f411b6a3fb43a387450f8e204c3ef8789086a198c0f95051800a1b4470986d51c22413c6f6804320a23fb4829d0411b694146002904f1bda17e43a387450f8e204c3ef87891fb20c7c79786131c0a409e2089026a09f185419f8f2ea09b1a342b4903981de139a7e2c05b1e1913de27b8fc483eb07140fa425f8c56097a6f9d039041e37ca825c3c907513fe60e2903505163fe2824c60d20153ede02b81c906923eda823c5e7201140f601c8022a073001481c903c9bff37fc002503d8da2384a7f6c029207937fe36d8dfe901707147f647ff8aa61ffc419880aa08b17e47ff504380aa1112820c68b202717b48095039a072001281fc6290ad140f60b88064a0771bc432a50399c2a1c0c3398e0e8a273e6402f42998a260a62705c4470881110e02c85150885001600285e31c15001681c8e0b0c123fdc00250399c0a00142278d488eab20dc3aa4ffd803a03227fbc4470c453fbe2cd85b49f4f182c31147bb90921eec1c940059c160014286c6090a1900167058fef1ffa352481c8ded1c0a180c7fb8fa7000a40ea3c1c62f0cd100160288d9f007a3ffc3c188370e7a0014031503b843637ca7ffc1c51ffd3e9e6a48dd902d240e46ec8e051bda180c6a4803d0a0610447d34ff782c238146a48ffd007a40ec02881811b3e36d401480610e8e1f1c3ef8ff51fed40ee70290391bda180c6a48411007a376428184370fae20dc39e8161000140e61098ffca057140c8154ffd9ffa38127fbd0351fee384a81bc5df00d140d62fd84a71f4540ce2e78668a05710448154ffd9a923ff46ff502b8c0640ac818c325200540be1f18ea29fdf3fbc6a4502d8c0e3cba815c007086d1f6605787570fb140a62e18668a04f140c21b475d906e1d7280dc03520350c9e0e28326a04b1a4c1d450238b9a008a810c2790185407e208832d1fc6400c003c0070fb940762ef803508ba406e24a8428a01b124c24385688a1b178c80642998a1a15a212fc29904be01d411d5019808a3fd280bc68f075140560bd8000a02713e418786b4a02301c406580c2a01f007404f4fef9c163ce47f743278c020c9a034c6270cb1019e1f683a88003019c0008068a01b1174311500b8c4e19a27a0c1811e813fbe7f78e0aa00f01f406e4fef9c0a01147fe8dff042637b40e28603201607cc7f78e150e06401a805c04508221e2c3c187c7106e1f7c39e84370a66019a28fc51f0ca9402634586f10d5d401e707821b050237ca802c1c50c020cb40fa5003838a180c0fa500187de168c3894f9b838a05b41928f9b00cd3ffe13f81f29ffb0114208817f0da61b640338e151c2638443a387450c0e1a2c3e388130fbe1e247fe8ded1ffe0d246ec8503086e17ec3818e0e9fff1044364870309fa383c2fd84369ffb10440e2860303ea10dc18f84fd0d913e9e7d384369ff709e40644fef9c0a01147098ff50fae20dc39e8fee9ff31f7400381f29fef383c3818e149feb10442ff8501086d3fce1f78ff18b4606aa7efc6c90c1a1202003c8130f11001602b8ded00b2381430180511b3e000c0008005000e09fc7ef81f3033a1e2c3e387df086e13f428081590682384a7f7c17b00cd3fb614081f28a3f173c357451d8a3a157428f4f1f80b63c7a7f5c4dd0a353fa634585ed0ba93f9e0b480649fcb0cb47ec4fe38bfe142421b435390261d121a8c351073a0d4a017c1c3005d3f660e28fd89fc30f8c7504fdf838a09fc0f980ad1fbb1e1c3abc82d0ead)) (q (ReplayFast.packedGroup 6 0x36ac74880af1d1a43348424135a10e374401981c7219241e473c80af1d1a35dc03880550046037c83480c1033a428c78680650e7a031c3ae90cb09fa053409a8de69e1b35dc02080431bce38ac0a68f0ca0d33a4405790691d19421e74880af1d1a421c6d590d120d3033483450d19aee00cc83c8e79038e421c6d5805500e2008c0738de700824324031873d0eba031c06f80af1d1a030406190cb033a09e427e81351ebe05b471590cf841639b2865c0550186111413c86172195421e84390cf1cc5421e74880af210d433e6bb803f2192018c866cd77007e02bc7468e910e7a031c1048e2b05163d7a864d0791cf202bc7468e911aee00ac70d85f120d2116c85d50799d2202bc74685f51aee41e48668f93004a4322866c4a7093e36ac0668e84a0f300d483c50cb9ebe38aa83ccd771d2202bc74685f520f236ac2538f931d2202bc74690c9a19241a283cd0791d0a12347d750c9815e3a346bb802b0052386c6e885f1091a10b4863c4f920d541e674880af20f1144e2f18461217502be6bb80af1cf2113c28950b9842639b2289ce91015e39e42fd8d77008a144c73185e3217238ac140906303e63a143c4846106a642ec862c063004e366a85cce91015e39e42fd8d77008a144c1068e1b218a00ac85c8e84a18b178c23090bb1b36398c6bb8e1b0056018c39f8f31048e42540e985dd04263a4c73682f31ba2430e01c8eb8a17700d46ec508988fa1f943e1480b841a386a3abc4551aed1d3e2fe880a815f144c7318e91015e42943ab40af8a26398c7488d771b5602bc736874f018e42ec1098e2a8e9f02bc73690af1aee144c731803f0e7a1d3c031805f2112366c03690c321463742861d0891b36111c85785e3007208642148e1b08e6091c0445089888e35dc8518dd10062115484450af9aee00ac10c8e1a815f35dc2898e631d2202bc6cd90af004a00ac70d85e502fe430c39e8001088e11546ec8e84a18735dc0638f872176430c7158e7900b63ce2857c0af1b3635dc2898e631d2200fc858873f0e7a3cc40638f87217638ac30590c31cf242bc1068e1b1d7642cc74950c3a13a385285dc5fd103542ce17a90c2a15f144c7318e9108be1d5e33a8e84815f35dc2898e631d220a0c01f802700da42c439e8755015e12942538757215e3a12858cd7702fe017a3abcd770a26398c01f8e91094e1d5c73c8de7103a05b402d805f1c561cf42fe80c710351d5e25390bf1cf1144e7488d772162144c6cd8027043608447368e2b0bfa42cc22390bb1b5601b414581f30f0e1e243ab8353015e017c253816d1cf2379c85fc059103942ee6bb90bb1cf2429422a8e84a177113c6bb50b39d220844715821b1cda35dc2898d9b004e42c48598e85215236ac0678e910bfa35dc0318f9b0e7a379c06381f304f203140d281a30e2d429630490a4a15317f401390a8a1673a441088e2b0bfa35dc2898d9b004e42fc85590bb2165430e2ee81d6a18305ec03250bf888e35dc2898d9b1d22117473c90bd8bf642ee01390b9893e3e4a85bc46b0c6542d616c834ea16739e46d58609063942c66bb8043042238aa857c45f1cf1144e10d8e6d215a3a441088e2b0bfa35dc02182171c36086c736851303e6012c13c828b1bce42bc6d545139aee00ac289509d806a4272857c051202142b60bc8d768e8b09e43a250ab8bfa010c854c28b214f018c7cc81f2a14b117c18e50a382ee35da850cd7708963f3c742509f88ba10a284cc5fb008a009c24f90991f4542766bb84470896422284dc1691aed42667c78060a12f0f747515095805a091c7c1404b80960c940fa50938aaa146a848c3c71d49423e08a8eaca11b04f4079508b8aba16c2844ce850bc63762843c6731d1942163398e62a0eb19cc83a50838a06112421b50818326374283fc67d1d0941f61e1840520f70e7c139400d8ea6003283cc6711d1941de2018e96a0eb3524748507384223a32838c29d018541be14e9010a0db1b6c736506b8daa3a4a834c6711d09419e39f873d1e62031c0eb8f8303e607d41da82ef04520f5c3a587b1066541960218fec87f71c841fd8716a0c7180c0278281093e1d12810c603009e031c81081f2a04f0a943088f1c826703840b38132809b0134813506186ea101282fc3dd080d1f663c8874c8093012470a82830fb1417616c8312a0b708dc2ea505989f210b282bc5c90ca94156302900aa0a71b546fc505187d20ea2822c5830df10ce619c815aa06b183c2224ef9808e3be2818c7031bed40ae1f7901f8b463aba80dc6271fd114162828dfaa0330e541aa50098bc610a2801c27f1dbd3fe65bb813116993f8e2d181a89fbb157c2d84fcd8eea154a75cc4f91d713f1e236807a9f4b32e42b44f6380e6121c7ad4f61808e41127afc5f903e53d4e0038e129e43177c31147458e8a3832783c5e908513be67ac860304fe1d12778c59d1d5d3b8638e840c9dbf02bc7ee81f28e8b1f7c3a281f29093295c0d98a0a814b0294393483f8dbe3d8241cc6df1df120de2fd8ff89067013c815482d83923c82415c3bd1dc1209601f90449037010c7ff4819809e407a40ac4111fc5204e02790309023070c7a9480f8dbe3d8a406cf5f09011bbe36f86ee83a7070c0e941d78386075a404c3591de107c60e281f0886f104421b41f3838a07ca0d6c3eb03591fce36f8ede8fab) (ReplayFast.packedGroup 6 0x14c715821f05621e0c80a80648f071764015873f0e7a3cc4063881103ae3d7c1da82290f05405600580512136379a126cd771d1a0cec73c8451008a00ac80a8d9b20ca41ac7158f95049941ae6bb804508a2419483c8e62a0cb00ac7ca90caa02b073c746800b015e01c48378e63043e0a940618e0b819a41fa19dc1cf001602bc3078055088a382c6cd807120de089410f9027054a405419d80c90b4206aa80ad027054a054c0644eb9a18235da705ce8d015e183c00580551c1635dc01581cf1d720ac48658225043e1e048138353067a018c0208de69d7302bc307800b00aa382c6bb802b1cc63ae43c08353000242b4736820f1c563f3602180629d7302bc0058e631d1a183c02a8e0b210e09367468d7700562044121824d0bb2075c057800b0146198469080430f0636ae3c4835300c51e0e2fc80431ebe07d416a83d70eaf0a4c3ce874c892705ec0e081a103323f32243c59b0e250d1e02a8d48814b176401585f9007e1cfc39e8f31018e20440eb88251ebe07d416a83b5050a0a24025c7bb0f1a095a005c0a51b36012c74685131d0a1d5c00582d7a02a35da005c00b00963a32005c73d1f0e02946cd800b1c5636ac05785e30a263a143ab8f59068e39e2025c0a51b36012c01c80af1a3e1b6c36a8e6d1d26121c74b40a5809600e40528e8d05ae3ae483542d7801638ac6bb80a51d1a17e46d5844721a21cf4063803f03e609e402580af0db639b436a8e93202604ce2e59032814b36ac6bb8027001638ac0528e790c06113c09984611d0a12847c94133809635dc0528e79089e002c71586030822178c6d5806d004e00e407a81c5007e3484214847321a21cfc39e87510e4e031c7c3808903e6384c026843707760a1414482d709fe03943ac40a58bc6012c05786050072117421584f3014a157c40e843d00b2146a052c04b0bc600e422e842b015e181468f84f70b3e10f2025c00b1c5635dc6d5803f1ba200a43c18e6d02ea017c0258de7014a180c2fc8e791d1a016479c40a59ba2002c7158d77005236ac3c18e6d007e05d402f873d018e3ffc73190771d1a085c70d85e3015e181439e8f8720ca124a025c73d0eba031c39f81c500960c9407085bd03e2029409950778f0641b2832c73f1e6202bc0178e8d202318147e7480b85e6074a3c1cd771ba200a43c18e8d1016398c0058e2b08b2419439f8f311b5600fc39e80c70bf207d418f83571a42404410a8e1b0bb2075c83382e7024606141c050118f063a3440590771cc53b762f890c89017002c7158d77005236ac01f8f610f120d4c0bb805e8f07428c6bb80291b5600fc02f800b1c5635dc10c8e1b005236ac01f873d018e086c7318fff0866180c7498e790bc202bc1a3c45d1ee5002e0058e8d068e42e2219c5dd05ee017c3be81d6868f002c7468d771b56404473180af0c22202c70d83471bce05b421943479aee05e40058e8d1aee4044731880b1c3600ac6d5803f21621cfc79890b31d2617841a380af0c221e0c17382f31ba2039c3118edd1b3609c4123894508c2035a869c5a11d5d202e005820d1d190d1e0058e8d1b56404473180af0c2205841a38de7042639b440584339aee178c01f802b0f060bcc85882f51ba21cf474984f900723e1c215844708ba118473c8e850a061284219500fa01e047a1a3c16100163a346bb8dab2022398c0578611007e015c1098e6d068e3c7410682791c3600ac02f873f0e823cc43d190b31d261e0c17382f31ba2039c1fb82bb048e3b746cd50cf875241d634782e49dbb00c4748c4f9023d1e0e6bb802b007e017c39f8f3121663a4c2f0873d1f0e075c0e985bb048e366c28984939d0a188c6bb803f088e117476e8e78868f002c74681611b5602bc3088347101635dc01f802b00be1cfc39e8f311f0e075c2dd85d70c46117423084471d2239e21a3c343068e02bc3088d1f09260ea41508782892704ec1cc82e700163a341098e6d00ae07242f1820d1c360bd41798e931ba200e427c849300463f1c21644938062047a005c00b1cf240442498e628d1b00d4213449380b601aa243c5ed202613e4216848709261c24346406ba0ea19f422d8e84801735dc22885f71b5600fc8088e63219e1cf47c3804d1bce015c7d184a11d0a10dc27e87550e7e3cc420880af0c221b6c736820b067a386c78e81c3005620448658279047a366c01a848d00d6037c00580ad033a057a035c72700d6027a867cd7700c60004015817f219e386a865c5d9212943162f8803b085941ce1ee8ea09eb701cc7ad50698c5e08ea808d07920e53a4676e8e84826b173c2e186b4815f02bc7468e910ce6398c8438d771d22010c80881351b3642a46d580af1d1a432c70d85d90ce23a1406780271d2e431439f873d1e62031c40881d7047a41a2868c027007e018a862d0111aee04d486250cd804e018a865c0af1d1a3a443398e630db6085473650c9807610aa842c73d1f0e0132808cd77015e11647464f0d890615a209ac0af1d1a35dc22c80af1d1a3a448428d77026a00fc6d580431c5600f414d9010826b3c340578e8d026a386c2ec90c91d2235dc032873f0e7a3cc4063881103ae08f433986711cc63a1474b80d120d2421e7159079841e41b2834ce91015e3a342fa8f5f03ea09e41ae82d1080639b2786c17b1aed04d68648d77026a36ac01f8063026a))) (q (q (ReplayFast.packedGroup 6 0x17a421551018f7e2112777c6bd10111fee77786ea8e730bf439c87faa1ff0b5487ec6a3219d43ee31f90f987f23b5c37650ef8b0643ba87bc6ed08ef1d2423b50f5899a43ce04a80dca1e3119c23b506ba1e21a6434e857d077e1bb45ea811509f615742d884cd20d543c62bf858317aa1a745ed50ef8b361c642d950ed97a6210c3f2857d0b3616c425a84cd17a2119c875c63f08ed43a616a90cf8772433a3b7c3d90b2a04c435e81a106661ecc3b74f51801e00642cc85191ea20612873c5ed0851439625a8fbaa1c712ec74d50e18e3216da86fc4cd17a1437626f80f2a1b702dc15350d9a1820764112821d0c163aea86bc5970156068284ecf0f213943561648e96a19f0bf43d488410dd53c3e1e183e31e1d1b9e77186e6a19306d44ea50c783b24304378826ea183076418a50b989ba1462858c1b5177542be23384ae9fbb3f7424b50ad822a0c5a851c0530045428626985b6a13b06c484e82cd129d42760d89087213706d4531508787863a5a840c09504e541fe2ba87d4a0ef41dc83cc1bb0366280283bca4d03622b0a837c59d1d7d41b60da81b317b141ae31f8bd0a09718fc56850338c821fcc7e58252a0430f147364de787d6379a80ac61308793ff61e182cd1d2d3f9e16a83b90d3e1f5407e8fdf9e020bf2318c27300f218c42384f9586363d8e1d1826e9d730e7c1374eb180fa066a74bc3e30e3a102a749c5750d3a1baa746c69d1be53a167ef860d206539e61f184088e9b021c3a64e6d858e0f7c2054e6385aa1eea715c5990b651d3670d874d08f5386e1da8573010e3836083819a9bcf02e47784dd18afe16ca6cdc37f059e10326bbc47d0e9a066a690c7a10fe920ce36e873310811d363f287648e931f1c422472b88e215a22d3c8430fca11f227fc5e909e309b4249c2330ca911a627d833b80723c1a195c5e70d62173c32a42d783ee0a9a122c3dd06ea10220d2c043089e180c0328f8f086d06564a989470156250a057c03f00bd01ae3be8000801702bc005806b032a0d1c73c82450c0638ac10882131cc6069424942459c3620cc27f84f1015e002c0ca83471cf20cec03580a31aee348416b8de70646398c1fa8493042638ac7f381c308221cfc39e8f31018e3e1c7c18e131f4610dc122823f06560ca4096874d0e4e11a43954493801635dc19d883309e2386c27f8de70646398c1fa8d9b00e2073c057821d00a6169a191c0af001606541a38e7900d6084410d87491c5639b439e80c710250b5e70d84ff09e202bc0058195068e39e419d806b01461984690805105ae1cfc39e8f31018e3e0c0eb81a5076a398c108821b20de38ac7368d9b1c2607cc174824306461d5a0d2c0af001606541a38e7905ae1cf40638e8d1c1a37440288e1b106613fc278833b00d635dc68f83f51b3601c406481a50062178c7b1849285af20cc16b4749906613c4035821b0e9239b270dc195015e01ac30285d70c4538366bb8177015e002c0ca83471cf201ac41984f1067618146bb80650e7a031c74686690b86188a419c0af001606541a38e7900d6181485044ff9c3602bc0ca806b0bca3dca278c0af001606541a38e7900d635dc012802b0052009c8578e1b1ba2366c73681c7041a01c484e8e2b1066379c24cc0511d61124e27b842a832b111c19d81951d7201ac2238d77215e39b40bf8000832b01ac22e8e79001635dc39e80c7032a00ac0148027215e386c6e88d9b1cda08340388e2b1026379c02880e71e790656035845d1cf21cf40638e8d0e821de47c3873f1e62118474284470676002c6bb8d210926398c2788e6d042608647158e1b0c06384c706908303e610dc18f85930932379c27e84ff00a209747a0819d1ba205dc2d481c1056606540e987bd0f622022746c33b001602bc13c82a51c5613d630181f289e335dc035817f08c23a142498e630e821de439e8f87018e117473c8447067602bc302800b0cd2173c316862f09e2386c1068e2b0c06204c70984371bce0c7c27e825d033a0fdc2d481c089e301ac1ab873f1e62188400580af1a3e073c859821d1d26098c1f48e0b09ea13c42b487091d2d382e35a86af05b2412a249c7410ef21cf47c380c700d61184742845d1cf2111c19d800b014602bc6bb8d210422086c7158e6d0c06204c7098e0d086e379c1918593093213fc028906f1b3616a41b084928e930cec6bb90ad00c9169e152826301920fa47f843f59f2a425219dc0af00d6002c6bb80451cf2093622e834680d735dc746824d1c3601ac021833b1c55068e07482e480d7068c73c8e8d20da002c1268e1b00aa3a3410a806b1cc5068e1268e1b1d1a35dc21781a3004a00a40138dd11b3617c4863842b218a123423141a39aee3a3422885f71d721cf47c3804d0345098e029902680df11a403787490fea154c1c984af0b4e0fd40e041a380163a342fb8d7708a2093470d8eb90e7a3e1c21b84fd1bce031c80a8e2b1c260c7c02881a31cda3d046e882151cc6064c6cd826300e23cf2131cd9b1bce002c028801d1c16408212ec0511ffa057a0d1c0c71c56384c18f800b00a23a341268e1b015e347c1ab86d704463a4c83785ef1b3641ac0af81a30326374401b831103d2097413190cea0d7039c8405015849a386c746833b841641b2126ce8d0016028c05786611aee34840e7802b067639e40228451049a) (ReplayFast.packedGroup 6 0x6440c68603009e3ffc0f98ffb18f9458e0c781910392008a8b0c04507e9457e33c8c62a2bb092462a4f6b8b0e0f247b5515b83ee0ddc1114187822a0df40c351598f661f328abc62d0ad145560e581c9054d05460a681510045436618890d8a2a708d415650798ada41e28a8c6a70d5617528a7c3e70b42054c0d5514d8b96170435a514b87ce05040d351498b42050c0d451018b42050c0d5455f87ce053c0d3425b8ac6157c28d425584b60e1412a5077836a2592442c6df22010bfe44282ff20ed41b631484708eb70b1406d42ff910a0bfc3ad906ca28f1f2c1fc5145875e0acc8a250db87320e540fc90daa1b317bc0f44bd583f208725c7c37703fa0872157c59f0e250aae157839f05551d6e44282ff0eb62f540d98b1d21b215ac2c08bd10b062f6c3228087171e210c3f2913317a545161148256a267119c23f50d983662c748998bd308ce021c2bd83bb0c8612ec23e87e90ed243640cd513383662f44899906b899a3eea5c7c57d077644cc0d986eb0faa41ac5c7514389b21f028a0c1f706a144fe39d84d2a203440437651218d8e448289ec1f71b6a0aa289dc5e503d144e61f68714a26f0ebc15c83f8a26b1ae47ab4bd586fa43bc44282ff0eb62f52876c2c5019a0ab25ead13317aa06cc5c78bdb0afa43b43ea4bd58b0215fc0d98b1d171e2f6c5e88e1b17a944ce0d989bea2630f8c38e8408a19315bc3ea4f03878a0f8c38d840a9dc3098c06d49cd8d460bf2442c2ff1dc22214864499187be3c0a442cee1110a1d6c4be871d0902198487789d7077619043f988430f220dfc20682b1058620e44c884b51daa3fbc0438581139944ae32d8e949dc3221417f875b1dc110261e0837b0811449e15a82290c86021c12b50b1845202ac1494ee1a1620dfc1678ee0a24305241a750df8b3616ca858d0df22420dfc1e0912b078a0eac0da8c0b0dbe19043f9857d0d3e20ec4208843108a1ea43c88737059e1034898835d2162444489383db056a08a412982e90f7544c61d590d903360c040e78247044a0874719860b1e4144be3d482faa25b0f8c38d8408a25706d45cc5129859e3a8286fc37f059e437a893c1b516d144860da8b2ca1eb02ac690c2931a4212ba872c3df21e9386e1dd8e1b0d461da442390e49e0315e4376404b8452012a715c69109cd068e34981a2910b0bfc7808e2b0eb606c44424a3587821022442ca15110a203438e859b14ca15f432087f3108621143c887e50e6e28d42da8a5d096a133452d808720f128d61dd85810afe296c52f80871c363b5451a8a25078239b2886c66109013fbe38e8feea13702ac3b7478d8f761e341294f018362426a715c1b1129d2b460d08ac38ee61e7a55cc2ef03352a7678082fa92cf15fc71542ff95a22b0c8868ad905fe0dcc55c835706fe0de4500912115510bfe5688ac312ce437c5688ac312ce10343ad8a89221a2b643f988410f520f0455483bd0e3a2b5c0de869f14020bfc15a8a9d22222ae4892c2d506ba436417e511187320e541cb81f705521c0c1a64ad385aa0d7417d42ff95a22b0c4b3840d0e3a2b5c3ad8a8907822aa48868ad90d3e1fcc421879110821ea432083bd15a6186411281cf04a6096c1c6819305fd2b4e8868ad90eb62a243f9884310461904569868692cf2b4456182cf12cd44365688ac3078a259c1f1871b220b0b3c20550f5858e3a8276ac229056a095a568cad11da9439632285790ddd203e2bc880e95a32b44894509d86ee087211fc38d047e0bea569c4bf15a541e6233847c95a31d6c54483af213a160456880870ad6160c56c880f108a1cdc0cd80f50afe2b5470d8aa920f243561be818aa13b1d6c54483af213a3eec25a84cd15a22b4c23386430e322b642bc86ed10861f94043847ca13b1d6c5448fef15a612d42668ad1010e15ec23382b90c8611f43f188210b36449c341504b8b3216d23add0d507e241dc86a8ed521aa427489482cb213a1d6c1bb837d157243d455482d521de4274568857b21aa0ec43ad835715b24414825869f1086433c3f28193020e2b542bf90e508f544162be91248eb7427486a875b15b206fc8778ad6a1b303d40c548078406393a396c72d100d1d6e86a8ed521aa0ecc84e91051d822b5474688470fa60f1c86c875b05620adc54e81d9221943661b090d915711d6e1fc883107a22a7455c82c119b21d6a882d09d225615f486a8aa91de6210c3f291050afe3eec88884b5099a2b4c8788ad0a20b2aa4165869f06ce15f43728ad50cbe041c71b90cf056e0b5454e9105157144ae86a909d225306fc56b51278cc2198c38a83ed1539449637691118c6a4444825506187ba4182891c4cd0e5544862be8fe6a23f1a7c87450d5a13a2b0c1e1911f21aa2b5a88fd09d15860f8c1e181bd1402259c1668ef4a23b0dcc202511b85aa0d74867511983b20b6c18950df87c6101284ed09d036626fc86f906ca22f13342c085b0a21f02448875115845e0b041f682aca1bf43bc5ed83bf0afa445486f8bd2a22b18d431f911117a1437e37688430fca166c86f858122262f4286fc6ed10861f942d890df222712ec8785111899a160404a8fdca21b0894886821ca1b30b6416590d8a21f022c011510d8c1608bc31185df04dd442e16581d90439442616c8316a20f0adc1fc5105845e0f940fb821d04460aa40ee8f72a207)) (q (ReplayFast.packedGroup 6 0x34ac625406b80120e9c0c7839b032232140358f3d04da01a2035c06b1a4e114c6204d2788b201aa642c06b08b23212684c08712e933c61d383a1032206340648f2b063933be39f805e998b19cc67c40698bd201a2644c67d0ce6341a642cc470ce600b2641c673188d0cfe03684a7009101ae0168009074e063c1cd819100d617a479e826d0ce6311c31386d518923134378865680d3122c034406b805a00241d3818f0736064436d86d50da23cf41368c8500d631a46778cc120ca19cc021803f1a4e334c641833f204d32166358cc320ca19cc021803f1a5233548bc8c8480d706440c78f3d00d6411c6368cc520ca19cc0218d0880d706440c78f3d09f23b946788c6d198a322403590ca9dcb1bc47724c89831e06340b0816f02ee32241a081549dcb17a40c781910cae196c2e88ee4a14b4294308860d19a94296694861519a1321e6438703190942660228436a05b0c4408f4d2b8e063132684c5e70d16411c6958cd719b3189c7ce402d805a337c68486db19b13426684818f0322008c01690238392071c10f4f219e7a087a75eccdd0c7717a431d4d09805a337c00483a707361b4467386d519ca33a42f3868b0de2411c358830d04da108c32d481d82de00023c0c1e304d918ee2458428805b06440c7863b004631640e38cb5005a072431d878100123c84223916519b630e4022881d0e7a018a647c8c10366244a40ec1c9198e013c301818f031a031c7c3804d086e328427e815f063e384a3c0c18f0322408a31dc00918b20e9c1cd803b04da00e46478c39004a05dc3c0863b0c1618243038cc719b6339c28081a48f0330e42ef84470832118422e8cdd19b642640348ce28c7730e47e78cdd08aa107a004c63b0012338462c8c39103a111c22784590f0133ee3be805e903b30e401c8c8f02ee00ec65a806b03a91e0666f881d19b5107e0c682fe801300241cd83a704e618ec6328025007600e48ae8cbd188a325c20f878102ee0004057844f08aa116463e8cf71a064294686478198ca1cfc39e8f311f0e3e0c865880b0b7617746868ced1a3a1e042868cf68f03011422781771c2210dc50a8d1f06ee13f4816441f988a00ec65e8039192e009420f841d0f021cfc39e8f311f0e3e0c0e990cb0bba0b9c6868d1d08ba33dc70886b50d16347a3c0c44702ee00023bfc39b074a2cc40839171161a0df41894009801218ec6168039049b064c618408980da0222004c00922be00241268c5d1e5a45aa126c00922de18ec1268c4f089e009433c8c63008a018c39f873d1e62031c3bf820d18ae180c7ff477f98aa176c8ae8f8318a911d63019168849b0114012916704f20a9462b860303e61e241a9803900be05c46284009a2de18ec004824d08ea01143bf867918f6459c13c82a5199a180c0f987851e62075401d8cba8eff0114208802500da19e401d8039197632540e181d50ef61e04391835301ee017a23ac4750cf233d223ac60f1e7d0936004824d08ea19e4680424d8ace156c24b824b07360e9c139824c8ea7111c22b834719e9093606e897e8013092c8b7863b004a0e6c1d382730ace156c1d2917b039e070c2ed90950ef61e041a98ebd22ee125c0048411008a0fd402f844b1a1200e418d8c9305ee2c3404080f70e4500262b3855b092e3af42ed90950f020d4c3bf87530ef6070c125802507360e9c139824d088e002402f917d01ae0d1c67d517d804a25fc42a8475010200e439180f719250026004803f011211d48be424d8bb642543c083530efe1d4c12583f521a20024044847518f209346795177a2f6176c84a878106a645bc31d802503220634796917f07ea4344022804318ee45dc664517f9d7a113c67dc39b04960e9c1398cfb039e0e6c2ad83a50aca00e418d8c9109f60bdc2768b109d7b176c84a877f0ea6092c012917f011200241fa84471d794606227845519e545fe2ed802508ea00e48bf844708c211741fa804519e545fe23a85db212a1e041a99011192605dc00080af089e45f663c834719e545ee8b7818f03223cf4808867b000945e60c8818d22ef0a94064516fa2de45d63378c46a2df0e9c1d09175055a18ec012916f22ee176c33c866f0cf6343c6338d07214a33e4022844f07e945de3378cbea2eb18ec8b7866f197e319c01281d50f020d4c01c8c471932159c2b0855b0aca06440c68171015e45ce0648f34a2e303fc50b516f8c7600dc3378c67032632628aed16f22ba31928b7c247049632f28b6d16d050609fc668516d8ace15842ad856518e60a0479a516783220634064463b87360e9c139818f0322063431d8ce118b23fec65a824f004607242e6889b198e459c0ea8cdb0ef6180c02780c703e609e406488d3015631d27fdc18f03223cf231dcffb031e064431d8249049631540e38022a2d719ec62f5169832206340648279214d23460c7819111a2008a8b0c1b110ed18ee7fd839b074e09cc8b18567031e156c0c88f3d00461734469916922d6125c4689167088e18ec25d8c5f18820014679808522c145a68b18191031e008c79e821f0b9a171c3114ffb87360e9c1399163031e06446328ccf0046071c2e385cd197a091c8b38cf711a645a47fd87851e62432c3118d0ca2d3071c1cd83a704e6159c2ad916911a2125c8b5c461043d45a60e3821f08c212ec68151678882459622e821e9ff7) (q (ReplayFast.packedGroup 6 0xaec10c826d0cae188c2238819189617ce38181208577189c30285df00a630e4334821d0be608f40288c3300aa30fc0298c37187a204c3c387a3064a0e941d0834b031a09e405b82bb0366258a2f9c01b0c4e1754007839b0ab60e942b2865703d245447c8424d801a17fc6178053186e30e4616824d0502311c13c8c4300a230cc02a85f30cf231122f9cc3f0be6189c40c86690c1a312a126cc2f00a630e4621805500a2088c12680b70a1219cc6958c468be7113461f4509986630dc61f856107420e942b28c4b06aa1484284832d16a109366178053186e00f402a8c3f0c0607cc33c8c450f0a3cc48658c350bd6003c2f9823d03d20c2c12645f3985e014c61b803d00aa30fc30181f30f0e1e8c0288c33031a0aec1f885f303b206cc0df81bb12e2250c7a886588bff00342ff8c3f00b230cc61c805b186e09fc1d080a3074e0a9c40548d18c1e402a405c0a3031a034c0cf895e8bff028c00680d31016015c2ff8c36901710bc2b08565031a30cc28c819f0cb3140c4b745ff801a30e43018c2d00da00f47ff90030f12128425387dd1882311c2ff8ff5190917fe2269011188506960b78503034917ce0c6897b09db06cc4ae4475a0ee272217bc67318cd03de2b385610ab6159462e82471f49022663d827f199902066598f61197501ae1d383a122ed00b60c691611135003601683a7074206440c68081001a03dc67984751a0e01ac1548ccb01920a0406b8c79094e2652035c08101ee31040068cf3008a17fc0168c5f00d602240c78191039213b40028247042640f46758c9305ee33ec40544ed805a0204035800d041a022223ac4ed0012189c016806b0102003404486050cd203dc6208cf3008a17fc1d383a10be60a9c23a8cca8be70024016806b0102003404483a7073617cc106826c8be7177c64a903689db0204006802d00d60224004844721b103de07b84ed0bfe12ec2f945ff831e064479e915c8be713b4006865918ba112c016808101ee11cc004806b0112177c1cd855b1f2617cc2fd86030bfe319c62b8c6b0c4e072438181210ca919662768027005a020407b847300d600340448009074e063c1cd81911e7a09b481b8675098232fc67c80451f2616ec1fa44ed81ee11cc016806b010200340448009074e063c1cd81911e7a09b481b8cf081ef063c0c880f709da3cf461a44ed87360e9c0e7826d01ee30b40168247001201ac040800d0112177c0c784ed186219643029037192a00e431184170236047c3bfc37d0439196661f818f0322311c24f88d3207913b60168cf107360e9c0e7826d185a00b4123800900d6020400680890bbe063c0c886270c0a40dc32b8623082e106401188d509da31343788c4881ef0024016806b0102003404485df01ee111c22586751ee633e207bc02d010201ac006808901ee31740c781910cb23cf462a4659808a00242ef802d074e0e6c0e7802b04da018c39e8f870cea319c81b8c9518ae3d643019169189d03de04080f7005a19641cd83a7039e09b4006897d12fe234459480d700721074598877f191a32424bec39b074e073c1368081031e06444be802301ba214a4bec39b074e073c136802d004e020400680390832108c4be8b2b01ae323464880ff020e00043be81d2991b009c0c8818d008a42f41fa80630b761cfc79881d3019245a40838c8d193207dc8134659805a0204035800d011200242b383a7073615842ad85651ff609b47d28045004e177c85e8063197e1cf481b8f87192a19623a8c567074e15841d0855b0aca06440c682a922e519660228d1681ef196439e8f87005a091c11e802701020024035800d0112177c07b8751217a3fec65f9037192a345e6598f590c0645a46384c958c0a063c0c881c9004610643114751848e063c0c88f3d197103de016808100d6003407b80888cb300b4123808100d6003404490cd01ef01140218cc9041a32e2044c18f0322318c044824701ed02266318c431a0233d40c78191011203de79e8cba811303dc022844b004e06440c690bd00c60fd4687873f0b761d440448c7b22d203241528ccc81ef01142258027031e064479e8cbb07ea16ec25d8f92801b0204035802d1e72340400686751a1d0036004862700d63ce46318191031e03dc0e48023010200b41d3839b0bd23cf41368cbb0386091c32c8039192a310c631802508e61064211834701ae31ec4c18855007e01b404480fb001933c633a8c468867018c7cc874e85ef324c0ba8cea81ef3ce40c781911e410206040806b1a4e00b46318d291a1e0e9c0c7839b0742064422d8cf1055a31ec1418f3d04da32ec12380d312e902060358d27188600b463180271a5200241d3818f07360e840c88cf501ee0aa40e48f3d0916008c13680390102113c795841f1a2610748238d1681ef01ac6938c431a52343c0168c6303220634227833f019231ea040cc951976091c0e180450822009c1cd83a51a220c6c2ee82f70866425458680f70ef6020439151798c0e1c5a8afcc5719a2332419f8c729a4f0e6c1d38d2722bd45de1549166a2e32c940da8a869e273c4c32b516f836a257a8afd15f001145ae2fd8f92a2bf177c24586590b923f3a694c0091a5201a28aec02b004e315286cc5df1ee53eae01b90d89f233eac37e4f2b808a3e447084ee58e06345a694c39b074e349e7fd826c990b) (ReplayFast.packedGroup 6 0x2601784470012340c1d3818f07360644230845b1a1a33dc62285f7015a319424681f1006a027c06680d118fa3384137817b1e7a000439e80c71f0e3d840268ccf00ae32aa056c0091a0600bc62280bf192e05dc0568cbd0322063c79e802708b633dc02284611a1a17dc223818d00ca1cf40638f872132013427e8cab00a2015c63e8ccf1ec2384c670831f042a062c0ac40bf815a32f401d80091a0600bc2308d0d031e1b5468e84f9205902b66228027015a325c01c80091a0600bc622802708c2343405f86d51a3902fe0568c970012340c01784611a1a063c27c811f061e1b6c67640ad8012340c0178c4508c234342ec845b19ee01142fb844718523fb439e86d50db61b447c38d1d19da347c84c804d09fa419c8278cce805f02fc20f80ad18fa015401740ad883e02fc0568cab00b200ba056c0bf001e002468180ad188a00ac0138cbd18ca17c46ec40ad84ba333c0e280bf007a00246818c290736156c0c6813703e23194036819f10a2065c0c98199192e430c3808973188a099439f873d0e4e02b40718289050a1f1442386ec84cb02fc01e829a826f097405f800f0012340c1328136853705bc02f42658a26376406885f1043d04de05f803d188a05a402f873d0eba067c12e812301460174667841f18ca034c03680ad05163464307843d09fa04dc1928ced04361164686425d883e02fc02d802f805e33da126c0c703e5085e01390d100da0846056873c817f02fc686818d188a116417f42099d6e3e0a0f8c035091a394205fc0091a063cb467b818d05fe00be2278c44801300246328035017e31f40178cbd18523114015803f03e20384667820900c602942868d0c83e3311467b844b017e31f425081f1005e32f40158f930bee180c6868211199d07c605f802f0012319425a83a7073609bc06d81f081c3063c0c881c900b6008a05fc0bf001231940708ce101963c240298ccf01c233840048c650196063410b829d0189085e67b8603009e0384670800918ca032c622844b031a346424f8745018902fe0048c6501c2338406581f10322063402a82bd017d038662280e108aa063417f845d049903860048c65031e064467b80e1199e07240298035004503860178c450896063417f8cbd0056013c070806283e3064401a8098805f063c0c88f3d041200bc66781f119ee09746558051042e31f46228ce11eb21f7c3a38215000205e4676425d83e200bc091805d00123194019819104ba33840658265013109766228209031a207417f802f199e082401e80e18e7a031c7c380e1049b19f4686421783e233dc104802f199e014477c8c7c83e3016402a8c45007a32ac104802f199e07c468685f91f3633b410a867d19c107c66558c7d199e0e9c1d083a508ba085c10c8ce1054e33b41a5827f064a2d2a017cc45005e063c0c8844b19ee016c79e402f9ff600f4029805b00ae31f46228cf719561284105820d19da34340b685f71f51002603e802f18fa002412e8cce801307c4622802f18fa12d403e829b1a1a093410b8008849b010c0f5805500a20864126429b83e200bc63e84b50ace156c03e8497031e064430c8f3d1e66015423141f1988a009c0178c29197a07c468684570536333c021867100c641943c1429b805e31f403e825d80a6002414d8af883e300bc63e807d03e2333c1088053001907c60f8820988aa31120f8cc450086009c0178c7d031a018c39e80c71f0e0bfc070c18d08ba33dc3018e13210610dc0f9831f195613f413c825c805f311405184b50ace156c03e8497074e0e6c070802f001a09cc06b805b0cb233da017c1f119da0384013818f08aa082410890d1197a343439f85d91e62075c859802f05ce347464b80391d2107c610780e188aa43447cc806d007e333c0f88d19057632ac0e2802721a21cfc39e8f87015a3d6413f8cf719c20c8c0fa8fd90b7a343439380e1192e12d42b3855b00fa125c2f18039213d0c8e19683230e06348a15dcccf007e1154868873d1f0e3d6467b8723018e07d418f82ba8e4717e43008d0d1a3e117422142bb8e7a3e1c01f80a300fa12d40c785610ab606347ac8cf700b2057c0aa851500160c9c67680d50b620dfc15d41f1851617f42528ede815b07143aa80c703e607c405685bd02561c8a618cc31158e06c45284c31837606cc502465989421962616c05522cd1d4e22587529653003c0644b19836a2b1257cc191031a11d602980c88577063415d818d08e926060d8897092fb3374683874f1995235667c81a5995a069466848d38afa0efc376481399ba127c66d480b99be114466d47a38a1212942508cf88f0f22040d888aa8f0b1e443e746599302021c4ec45ff8742158438a45098ace15842ad856518f23cd424f8c76857706fc0d98970849b333c6558cf719da340c301844b1f35001e00685ff185e014c61b80511866093415d8219187a0c946168c39000e3114125839b074e09cc1d283a1069625e405b8af9056e101458c42bb801a17fc6178053000e311461682bb00aa30fc61b8051186630d40ea877b018e384c1968c84857745d461c4007849a00342ff8c2f00aa30fc0298c370c0601446198c39007a0e9c1d085df0576311c15482810a12181c31184470e9e001c02642bb8c4e093430285df001a17fc61780511866014c61b8055187e006c1d3839b0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x66624f916a832f0e6c2ad83228113010c0f580630e7a031c7c3874f12fa3d6467c4081820e03fc4a4402f8c12177c22f8622804b00240178025009b111c3c54025805e009466f8009031e064401a84950f16027c728823d04d232ec015804d199a0724070802319ea00f4029805700c631ec654873f0e7a3cc47c38f831c2a20542ee8d0f1a26429415d404d8056010c031873f0e7a3cc40638f830b76206c0f98c7b04f203346168462807f0e9c1d088d101120a9a012c025006a00ba012c02f004a12540044025804a038401780090322027c134821e804b00bc0268197007e009401580290012064424a809f04d2322c2f48199085900fe33e80350012064401f804500c61cfc7988495013e020411e88110499020602280630e7a031c39f8f310012189c2ad85650322027c11e8269102202040e486110bd210b432a81f11eca13ea01fc009032233cc24780e3019a027c63b823d04d200fc65c80630efa20420cbc0090322336c02280a500c61cfc7988197092a085e01a809e832f002411e8269102232d2052c19101490136017804d042e33140048191008a018c39f8f310ce600d40cb8495102208f404f424d892a0644034809b013e03341348004842f0024012802b0ce6065a100c5670ac2156c2b2819101ee3e920cbc19101ee32fa034c19101ee31c2026c04d005e00240c88cdb19c617dc034828b014b00940cb406999b6072402980691f26204c044c0cd1e1101a60c78191004a008a026c02f00120e9c1d081910552013402185f900d2336c671883718ea02240528f93032f00ac65a80f7892a09a404f40a5831a204c06680c48113010c007802522d101a60268043005e01f43398c2b00d2003c012803300c632fc052875080d319cc615804300fa00240c88c89091e038c04f80cd04d231fc65f802b014a018a026c217198d00be00680f700a600bc0268265198d013600680f700a600bc0048089009a01a40cb802705ee31620cbc5f9001a00f4031873d018e3d7c0cb828119b6198c7c94197801a014c02888d480d3003401e8cdf18c633346878027086500be0448009005e0136034844f049a33d2017c0f70012189c006805100a6022401e802f009a31746648ca5004e018c39e80c71ebe3f9413c80bf19f90136006803d011203dc02980510012189c0cb802f009a08043818c6c809b002431385610742063401380630e7a031c7c3804d1942327c8328f5f193a09e406280bf19621c4c365832705fe32bc65184cb0de20c34195428599aa1c0c66b402f99ea318c6668ca9004e180c40c80631a261cf401780be832f0024313800d01ee01440298089050a065c1928cf5199a32a440c80bf1a250c9604480f7050a0034028803d064a1e241a987dd00c6009c62e804d18a50c9604480f7050a065c0048627001a014402980bf064a33246528fe519f90c9600680f700a2014c01e8201004e018c39e8f87064a19f46658ca71032342a192cca1102a339a0cbc00d00a2014c01e8279064a33d466481971ebd0c96006803d064a318c66680270c06429a192c00d007a0c940cb8f5f0cfa331a0cbc00d007a1e241a980630002009c0cb432598be332c0138dab1ebd0a163a98d0108a233ca100cc6318a6315c6358451103103de04480f704020a1467a43238be615841d083a50aca1a5c3788712850b31dc66d8c5d00120934868873d018e3d84664800d064a3312126c45719e6111c12642018112003401e820108a217dc1918057050a009c0318f930e7a3e1c19f8057009a31ba19fc00d00ae0024253804d195a0c9631386111ef101362fb804c850b17dc2288c4f18a6421414243238bee1144006803d00120e9c1d082a70646009c62c8c4f18ae209441b878918ce1f743138437017e14046354323801a114401e85670ac2156c2b280630e7a031c1918c7518e61d3c79a8f2b190d0c8e228800d007a018c39e8f87018e0e841d382a7001238541918ce30c4e02fc7958ce6864711440048f6122be189c3348f2b21490806006803d19be318c63d8027089e018c39e80c7040232a402b8ccd0c06206a100ccdf18f6318c006844f067e343c01e802700c61cf47c388151dca344a07bc089001a00f400483a70742457403480630e7e3cc407b8201061f07e415340f799ea336c07b881119710806006821f040200f48ae8009011201a4031873d1f0e0c3c191829b0516419417b4323a0160022187c00d043e080402b803d22ba0024044806900c61cf47c3801b19be32ec6318c7b19520fd419f88150bba343c68982bba0363442034cf9f1016113c67a845719e601a4662429b98e2385465f428b9016336c63a8cdf19c617d42538f928113003402d8089043d0a2622d863a842317f43a781f3051631d2044c00904220222132cccd042f19cc668421188b60932044c00d04ca022422c84551a01022602a805900b600f41088c63195231ec6668089042d084601e805b00b2015433e806d98f2329c62f8ccb050a009c036827f04210a1600090d1032d0996006805500b601646638c7519be31646508cdd004e115c85590d119c61cf40638fe504bb339c3818ce8849b122c7994215a2be331a0f8c5e9007203840cc9103085a122c231419989f21b54660419782d2314a09bc6112015038e2478e50817f183433440ad888e018a017c2790499) (ReplayFast.packedGroup 6 0xc963e38792864707641124311877e40ca12ec24d04b908fe1da823e861b0f840cf430987d2448217bc4b920f10b5e1e390c08577033c838429b81da0ce2145c6e10d1107ee15e81fa8513013c27a4285858a436a141c3c522590a061f08ef084ff0ecc76c41ad831a06b2019c5eb006501ae184806a80cb17b4032403b8076383a132c3e31eba10d4389425d8b4602848008ebf0c1a1b22126c3e1220107ee1f6866703f63bf210ac59d0b65081e1e481150d5a0c5a100c1f71c9d07ce39080a083e30e7c1ca82cb04dd03de17f83ef01ed069615b8830833f0b34205419787ca0b5a0b7c4670ae6154a096c14107ce0d2a07bceaf05fd03a61d1839703b209ba071c2a9055a01c485140e1878e3d8c18a40c187663a4a052c653081d00ce019826903d1022619b8387066901be10381aa80db00c4807406b81d241d2034c0431ebd019601c9058809b150c2a08533180d01262f3851e808f0b1478e403f801e1102017c41d05fd009602880c8800f06cc5f14003800600940038009005e407461f402f800600bc6208049185e30e40038009031e15842b28191031a10bc25084491df230dc0e480350046015c61985190a062b9c0fe81f900ca3fe2012c003005e31040128c38805f000c02483a1005e45540268007006a063c0c88022805f000c01f80031872310c641802f026e0022017c04d000601246178c39001230dc13f8047005e30fc27a87890fba01a4621844d106e3fd46239049189501a6001803f8a26001a017c007187200fc6238673005e310a026c003000e00240268003000e00240078191091e027c134818d05fe01a461f80e108be087a034c049074e0e841878009000630e40248c2f00ca00f40348057186e20dc27a8c470f12189c3ee80bf1fea312a034c42f0ac215940c68c330a32140c0cf8aa080cb09e4141827f188e04dc61b40498006001c0048049001e019406680e280cb000c0248055187e01446198053186e30e4620844920c620646428c468093000c003818d0182000c00385610ab6033462085b10b520122031c37f043901260c78191031a00d479e80230392230410e81b30362244c1bf8892804f025432a40258cfa310a001c00903e6000c013802504224602013c003088e0932001c009004a07cc108800300ca01ac67980490012009401380630c1607242ef8627092a17540cb865480c7000c035802703e6002403181cf0401018e03580031992010c0328027001200942ef8cb90056018c39e80c70e9e33e43138605092a19540cb85d519e607cc00480250bbe15840c68495085a1acc034406b804e009480e800880d305ec2d48893118208740d9837f1225009e0f9806500060034013803d19e6038402c805500d9009e01280270a1a000c0328025001243640244027801a00f40018065004a002422e8c5d004e018c39e80c70092069402980511992329467f8703200a33f2024c67519f1000e0f98025031e01ac013802900064574628821918b601a408f8311009101a6012800300d6009c0148c5122ba086462d84f900931b646344003801200940f9806b042200a4015800300ca177c03780051916125421684e909f2330404480691df212840248cb3197e072430586270caa08542ea4089808a063c0c6817b0b52000439e87431f0e20147fa854519861b6427e8503196e3274028834102bd01be00481f3032203da035c1f3004a00241088265014a0114217806503e60094035820d00de018c39e8f87011214243d18e151a0d02260228063001206440f8823d04b901be029916280d701f4022841102de0224051806b00a2018c7c9873f0e7a1d040638f870ef225f421b849f093a30ac6688cad038a13d470981690a0e09f413d8329025a04c40378726811305bc2178f930a121e8c0448cca84cb029400480250bbe189c13284950ca9099601286050012189c05280450bbe0e9c1d0819700c61cfc39e8f31018e19a413c84f504ca3e741534265801207cc1528265047a09a46598f8319ae17743788cd284cb064412ec495013d065e30286270ba6065a10ac627032d02960068009004a02940d2805100a61814313804500c61cf47c380c70cd209e427a8c9f102a0a120d2c6050c4e0e9c1d08f7d0c0a189c7bc800c814b0114031873d1f0e031c0068065004a06940528057042a16ec2fd8c6707ea083414d4215808a018c39e8f871f2610dc10a850319590856253850318dd069602280630e7a3e1c063800d00a601440b78437034a1d3c2818c9e834b00340298051034905be2fd860319a10296217821522da13d2032c26519ba00240f9806519b605bc0528c59004e42f4795825d19c502961328cdd001207cc0328cdb02de011401285df0322029424a809f047a09a465a80631e561cfc39e8ce71e623e1c3038f830b7617748418f93086e3394650881309fa1a2c6718f4b0c4e3e7410e4265801207cc012821188c218ea0b7c44708963af2032c1f30012019422a828919b90196132805518ea0e840f980e1074e0a9c6638043004a1824004806518b242a4140406584ca0164650816f074207cc07083a700aa0a9c6638043004a182400480a500ca1cf406382110503402c6714265804a002480e800c849b00940048609083e177c7fb41f3801e00d400641f18e7e1cf47988f871f4616ec2fd8f83197d)) (q (ReplayFast.packedGroup 6 0x15bc2b689e09d2306fc4df444387ea0fbc22181aa894f0f1c2534e63836a22aa728c1c904392c660df8b189c9f0f1c7ca49ff836a06fc0de89fe9c2b17a4212445f8bd2117a707c39d072a0c6a660c3e90d82330253bc5410a5a14dc53b4e0d85b24142185c185061606226ecc1bf037a25326d5c52d0a6e2fb26c2c1bf20ed16ee77685bb0751313e0e381cd189d34ae2a08537140d1dfe0ec877e989f174c2e38c4e86630f441984a538a82294a61dcc3b0f7534a62968aca94a714dc5294457802e115a693c5950262068241bc4c1106d067e1f183c3033d348e02b85189a3f2a4c0d88a1c9a3b0b54644c69f1911339616a8ce48347197c64f8e66824f068c1d44125824a049a68cc5df1e0928d61f18a34999717bc3584c9f993e332c5d74c9f8d3e327a3bec77d1f05345e1b9837905c9344e02881569a2317ac0f44659868a0ea2092c1250cb1341e33b8e5499bb0d041c04345868a341a656ccad19ba2e4a637c01118dd343e30780be9a1b0dfc1414d0b8b3e44e2683c0ed1a01340e1be81df0439340634982e499ff0edc2bb8e0c98830dfc6204cab827632aa67eced7106128d61bc8a348ecb20ec3f942518eca09440cd4cf980ae3c6a67bc5a11fd5327e34e8ba885eb0ed412182f505d2327a374c6410dd133761f88cdc85fb0eb417e4cf3839e0be2678cb4706b22d4a676c3b30dd933ae7ef8ce299cf354c2268d4e99cb08a41da874a8dd31a7c3744ce387721bba670cea70dd20bc63c7874b05e2094a2dec5bd182a190c5a045bd8c7e16f2052c3cb01493376656836b147d1a3e34783a499b70f2c1d4412d83ee0ddc0964cd787961c8266ac26d0c4e17ac32a4cd38c92193c1a9412187de063477681210dfd334600e80190185333e38d85b8999b0d6c19941218c920482665c6a11849332631a8270998f0f5c7314cc58d8e3faa661c69509c60b92175ccc305d62e4a661c36706ba2ed2660c2e1069932fe16a82fa997b0af40fb83e51df91396272869699770b8c1d446a3803a004c04d41018d4615d408090ce99730d6c17c4cb787ba447265ac3b90655329e1c682d3194d322e0838c8a9967076c04b827099630f8477a4caf878644723acd12f0eb132b61b3836914ad30ae1f48c2a880f0f741b984068fb3041c35082fc852b1a6414a42f38cc612ba175c3611715094617982eb0fb209423b2c3b50ec90a860fb819705560e8c1504cab85be0802652c29d05a131b61d482a3854631b23b2c75f0eca1eec3c88ca4995338dc64e8e32994f0d340f5828e994b0e341748250994702848008e9d017d328607c81030e5d327e3e288470dd132762f38f1299330b7c1d44295839e0bea148c29507120a4264bc5e504e1273608389cc992b15f408390fc992717043584c9182463fac5f74c8d8bc21ac2645c76305f932262be90ce990f0dec14143a58cca0e9212bc3af04ad0c5e18b8037062932161e486ad0b0e1c02623cc850eaa311a642c755176904a621c8462824b04a40928af28b9f173c2e486c8906b1ee441a4c83a2721c442cf86150d910a8638182a098ff072c0e482a898fb3f2c3744c7b8b3e1c5a63cce331bde093c6c24c779f960962150c2a1069931d62e48656829f053c0a5802298e713740ad4c718b0a3cea637c00f018531b603a9068984314f4610432783d60c9a468c83b1d250cd616c83348e5b044446841ed83de07b43964c6b80a20552634c6630a8d319e36483f49897312c1284c6585b20c22631c3e11d41317e302917898bb08bc15e826e9897073c6254807828a201a62dc3a3060e09ba090d001014218340904c59878e1aac32786fa98af0b641a54c5586de1d3a629c43b217131460d580511d5d313e3578314989b0e8c1364c4b81ea0c4a342c61d0d0931262738568988f0d8c52b40e183ca0382622c2c91d453106164840c987b0f8475148d587da235261bc3eb1db530d609181aa9867453c53e474f8b460fbc3a74c2f8b46028480081ab1d5e198435c812301463b2a616c3b30dd530ae36387168f070b641f383a90b461e0a614c0a303d60aaa57cc115063125f63338f5691ab199c332856691a3077c18c48c1873e09d2146c0a3051920de30e8686904b051c21d851c903b07342dd481b84660ea213bc13f04ed2066320822904a520561f780a3203d204e16987ba9017063c16d8eda8c1f02f430747dd8f72211a3e8ceaf00e212723d1c7e70fa11e262d18ebe8f073abc03a849c8ebb1abc18c475586d60d84524475387a60f5455147518c4e09ba3a7c82d00a6407a3a2c5c120511c8e1d482330cd11a261b08abe8a3f0e8c1cc83a70a3d196653e8131141518ee1d183990629183e05d80228bfb06ac774815a824f29245e58127157d17ce16e86968be3208c3e745bd8c822cd22ddc2db0045159e1e38edb1dda0b742ea43538d8a0d4a11dc46b08da08ea28fceed20b60ea2284c3d507a22afa27cc3d309f1141e0ec821e89f30f445a944f58b8a170436444a787523bb411985d486070f1c181449f80ae20b224ec1ab1d5e0144061445f806a10b222bc01d02b5114605f9000886b01d411d4433a00202fc050441f83c609c2181c26f06060ea21fac5a307de1c5a1d2c6670ba90d4e36085d4867f19843424339846642da19bc665216d0cd61f383a8865718fc78041e183c20892193c661051d) (ReplayFast.packedGroup 6 0x1bbc1d486ef080a063400a801b0042018c1b98f6f005a05547bb8dde919724dc34f8dc28cbb000c776865d0ddf0ffc728465d80c60f0446c8021002a046420683570756006c1b98d810cba233446588971f3221fc2be86ef05aa20ec42087af0f522734446896702b622447c98ec910e5232e2e885c70cae03f42e385d30d62005400f8dcf1b7a45ac70082471af519762e385d30d62008400a81190ba2006c00f885911ee232c43e81b111463e4c873815b0cba027c4778ead010e36644784d818042005408c85d10b8e071c00f8db9036236dc45188591196439c32e809f11de021c6c04db9838e171c2e986b11f32387a6dbc5c70ba61ac40e380fd1b7236dc8b58e011d7933ae05c82a691b310341ab83c10756171c2e986b106e633ac46c85d10b8e195c74a4ceb91e6224c8b6893f11f603f42be82d519d523660de8f98919b236473588cd0afa0b5434f8cea9af7027c6bd4e01836206f48b690e70d3e23126c6ce011c66091c6c640638392071c0315171839607341e18ef109c60ea28b6c8f30d3e24fa8b5c86f0d3e21628b4c65307963bc28b3c3e1078a3bb2647ce63191d458e083887c9a6706f40dd891282fb05cc0bd817d1a6534be0b9817b02d634ba8b0c843108e1e443e9825707120fe28afc1bb122d45764768cb512013f762c08fdca2ab0054010857f023d44be8318669014136a63318da8a25b0f441e988da9e7f173400d8f3ea113165c84445af899216ba857c1b310b94226233908886bf0d7c1ad835911010d7e43e835f11d9423e465869f11b13e6643e869f112d39ae46580fd10ed377e3208896926f23dc35089369b871a744784ccd85aa33326d7c4bb215d357e0ed821c9a7f1ab48474d358c12410a66cc1f71e8905d636986cd1cd505b67cc897f0c7e26220b3c4bf0986299a0b2c1651a7e377c0ba8dae82cb059469a816d1b8505960b381651abd0ab61568cd9054d448625d8476a207005c007809a9d9304c41ae86bd07b23b220d4c017001e06a287ec1151d59439e2ce90bc896310c42584f35846e3cd20d3c3eb0172069a86fc2b3106106a62ce8277016a06a286dc5e10f5943661ef82c31d45434e2a487129b5302ac6d450a78d861afc2ea5095845e425416082a71d4a429c13650d18b361c741f187128e1f167c38750cf8e320f2437e50998b36160c38985490e293f3626785b6841300ac021820903e93e3e30190991f1e3f3224cc071006212622a4c60d0a9143361178efd072a09ba865c03b0009431e1f78ee8a18316646cf50bd8b0213342da50b78c5201cc2384f7d88223df2856c4410b9211c2855c3d30f3a1f3c1fc4ed39da626fa586d0ab0c8218fc58650ab973e190c58b4d1fa13e347a794c27304de01c479450a987c631ea1ccc3a307320c4a851d0a322e206cc5494093811a024a853c5eb19b1429666083a4800f2c640038ae0a14706d40df8a86a13f06d40de89f6a12b08bc16082aca11b16847fd50858b3e42e2841c5a31eb941e61ef82bf1df941de1e189909ebb1c6c7ae507185360ea2409c83b10260ea2834c2cf01b9366634e8d9886db0f041b64ffb81723fea833c71b1b35345e68b83a8a0cb1c6c0525063817240aa830c3b30655417e21884a8a0b71984257505987d2168c0d5900106821032828c3e30751169e25d84670b4d41263318e52a08f0d841fc4c6d85ca31b281fc07d22650c4611482b5062140f6167902e987b0b3c61e436d86da417a81bc66907e940ce364902d87de4402814c32b0c7e210c3f2847aa04f1a743fdc3b30ff5407e2678622a03b0f8c7cd4f0b857e3c2a413c7e7104d406e38e90dea01f0b5464a500587c2434a801ce411be2093c6c342a187d20a827ffc59f0ad13fee1f58eae9ff316b42b444778afa11dc4694ff7904619fa7fac2cb03b209c27f6c3bf06553f961e0840a9eb31ab47ac4fd9877a19042b786ec9f3f439c27d4f918bb63e7a39dc73b0b65036604a80d893033b944c08958976337644ac81bb1391290e5d88a4306c229327a9cf531f213ea66c2897103662722424c9ff10923e960d881bb15993e8676e84c921893e7e1248f829f3b17b4756406f867a01ba7cdc11b0812047a7ccc6430c8227827cac6050c22087a7c9c59d07c206aa391c3c71db61c8a3ffc7ff0a153e463018fa09efb17ec3924f799bce19a27b9c5810b653d8e1e286fa9d5b15fc7564f618bd240fc32a4f5f878a1c7c2054f5985b20dc48564f5185920f0c8304f3d87d6168c81581ab0272183a79cc35907f13cd632390b69e57193435487009deb0ec477a4d2787b2349a655c37719551cb61be872c866f08dc19b4f218afe0852186c3c30619139617184e49e270e9c0018635073609ca63fc02b0009038e63f80e2910b0ecc4424f09878e431a65dc18f197503862f080e09df306f44fe4ef587763be2731c1bf1cc518ce00b800f013d0b6e08582da892b178c77a445f892a117a11cc2390c6515662b1855909f53c061e487009de3071c7784ef9877e2c9a4a7c53f129d137e26f815e929f15044a74335831a0cd277ac03508553bc60e5826e89c718d400142db89c60b6a772c1b5037a250a76fc52d0a6e2bb262dc3c718b53b661e491510e0139460e38e509d9714fc5eb40938126008a75ec5c70ba2197216dc2db211903ce0ac80f29a5306d40df8d289d6f))) (q (q (ReplayFast.packedGroup 6 0x1a3e0e6868e91630fb464146e9876a1ba2453c3bf139920661de88188887168c22140e18bbe0382090c3cb0241228e2cf8f571e6a429a44dc59f214e1c4a446c59f10af0f141f1884f8e36434c7ae484b8e4237b213ec719213109ae1e586532101009e158888d09c6009a0e5c11b109d06e63c3887f11ee228a013c27d111a0ac40e580270372212c42b41b991e206e20e5c2b10ba2171c0e481cb072a0f0c1e382ef054e21ac47b889b191e09ac32a84cd01b921ae451886b037e2172451c11b10b9226e0e382710626171c2e9809511ee0334647811b122e240448286b10c7e12ec34f8e8285df23740df811b11c909f644681c9038e0ac444d88a3114e0adc2718027122e0eac1e386df0afa0c4c458827100fa0254480915d0c7e20ec4228e2d1c3a1cdc13d827d03360bbc3dd48b189c617442e386550eba026c647475d8b0241aa271c3cb09c61d72453c89b114d228e44d88a3114f0adc42e41b9837242bc08d88aa9147226c4518787191e0ac44538ef1004e18d4001875c914f0ac40e381c907560f2c1e3811b0626245c779859b108239443d4835706ee087c47c889105aa1acc4e6890891470ac444d82790ba217342e381c90ba606343ae8027072a0eac1e383130cd2228c08d859d122e24140d586b10dbe198c779869f1af638bc41d827b04fa39443dd834105aa23e2451c2b1031a1d74013889b19ad1d760e581cd0eba336a44fc3e110f1226e1e182b1112f3bc431a80031127072c0e69050911b0ac401688c9056200b4467888d0366226a448c5cd0b8e407a446c2b1005a23dc47540278ba2171c0e581c704da009c7784889899e3ec2439c5cd0b8e07240e388728ebb22243ae83ef0e32323a439c59d043e407c2d8478790e61e1a444c3ef0eba02642e685c70392071c647821f1f9a188a43fc8931a6622023aec71b0eb921e68b8802c8ebb0f1404c83e32209026e2e885cd225d02663ae809b10ba366447883cb0792026438c884f837e21aa04cc015003e0264815885d004202846528d8b032606fc6e0886b1e42047a3aec75d109e43bc0da886a85fb0d6416a82fc90cf0af4136484b87be0afc8b8412d839a0f441e988fb025a239204dc015003e0ac442588eb22d2026a42cc8f907ae2372425c1cb038e0ac442588eb079609b2425c1cb038e0f14136802c8ebb06348b341b9909e21ac0dc885c86270c4c476435f919e237442e8e63058223da189c8f30237219c42c88790626046c2cc81bb10e6212c0c68d808237171c00a80210ba6071c08d875c86270c4c43c886710b20fc42e380150042174c3588119079a2234756835f119623bc64d8eed07ce21ca189c86710b20fc4189887f06be453c439487f90ce0f1c47888728627222443c886710b2223418983cf07a206ec4398d8302a621fa446c5c7002a00842e986b102323ab44658db69113219c1f8915f112d21e6433885907e217342e385d3039a06ec4398897109606348a7908d070221fc43c902b07de0f4425388c90146222441e8cea90ef1664756818121723cfc35948678366216481688c50afa219c1e783e907da229c44f82b706c21fec34c869d119a43f445c486790b240b46cc81b3118a219c43b84b5099a22d4458846708ef18fc23b4877918a17442e685c70ba607347ea8fd70ab6160445c86af094e1954458869d1146455431f81071b9d219e46283b107e217442e381cb039a226c32b82b90fe6190442380090fa60ea41e688670292313a433c937208e229a42cc859036621dc6c4859b0ba2171c32b888d0b9a174c83786c91af6216c42988670d7a190400548598366166c42c888d917a223435985271171216643b8d890b9a174c47883ef20de3fc41e386c9024635ec42d886722d6216435e8df30fba2022446c1b31b3222f4267887d8a5e0bfa43bcd8910e623c40dd888d06ce21f41e3887707ee0fcc815884b014602e443c8889107b08a4331883d0fe522360dd889110e60fbc2cd85d10b9a006c0108d832056212c0ad80b91af621e444483410a4e22347bc82b70cc638d406786b290e706ec0d988729b6f23bc6e44d998366213a6c4c5cd0ba606ec0d98897118a21bc83786c91af5138e2718ef099b3198c690431586de336215dc2bb0b6d0c4e2be83b1039607340e383c7062a0c4c34c80f50dd61fec42282b10e6e3ac41364d83837606cc439859d035536062e8801f0afe13748918fd69af717442e68de7206d313e0e481cd038e0dc462b8395062604546274ceb837621da479c1bf11e5224e69981bf1125236e1e883d3126e23dc46d410185aa0402478c18d11e124de1ea83d1114d23de0e481cb07d633aa478c3ef1dd923be4779163111923be07f80fd11e123ae42e82b910a50d7e1af88eb11f20d9443f48c991de232415c88dc91df0ad415b88ce8dcf190437348d984523e2a016c3e30059233634f88a28ddf133c359402d805a0f14377837908091bbe0168015003e006c0e581cd078a0ea4006809f0ab6000c31a87010b9a171c2e986b52046105c75d465d86d203f46e4406380c6093c1258df880c7360c1248d88805b197401688cd081a0f042e380150042174c0e380631ede1ac4377908f1f3223646dd82491b81236646c824902e2352a46cc1711ab91bbe0e38e671c3e1bbc6ea48cd805a102a377c2491cd500b632e81cb039a) (ReplayFast.packedGroup 6 0x4384816885d10cb216c432841108262204060853d107621ec443888b0fd6221633184bb095922062098925125621fe31f912090cb06ec44c48559102219426484b510b6104c4318861102a21c41d9857910fd205620884130b061c6409080a110aa1984043864308f61f843f5881509592206427885090ff18fc87b487785b20dc41844865909e21442ce86b310ca14f4293884d205a21a242dc85b10ee21cc4408871082621fc25a84c908ee2182440c4cf10ff3ed442d487790b6213c42884cf1f69216e42f84cf10b6438448c485b90be133c42788ad0b3a1acc4858577082a21dc441869d1d1a21043fc84ef01ea0614293885a90ef217c267884f115a1674359853d121521ce38f82158b06085242dc143121d080e1608202909f43bc427485990e621da2d7c5810b5d213e42d81b3109e166c42e484f90b2133c42785b70b361c74359890b077e21ca427c4cf109e16da42cc87f10b221e643184bb10c1216643c8859120521fe2cb886290f31b7c20a84130af21f043f090ea90ef105420989250af218fc44248738dbe1054209857510d71f04468485d8b023c5a28ec6c70a39216e0d989190e3a16dc267887090b315f436f841508261f0c39a88630822104c88684a890af1c744b3484f8b2e1c74483480d8b4242e23c3c3e522791de615e81968eef16740a781aa8ebf122c70a45d587c60f142c485d48def0fb41608efc8cbb3fdc4214015802a2732101c0150405183e00a88e48bab005442745d3802a215a2e8c0151119173600a889a8b8f00544514499802a12620d4c0150351152600a90a689c700542a4427d802a09f21fec0151e51024e00a8092874b0054852435f802a3cf21a9c0151db10c4e00a8d0e85df00547c64277802a334a0a7c015029d099600a8276839b00541d241cb802a183a0e4c01506a5071e00a826482a300540a841c1802a3c520dcc01522a104b600a910e823700547f4409b802a3d9204cc015101900b600a85d4804700540114027a02e1bf2010c9c1036625a200fc7211cc9006e26580dc802b007c04d801509c600b400d8021191e007c271802d01322172010c01f09c600b442e8e5106ee23e41be88ed05aa071c0e4821f06ae160c44880db1faa028c486876f10e622aa00dc01f09c600b442e889310fd005604d80150036217200ac09b003e07242e981c7002a006c48b88ab191e1e1c0dc821d043e0df447c8357191a224447680db05aa028c3b7890d10ee3254484401b803e00b41e18896802b007c44f809b031a005400d8021023616740138881025a3fcc0ad8d810a7a2422013c5a5122e1b7c1df801f11ee23740ce85c70392174c0e381611ca241bc1be81c106ae087c47c88ed0d621ddc3bc889105aa1a7c798874101ba01f40e581cd0f7608a401341cd8afa0efc3af87a51076066c17d8ce302063e420e5c01f0392071c6ac8df91c4600ac021805e8237007c43f80999ca20df41bb80988137005400f83f10396026c08d81bf191e21fc49f88f71ca20df42be82ef22da0d5c3fd82b3004d026e0e583f1013604b40dcc01f0392071c0dc409b803e072c1f881c9038e026c647821f1122438204dc1cb07e223c41e480998b460fbc00f88f70ba217342e98e510cd20e048198716802b007c00a802d01360264435409b802a026c00f802d0392071c09681b9a13a1e1a096c01f0b463fcc75f887f1af60d04728409b803e00b404d812d11f20f64455906310b904b600f83d111b6216a04dd12d10b1005600a801f079e21e200ac09b003e138c11e83cf0b9a171c00a80210ba6073448b812d06be1e1c0dc888110d606342ce88dd03560f5c47c8d7b094e1ac41a0831302321a7c32e435f803e07240e3909d047a026c096801f09c623e41eb83d911ba22ac6f3886a825b007c489887f06be39441eb837711f1026e00f84e307e2046c647887f037e04b200fc3fd059e0ff42e885cd0b8e006c00f8c67120a026c45586f7122e0b2c16288cf0cae19a446e80c90c8236a237bd0ef191e026e633890507fa17442e681c711e240ac04d9063019e032c33488dd0cc6240448984bf000a364c16588cf049e1c8437b8e809203319c1fe809b0e32245c2e89063120a2374331902b0196033c05182b10b8e0b2c46786570a8e12ec7ee8900990719042b74c6798ce43bc08d4c679906323c1fe85d10b9a174c7f99063205a05043348c668adf12fc2b78e5299070ff443f811b11271c6404d878690df0f1c706485386ce0ecc13f8f75070e3f7a1fec86f039621741fe8852839702640e5486f813221ac641840110a7026443785d10b8e0b2432b88530c8200244494c8399060f0473c4c83813221bc2e885c70592195c42986410b8e174c358916b1d29313e1b387fa986f0fac66d4c2f83ba31724e6cf151e3120760f1881c926f182402c844491f701f406940498de2012202dc05b1a9104de152813691e7028c82d48ef8026003c0ad48eb859643ca472c18f221e3c4a101c3e5045e0a9c10183cb11ca443c0c78c9891cb0f2c1f2822f1e263d2484a48c98b3e2322466c5a3218d232e0c68c36919305246624819856a2062462c3c91eb122f62c48f2a917317847e0451f873e147a244c489216d0ce6325833885eb0f5c61742f1876a0bc2128c24f05e907b61dd8250838b07140f645fd98a217f245ac387194d)) (q (ReplayFast.packedGroup 6 0x163c20887ed0f7a1b7c49e8881112d104603584bf0955103e296806a864b11147a6816580aa3f8a035c7f902ca24d40358527127505963fc858b1282161c035893b125e164c0b28915078a174c38d85a31ed6230c47a832511fa09140d88894864b105420886bd02621edc76441658ff224bc2c58941064a103c47e87f900d624ec35e81650366230c2d184a708fe1f22253c3b10ff2069447387ff1d5d11fe3fc806b1276164c20a84110fe22054285440f8ff206ec44a8789115d0c963fc836706c20dac47a88fd118a22520b2c7f907de22ba068c3e90d821c5a035c7f90b16250403580d10e3624540b283f5115d0c160438ed4838f13842f941658ff2162c4a080d10e3624540d988c30e1622da068c7f900d6167c38983e3122a4004457406b8ff21b1c47e806b02ca23d42c589410b3e034449a8881122a228c207416580d614442cf87f90b1625040e38165126a161c64285e9114615244618629031a15a20e3c7f90b1625041e486bf0d86167c1d883bb122a235c2e883e30e36156c62c81c7094e1bec62d82cd10d905963fc858b12820f2403586c302ca0c142a481b90bd21bec38d8324860b01ac3fc859f0b162504182847e881f230c0a188b2860b1fd403587f90b16250420884130cc21c0c313840f125e249c25d853d095222542cb830482cb1fe42c58941079201ac09186c711fa1ae43dc816509de1c3438184e30cca18bc2ad88e7075221b41eb82d306660d841b189151b362252277c06b0ff2167c2c5894108ff3d74192c915037622540d983058286230a0b2c7b90fa61fe42c58941079201ac09186c711fa1b0c35c8549037217a437d87030e36245444983d1034a022489b88e710da07ac37b88d680d71fe436388fd0d7e1b0c2c589410826236c49a857711ba1c0c035854901a223d41e48c590372138c46b86fb0b120eec31a8927010e21b423f87e90f2a3b5446788e720422452068c577076e0b54350835d020e1ce4277406b8e061fe449a85770b1625042e1862700d61ad47b188d080d71fe4436866511ce24bc31786270e1a162c4a084130792138c37d840f0ab6249c1d484bb00d6034446b83bb010e190c23c83251da9034618383050ff209d462d80d102ca060c44a48dd8ff2167c2c589411eba2342467c7f9119d236e3fc858b1282167c44088d1922a233e7f988af8366230a451c7f90b3e162c4a0888111451ffe05c886c8b171fe42c58915115e0fbc3ff893b116f4404459c1bb11291ffe3fc892f0ffe22be3fc88c30ff2162c451c1b31229227e33183db2161162e3fc889f1276162c29988948fff164c40a87fe8b171fe444f893b114623f4457858b0b2a3afc46148af86ea1ffc455c12303111ffe2be8413082a1b7c3e0883b077e1ffc36686ea91471fe435e88a31186165409887fe91471fe47f9892f0246164c3ffc57d0dbe105420884130ffd227e3fc889f125d13be20a810709dd227e2cf83e30ff2227c44a81b1118621b46288ffb229e3fcc47388fd029a0d8c1eb857d0ff2228c7f388f4914740ac058802301461fe420884130cc6228c41d87eb095a12d425d89270126037415882cd107a235a451c3bf0afa1fe47498df30dda1fcc49a86990c6a235c08b82cd03c6393a44fc3e30afa1b7c3fc841508260934461859710da1f0441d87d5225223d2406c0fd06d23b9a0d7c5a102a206ba271c70309c5072e7f1880d00aa01dc0e580c2911f1504447489b8b1e22da44bc52d0a6e24ca447c537111d224e3fc835706c20d9c1b588fd11ea319444a489182a233da446c80f056633f2255c4110826163c2554887816a02c4011488584ca3fca2afc0b50abd22062c385d2904f168c2ea481582463fca3fcc815104e1fe44408539123d2206293881490d312d42db4815902a1fe443488ff104e14bc487486990d221c62bf901a90d3026449c871d0b3616cc2db8581096a22144924861899a3ec242fc46b0059209e41388150ff2217c47f8903098243bc442891890bf209c3fc80990e3a259c2db84b510be221448d85391249217e49c8539124121362c1871f0b65209e2cc85810b6616c426688150e3a217a40ac84d102a21844268871102a06cc459902b1bce028c49188df0822104c30e84bd0cc63a6c41384ac909b166c43885810a5e16c4266884d10d240b40d98850909b21c42a1884c90f7178c221cc5f0c450d1e8158347088521e62668fd690e31fe440a891b05fe167439dc5810e7616c2431c423004510fe21e843f0b82003c21448598a32184c18e4815836611cc3fc881510b221ea40ac473110221e44318885102a21c2440cde721de06ec2bd84150822104c440902b110a028c474889912620f4c15b8663205a12b449e87ed0b261ef41c88d2091031fe42608880910b104c23b48818976247243dd0ef118d21961d0839b04f9216e31a8ff490b3104c45788b3098211da42ac2b70766213e25d88868ff3166c42a84cf10b6213c20a841321c21acc42c88c7117615d4060869d1082210c42e87f90fca22cc277863f032611fa42cc855099e166c870902b1fe6028c058887b10aa3fec26786b310b6217443282650072062c1ab83b1110223a447088e30b262162440c3b10822104c0d287c90f961fac75388811262221449448819d1a2202443c663107d21ee81580a310aa166c7fd84cf0d66) (q (ReplayFast.packedGroup 6 0x243e0df890e911b0ecc446483f877a0ad441f4915825a3baa487c1bd121d244e15a8682921f376448589fe921b08a415a8d20921740ac7f980b102a2294c29f841d149924261e883d316a908e6237823882bb0edc0ae48c5918a3ffa483c2c9078632da3a8c7510cd1179e2f3831a8ea308cc3a842af817e0aba482c37f0445240e37a86490e5524063508af08a3b052428e48ff8bbe325a447d00b111d23f62cf8c2a87330e6477548f99e0e430c380488f911e19a247bc233013523d662f889a91e33edc28c48ed84e617ac32a48e988c600d4310842c9137088c44d821c91cf077410f48e5891a09c2471c59f105a200469148e1803a004c66881ae91bf179c27848dd80ca062a46dd0bf0a2d235e2e090568acb159446248d19c9a233c73e86731d01233e33786791cfd13c627882708c77076431d8eea8bd709cc2f5826c918f3d2432548c599860ea2461ca9d19c522ee2c38d3e916f167c324864f11aa15247ab434d85b20dbc1a648b387a20f4c4c646138c26181c231470f8a921c3a452c703114922be26e851700b23faa456c3d107a62d32454c1511fe5229e2c48352914b0ce42a448a3839a171a450c51b0a2e051c6a4489da05621660a185a110b23f4a44dc5e50c4522661178c36912f00e40c2411f8072047a040c08112aa03f44d44895897e130c4ec489388c6178c216488f846609ca033c22f00cd222e2c78dae910717042e285c305ca3db243ac8d501c521b6316886980ee11c2433d0c5044121464ed84b913c520ae2ab9092818325b44b280c112e5205629b854112a9192e328864b00591a6e11788668c37076c13845bf86fa0af40ec8bd4835b051c0d6458b828e0612249c2df19b50a1e1cf8c511f5908b629b8ac884570f640d041b79f6e38c204bc0970b4a3ea47878980835b04f4011410392a206dc4b44101843e09b413885df092503e61ad8100812f168407c83eb035a440475781ab017605340a885a5176206f44a982bf078608bc86c83fd03b6252431a826d00fa025c4a882f70fca210c7798f0312b503e68a785a10b1609341e1900507c20b2462881ab1d461014091814d06ae0b241e181bd1292252c4a38f0312b60b5464480f902061b7c1eb83b71de620ec42187af0f76208c199832f044e08ac116828704f61aec1fe81c50c6a186c340458ba05a376226dca77184229f210ac719042901ae035858a851714dc59c41d18c7a074412a40fb81f616fc2c5869b09b61aec14547ff8cc63f223fcc69120711fc6327864900591efe3318dae8f7b17147b347b98b0216ac2b447b787860b2465847398b02406a397c7d30e4f0d840d247258d3e1a745d3441387a6104a2f9c7f31f9620aa035c06b1941071603581c48b7f01ac397458b80d616fa283c06b0e49129e0358726880f0dcc203839704010bc675386df05e23e22209c3d116a1103e1918c550a0d10262c78a7085df0ef464140638812104c207895705de27c4031858a881f104c0de81bb094e27c2031c7b7037a255c204902b0826018c2a989c7081e0b422a9c3ef031a0f14841871b04ba0a8c8129000882710242a989c70826162c2a9c7b70812154c4e381bf082727c420985f28dd715d4813456f8d3e313a2a9c98513e61bac4c289f30812018c4f8902b0aa610042b78789137226444cc80a300c60ac41eb883d13c915be4f881bd12ad154e20489f3130a0ef4320806305620284330856f13c910262a98409036a25ba2a9c96f0aa61ce43dbc2c900c51ce64b7855313e626144b781b513e21bae240871d0cc2018c15888691071154e0d989c680c71bac03189c70aa606cc209896e8e1b1fcc76b91368dd7018c4e385f38376255a031c5530e3a10341bf85531d2e0f044d5871d081a421c4c2809913e61204868860d07c6166c4ab81b101fa25bc34f82811f2631447a5834109ea23bc7a08f0503d23f0c0318dce8ba7327471b455393e2154c2c5c1bf138d154e78189f307c627c40de89571d4226ac0da896f0f1226e41ae82d51912142e07a84ef86fe062a255c74905ed129e04c89c688ff0f2c13e44158c1a02fc39182d90b9d104e20789990b463afc4dc82ef13e60d841d981a50f961f3c75388230656277439d89e50823187425e8e9a85df168c75f83ef18a240ac0c680990b0609f438c89c71c0a4004207860d0b9e13d4061807705dd103e20789f3037e1022207c35f0826103c34c869f0e5a26aa207c3b10b463afc4dc835f081e1bac42087a90822062a209c5a31d7e26e41b083b113ca104c4f58e9310821ea41be89ab05aa229a209c35f084610744ee89d308ce12dc23b441181ea044417e89aa881f15f44f98571081343bc4f843258c260c92122c60908ba10f2035c40f00d606d444d841100d606d40df840f115a0f8c42881bd10ea15c420a84130f86154c3df8791108a091446383bf1de637cc74988a50d3222ec1bd90e51d422be445082cd039e206444e4245882201ac0da81bf081e22b41f18851037a21d438d83c5081240842058245114a228416688a9076e0b5444e83d704521f12208c06b036a06fc20788ad10a206f443a86df20ce231a207c06b037a06fc2b884150826168c81580a3081e220c445858f08221fb43de86df11322204447440f80d606fc816840f0a5a243a207d02d2056028c2d1806b0ae21054209840f125a) (ReplayFast.packedGroup 6 0x25344a888f907660cac42187e50c7e15e449c913312a5247607686fb1bce23e44d58a4f1426288c4a08de7144640ac48e8a50935703b437d88f91356285c6f38a2707a640ac53389e5814620f24d5c0ed0df623e40768de71356283c42a8a18935703b46f383b30656210c3f2863f0af226ac51489e3810e44ca4d5c3b30656210c3c8863f010e451247cc8f921de256a47cc8f9135527761b0913691f323e48778a5893b3164c23384bb19b123e66f390ef143e28c415c83d314ea198c47c881f13a73acc4e3d02b01463f223c2c7851da9259604f80d48df7274c4e386fb1426021c37289290af21fcc4b288428df7271c37289290af21bec42187e5036627dc04391331409274e52789cd8366280a4e3c91f01d926ae8778a6e92830adc15a8a128f0b1e1448c427d879209f248fd0ef14b206cc50644ab8956247a25bc59308ce12dc82f491b8b42246a49acc4b033503b64ac80ed126a29b4539819f15020f8c2bc863f059a0f0c2028357196e3a8c5248a3f196a1a7c42190e90fca064c899493592b224d407682c714da28743218f03150215e40438a7322661f9442187f2926b28745178a6d0c8615ec1dd80871daa1e4c3e38940923b028c25d8c688eab12ec2cb893481db2ec44dc8bb114ae28bc15b89ab14da03b454083b3109e29ca076ca57109228bc5398663097640ac05183ef0b4631447f9818d07620f2c1e982b70eaa1a0c48e8635147e0b2c1b381a50f923acc149822719b603b41fe4755903e20a43f587d30f7e06942c98c330ea926ae5d889ab1373418c42449ab945e287453689ab1416295c1e982b9045240ac53980a30cc63ad447c49ab833a21224ccc579223d26162bf84fa882b0fbc0509001031a316446a81210829247651790e30c3224724b7c2c11d49065e162819692cb1f948998a5089270f2c3278c2e87cb08bc1f2849292af12ec4a94955948e0d84528494b8b261efa4a0d13314e524e604389448f471e8c3df45e789e20e8c2f34355a0c6282a17bc3c705ed0c9e1f48717064e0d5243ac7c91d663f221b7c36f18ad21be1f7818d0c770f2c31d429584de0a54380463b85b221d224ec2cb0c75115e24e823110de115a48fc5a307de31447f9902b031a0f148418283054641c2487cf2f07e90b5e16c83e905ad22de16c86ad021e0c6a228c1f30e421142087c117021e053c4438fe290eb206c16bc36f05ae06e436281ff1e890fae096860f05be019a182c3e9127109d613a8b0485ef076434d4275901e2e12080c1bd05ee040413a908d12a10bde17b81bd10ea254c08088b71bb216841f58eaf112a0c144ad48b7812e2512182c305101d2256841829d1e0508de436823708e121d617b85a11ff6040217bc9ff036a06f44a181b5037a04042d282f7116e283217bc1b5037a21d44fb86431fb2021c42187e505ee150243ac10110ea06d40de8101140a0b1c506863f11a6210c3f282f700fa225245bc3c50e3639b44c048959bfe0f0c11785eb1e1613c432a820b0c4e41e243ac71b02cd08de11b82a88ba302cc05b802282cf0fb42cf91390cca173438986bf0cce0f2c3f88c2e82070f2c1f682c1045e202c081855b00063c4c31a80911d3e1c0407181e50d4e0732081c3ed058208bc45b90911d3e02440f288748203243c0b381010206025c2558993123e17444f083bd02da0ad444a904913b124ee34f911a85df198c15a82ee8203059c4878275229e4014051892f020206f45138a4514ce29bc486ca1711170f5c41e4275837a06d45014167921e059c04b85a5130212ac13a456d837a251a13ac097037a251413a895a89570f8c2cf81ab029a40140c683c50e360a0c7ae871305461afc68b42758ada0ef432286ed10861f9404382f712a5059e0b3890f127624bc08081bd146228a413a8a0f060b18fc2554167921e24bc487893b229e40140518101037a059c1828a4b14ea243450f43058c7e222c1de8fd910861e44182488b9432222c7f6493f898624361eb858f08ce198c486488b8cc6222c41d4101a00a0f8c2cf81ab029a221c8a78c51105a0f0c16688a903b6040249dc93b127b06f47c2493b921e24bc0de890f07c624ec0da89fd141a0efc26182cf1d4627ec16a835d1912064c814493b8ada0f8c2d288fd0cc206d450683bf098618fc729883f056232bc68f493987860b3488e4935856a08a41ed84670cc643d2499c1b513f512ae04384aa92630ffc1d4492f859e3c0a194c329052d17462b585d11d6d24b625f8ada91171fac44545418a822812495c53f0a82280246fc8af1a92145a31dc1d9025a3fd446f863a925318fc3218a1e924f18fc3218a94924b0b3c75148f18a8214fc51241e7825a1fc4139827104663eb40f3802c85c30b843f8439391e2145a0cfc71b033d0ca619483929227102c067900491f312ec48948cf807223e233dc67b119d20361db880c92470f1c88c477787ce1dda1a1c34319f11de61178778862b0f9418a42f587de0bd241ec2b51079094636f825092430ebc8b041998896066248fc09712fd1bee31f8cec8b2308c41198470860f163c2c88ac684eb3fb45184121a0021afc36180a107de06341e588a902421fc437d82af0b0e18bc09a881b060e09d2489c663122522a6048808b11512476165840e9227190c489491b82a206aa48cc3af21bd245e34f869d1475)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c1f78ca2840713e417382eb04062c1c3868b8684ab06cc3c490a3109a2ba2105cbaf162a0bac4468b4684070eb415b88310f963a9c1958b4119ca2f3a081c10304a9043e6af8022820703b408781e720c60fb42df81b304062bcc83181031566079c1e5822f07da15940b3859f157e0cc40ed82d700fa022c0d6838915de3fac0c4870304161bda1c4c63b0ec633fa16bc2c107960e22101c3ed04060b5c559420395d212ec23383b10af6079c55f82c1045e0f2c16a852715de161c10187a50fc20a5431a913300fa064c679826c852b0f2c14a43899d4a3c4c48180b310d50cc616083cb0d36317404586350006240a16bc80b03e1080e3f587af066107c6160822f096d079e1f682c1045e0f2c10180b70c1e0f947a481e7040a199c37b410f81da043c0f88389168e06cc16b8aa2871307c41d883cb036612a48168389156512a6254838905af168c8158ff307de314405881390e9a04b416b4389856e2afc57483610cc60e22254cba315660bac5d5902b034a164c05187a283e313e41d8857b05ce0bac0f88b7916a612ec0d98aa3205a40ac7f98b830146048c2c986bd10121ec43da87b30fc61cd43e68daf07f219bc87841f185ce0bac0d982b707620f2c41487cb0f9e1e9c41184a90b3e40b455f8ae905aa18ec25d866321c60b2c57786830c32161c31a87010d320bf417d80f5039e162c10f81f1105912a616584a90b4640ac7f983ef0e9e3144058813904ca04b40ed80dd043e118426844a9876220a43e487af0fd62afc5748af308ce12ec33185930d7a12a42818808821f03b43c4871f0ea20adc0d98ab306e20fa4087471f81da1c7c3a8c1b315451c7e0d982cb06ee0adc1b38e3b076220a43e7882315d2198c8718e350c321c0c718463b820e1c7a1c4c2cb03b20df43bf8e350c221d42148c59704af02ac3df410f859618ec0878ce884ab03b441b829104aa418c85142558af6021c15c86430976119c23e87e90f2a095c1c48255039e1f8c41087d30c860ae489b868706ae1864162822490d70b14069472f86ce44da148c86b0b4640b48158ebf014602c41d88291160e2cf458d85930f7e1cbc3fa4291876215ec81580a307de40b42d1818d08ce021c15c864322661f843f487e50fd61e5476a825717060e442c982910f8636bc5bf84d70cc2161c2b483f51d3a11c2435d0a3109b0ec42bd80870c8644cc0d987e915461e5476a4837909a418c41b484d81da20dc2d18ebf166e2de45e184f9010e190c8a2878f0f96277241bc1b315d120a61b381a4894f129c677474d82160444011471f8d420bf2198c2c1045e0fb42c986bd066207ac37b88f3054d16fe160822f05d6202c25bc5bf1229043e165810e85af0b2c16b43998a92071a16bc1d906fa0e62157c0871649043e16b82d904663c22076c0ed021e0abc25b895089b3166442644b781321c744ad863f0b72196c04e89391b390aee2c1871f0b690abe25b810f01da0abc3a682810146453c6f382bb14ce289c5228a6f1ffa243215dcffd0e9a196c3a68281016216641f08c5109021c7415d84d88e9b0f842cc83c50b061c7c48985b4855f3ff43a68a17013212041f190d10e3a196c53786bf12ce1904534869d1d2a197c35783c10b8639b4157474d8132196c3a682c709b324a438e8e9712ce0f0432f882909b11d3604c874d1252196c24090d10e3a02fc4b385c30f5a0b3c74b83c11053245c74a474d94ea287c5068755146109fe043827e896f043c0768ffd021e03b425b86fb9bce1204868871d0c1a04cc36482cf20b1136653a8a1f14f6290425d89290e9912de08780ed096e285c04c84810e3a29bc33086410fe6210c41185b7096a133c33f861d14b512de25b86e50cb61204868871d0c1a3ed4267892905fe18747e78e8e896f0264240859b14fe287c53a8661125215ec04391330fc21fac25b8a650a4e133c3598a7a84ff203c2bc85a6822f1364435410f81da1bec41b827f149e25446f38a2714ce198c1e982b70b3a06348158ff307de028c05a80b108fe29bc2be856f146e0f1c0878a4506c21fec34c88290d3a054453481171d5920a61e38a6b11de056c2dd80ef0a4e16442b4857f14d1043e1e982b70afa15bc51b83b1066a089c14987990f3a3a9c3e78e8d1be60694534869906ae043c884427f84fe03b437d883707de11fc5288a59093b119c43f42f590621f2475987af05e909fe07686fb04fe20dc1f7847f12b6254c4ab863f0af20ecc19588430fca43c2207c3610ff50a462c9914284ff03b437d88371bce0fbc23f902b1fe6014414883b30af218fc1958843108e1f943e99113076628a415b83d3034a09fc1ab89551472052c1e3849c8523379c1f7847f146229d41d8866309760a44532861d1d36207c41487eb0fa612dc0d28a7f06c2453c52542918976379c1f7847f1462198c15b902b0762028c2ce8447099e1acc14890e30d06186431a82cb11a2395420787030cbe38e2148c4bb08ce198c15b881f10523acc3f587d305221efc25681a50b260d847a948379efe20dc48f8a4f0c7e15e446988430fca444c5284837923e27342cd83b30656210c41187e510821ccc31f85790366281442a913311f201f411782c101ba133c17f861d123a20dc33083f71eae1ae477586dd0d3e27ea48ec4c10c3a19fa47cc1b313f11bee07686fb123a) (ReplayFast.packedGroup 6 0x6342c482b9229e1e240a78a2f14e60f4c3ff879d0f9e0fe41ab839d07920b640ef8335062e22dc11d904c80d706cc1f8810305720ec450588bf15460f4c11486930d362afc03583c911761a245748aef0e4e198c2bb87c90f961f3c759876110461ffc1478565014602a405381ef06fa035403e834f05c2066c31b863d071e041407d406b83660ec415c8a0b154608a4349869b157e0fc40818ab305aa0d6411483d3117e0ae439387c90f961f3c75987bb0ec21e3c3d388230a961b84371827715de2ba433185650ffe093c14780a9014e066c0e881ef00d51a6e2cf83d302921b1c43b88c915662bbc1b388290f921f2c75987a7064e0b4c13b469383660fc4081835595e614bc56b84170a4e2bba085c3710792042a0c1c35520c60ae4559836703051936356872c8c2b13e42df8b830a4e2dfa2dfc2b90ffe306c2938c1881a304cc0684565896a132c74d861d15ad093e2df824f0aca432a2dfc6830acb12f4271c41715ad134633189c6896f125c1a9c42308da008a19bc4171141071e19b86470c9a228c2a486a7038d0cde2c48f01066e229c35586670b8d0d460a4820085430ddc1a842058156198c6938ac31f9106e63538353039a3d1479a8205037108061bb820083070b141bb82a11c75042e0858182892707dc1628cc1044608742f281cd1e6a07243c3420184020e5c0fb82c52282088c10e85e506a511d62ca859718350d4e2c484e31e6a0722030c44700c10c5603e886a822b0e1418a410b87d2162408a810b06e2315c85a86150d82138c1c284e70dfe0d4c382846b1d310e761b38a3e870b191c32681c886df187425e8686869f0ebc3c2430f89c61c4a171cb8f04621d3216ec39d055b0e8c16e82ac85c31f243e587bb0ec21e3c1698934855f07040c2429581621d340c1420387ee0e220f2c3b306b20bc48a3410382062f8c07681e515c2080c1d883f716e20adc1e9902d20563fcc3c48c110146048c6068bc10cc60d847674203966a0ae41d7906320561e245b880a3181a13e45e081f18452198c149879d0f9e1c9a0f2c103033a001a0b3c37d03e2042c491410f8ed2066a081c10317d2059c076820303ca043c1178bb505962fdc31f857911a6210c3f2913300fa064c7758b9305d63472087cbf703ca2ed45f48b610712043c1578acd06fa165c5c9820b8f7e3c8c65a41e597d21e241988377159a2d842cb82af07b60d3c3df416781da040c0b3820281c70f2c117826f1d4a0fb440581e501c6199c33288d50ab60d4a0b3c16717d212ec1058bb507960b2c14a822f07da3174752849303b201f45c982eb05aa09645f785870e021a940e686f721da083446842958596059c5f484bb08ce082c5da83cb16c2198c087835706fa2e4c1db82d505c60b5c5f9902d0d862b342cb80ab095e1fb43d3827717de161c38088f705290abe05180ab20562b320b3c63517d212ec233820b176a15ec1e582cb00060abc1ab837d17260b5417082e316c208bc83183ed00ce07ec56687f10d2a0c3c0b38bf2861f0b54764876f0f62028c3f1903f10d50b8e16a83d70cc60b5c5f9859f205a2b342cb80ab095e1fb43fa87a70eea09dc64881a085af1af416b42e18c9e19241e586b90a922fcc16b82e116c10b5e2c983d70cc6426c566902b1fe6028c09184af0fde0cca157c6350596000c327864917d212ec233820b176a0f2c157810f045e418c1f6806703f60b4c3f8856705c61a54175830f02cf167c0b38f570dea0b5c7ad88c4861f2b345da8bf30d7a04c43b78de101460c3c0af410f97d212ec2338b61021e0f5c3318acd0b2e02ac257834f8fea1dd41a5c8ab03410abe31a82cb0006193c32483cb0a922fcc15782e180ce07ec34987f0855f164c5b0810f0cc62b3405584af0ee2349a13bc3b70fb109661db8cff0d42322a105c57b07960fa43c481e7159a2d841ed8be90cc6165c0558daf0fda1fd43b087750f420684091820b16c22b345f480ab07b60b2c1bb818301ea096403e819b070a0edc14b8b9303d60dba12cc27301a60e8c11884750695082e1f4827706ee0d441a781ff05c1080e1018be9164a2fdc1de85790c861bb442187e5055e44ca101c20320c62b341058b250c860abc2bd83bb17d2165c89987e10fd21dac3d78769033603d416290d5176a0f645c982eb05aa3b2467f8bf317de161c26e818509f6048c35486a503420cbc0e68c2884172c943218be9055e15ec1dd91330fd21e541f682c503ee456c1bb821d039e179412c83a5044e0aa2101cb2516c208a415a820b176a0f5c1018acd205a40ac5f980a313b22fa2101cb2504062d82105cb2516c21e2456682038eaa2fa2081c0ed0206080c105863f096e418c25444b78c7e0e24254c1b315ed0fde0d380b9027204fc096886a87cb0d6465f433185960cc21c4c7210655082e10583ed20c608bc16583310b7e06cc55f8af715d215ec7f688430fca44cc03e81931dd63474559433183f60ddc0fb915b197a226c31083a4841706cc105410f859640ac7f987890e9e02d40588139021d082e390832b15460adc57b85790766082c27c868921f1082e3c4820a84ab0cc4732420382060954101433187ee39ba12ad0630e4216f432d90a305720b147324203820616f432d820301d9082e5518af710aa2ba2101c7211a4a06cc12a820304160df473786890657)) (q (ReplayFast.packedGroup 6 0x2544b780a50e362d840828bb507ae2fa433188170d320bac5c98083076e0b54566909b0b2e02ac5f9859f025609ac1388227073e08cc0e785ef197e1d642a487a50aa21c5c3b58eb30fd612bc33481a105260a5c33e8c5f065a3452082c02d0796194c04a896f014a1c6c40b810517e604ac1358271046617bc0e4852717de026c1bb81ff1b6904ae165802c821700b40cf810281f704ac08580fb025e00b432980951fea020e8158ff30272221c2d1802d07de314481683cb0ca602544b78589102e063483a881b026a453404180cf196504d6334890e825f0ec401680a507e2168c40b83cb0ca602544b7858914e628bc5248c47034a1f2c3e787a71046104453184cb092e17b420c84170ac611b42358a790a4e18ec53e8a3f114a05442908439114d04ae08580fb005a0f2c04a865312de029440b8589076206cc5058abf15d22a8c39387cf104610442b28ad7092e17b420c841708da2bbc2938af3114a06b412d410b821603ec0168653012a0fc43c481e7145e0ec409581a51fea32b2095c02d0f12079c51782b707a6162432980950b460344539881707ce06343e487cf1d66208c2088a630996125c2f68417083211b423586b51c16053c0e482d9044e0c9a085c02d021603ec40b83f1005a079c424810591fa21dc4648104821703ec0168653012a079c0d98af315462ba40858ff51565042e1d888290f9e208c293841109c62bba082d14d026a19a207dc3f10205039616f810d21b9020e04984b680ff0de4141406b8996036a016c92f010601fc0168161020601ac0e380e4810701ac01681610206020c81680e583a22fca041c06b159a020c5da8b2516c201fc01683d706fa0ad45f4859701561ffc3cf87730695020e016806b01061e24566408380d601fc016816102062d841ed8b25056a21dc085847517d2048c0558ad10ffd01fe072906300d62b340728b93164a00b40b08103077624441f680fb176a0bac1ec82d503de19840e88bf30b3e041438b8bef0d72041c350827704b21e943d3808300fe1ebc41783330dba04bc0958673040107be0358b9301f62ed416a8acd07b20394016816102060bac5f48597164a0eec0f882b103de2fcc0828bef04ee09643d2807d04821fac43580dd0f76028c25a8551095d07be16a876f014607bc06d41f180d62e4c07d8bb505aa2b341ec80e5005a058408182eb17d2165c59283bb122207c4051876f17e604145f781070d4209dc12c87a5010601fc3b581a1025e04ac100c161058a129c61d8d311ab2090c7d58d4683e301ac5c980fb176a0b54072802d02c2040c17581f117e604145f7831504b107c60b0810303a3149c5f7852f082e2f6207dc0e501f600b2072c06b164a00b45b080e5056a2e4c816878920563fcc5f48bf3176a028c09182eb07ae0b543ff86bd1dfe1e6a072c06b16c22b341ed8b2504520ad45c9802d077603945da82d517d2165c102866301562fcc7e487570b3e1e643cf85510f4e1dcc3f384b3034210bc091818921720d5c13b8bee81cb00b4072815b82923b1a072c06b16c22b341ed8b25056a00b45f9859517d2198c0558fc90f3e1dcc0d081231d8d00b60e8818d00d6295c59285a307de418c8158ff318a22d8405180b117d20ad433180e5005a2ed41eb8fc90f321e3c0ad8151038a2f8c211853d17dd07161dd912682b70f240518b61164a2fcc0ad88ef0b2603bc2dd81df086a0a8c5f1862b08d6162474c402d80d607440728be92056028c8318b61164a00b48a78be317e6164c0ef40e5a0c62d845f48663164a08a415a83bb1fe6048c81580a314ae2e4c07e81f1176a0f5c1ad82d51f921d5c3cc879b0a96153c37086e30ec21e9c3d980e50336203417c832f010601fc2ee81c483e3418c5b08be9164a40ac05880a31fe6453c0a78bf30b26149c5f781df08462f8a0f7c4cb0a5e2f620efc3bb0c86021c3df87fd1da9012e15a804a83a301ac7d28a56805b16241f785a30792063419a823b1fe603442b481530296139c64288bd0c8e0e1401683f50c220d320dcc5532055060e1678cb6820b1374210859f0b8e228c35f833681f7058408183770925035e26580d680d701ac831818280d701ac08280fb03060fbc2d1806b16362c1c15b83d3076240b48158ff318a22cf459b80a30162048c33186bd03722c543a681df1d9906e659e86bd06b220243d987cd0349060e035811587e2428a07dc06b01f604160dd8a1c81f70fc43c490a280d706ec03540a989960352053c4bd096101ae0d983f102060ae40359063014e142434491370f961f3c3d388230152071c1aa40a9a0c62afc5748ab30c762bbc054841715ae108425e861d067e171a054caf30a5e138a053c1b300d6418c1f88103141602a41a880a6815316241b880a9022a3c02054c3c907da1aac0dc40a780d6418c0d98af314160fc4081852715de029c05980b7040204ec43140a78366060c035c3f102060ae41d8806b2056028c05384f901f640b405440fb87e2040c07d8ff3205602c413283ef0b46314427c8123014604143a681df226e1f240e88eb31706185420b852f16d1077e1ab818a83a31f24759864d0b7d041627c82b907e20bac89b87c91d661ebc08287ff17062d4c7778b46820b306c5e18eef174503ee27c902b01460ae4054ca2f14e607c452440a7a05602c40518ff30b46) (ReplayFast.packedGroup 6 0xcd418a8d85017b40ac1be80bc862b0b9c86c852d062908d617382830e360dec1cc90211dc9065e162837d05b207dc65588071a06008c0598235032d11b61e88ac0851714b414540bd817602f418742ad87da202c1e382c1012a0ab47898066855b0f1c11782c1012a023422182730bd60ab4011434d820214b41a6408d846a02cc236808d00f5124e26580db01ba02dc04942ad816e0ab2247c6670d8642a223ac63f226501760fc805c88d7130c4a8445781b6123c0694443858208bc1e38780886b016418b439982420e644ff44159fb22a3a19fc1b506990c5620a833f04ee04840da8063037a282418a8a91190e2bd41778ae6882b06d419f8277024240f420a441f8e623f6220ac09700fe10264b9895d05de25aa1e4c18b0996006c06d839f893206221cec1bd14190e6681e8ee487270bbc5024385837a29aa1b2c80107250d56038802286a314dc547434d837a28221a5c4c312590cfe09081bf036a27fc761822c866f025413843358242361213bc277024206d454b43278a4614d45b34277824209dc81e916e862b0b347f04277824206d40df8a9a824309dc18a81bf02420c9c5a1824d0a5a2d12193cc3d205a14b45af4315837e048413b898f05db09341474277824206fc13b82ed037a2882176cc3d037a288a13bc56d024306fc13b812105da0c54195871b0f6e40ac0518789205a0cd41938b9f171a24fc58b4335a05a14b45d04315a05a0c52196c2b50ffd0bb609082ed205a09dc0df83150f6e168c8168ff302720c942ea832d0a5a2eb2196c32d064f0bbc2968b12864b168c1f78c510126132c83443158a5a2e42090c277024204040de852d1479048617683150b4609dc2ea8327059a0f0c09a81bd0a6e28ec65b8120826b0254166902b0162168c1f7914f12361d3c65981db0ca2037410f84cb088504862c28ff30b460fbc09085fd064a11ac09a832f8b96324a193c277062a168c2ea81bd064e28e2196cb0f172e0ad47ec8641098a1874771432794820bbc50843258b460fbc2c285590bf90c5613b81bf037a28ca176c277037e0bb418a87b713410c561768277037e26844bb81b9062a26ba18dc69505c90bb613b82ec862b0bbc4d342ed837a252213bc277062a0bb218bc325206a0fd218ac37d07de40ac05885a318a20c3e3a6818a85e340ac2d183ef086a0a8c74e83f485db09dc174d02d051f14b40314277837e09dc1f78925051e06f42968a54851f0fbc4928101051e294a13bcdd90b460fbc0c682e9012e09da174c4ab037a256c170c94505de254a16fc52d1d950a56099886d189105068a583710282157c14a42d78832221a14bc58d08110a3e2d1818d18e211b423584210a92108c448428784623f1a13bc4571fe5012e1da83db0095071e0c683ef0142400481581c71fe5093e2be86df076a021c127880f107621143dd87371571096e1ed90d684a3147c154424f8c8a021c63b880e81070b3c041424187b620f20f6d00b0b823c12041c2cb048207b40418b2504a2028c05c80b1005a3fcc5f482b117ee2d843318547097a2f6412783d7176a094e20c814e84a340ac120c2cb058a07b41588acd16c20f6c592802d17ee2e4c320822904820ee436f8ce0849f2fdc41e8be884831e641208be883db0b2c127906303da2c541278b4707a600b45d7902b13ca2e8a127c1ed048706cc55941ed86ce0b2c1219063005a07b45a08243075a0ac45c383d310621f2475984d1183d090e01681ed0951090605587fe83db0b2c0f6906303da0ac4120835906ca090c50e87891635090e1f98365075a012c1274241805a090458383d31e4e15ba120c3ad04860f4c41882410f95090e38681bb048613e2127ccf104871e2451741ed85620b2c16281ec809708a432086df00950906320822905e107b63a983ad2146090c32081b303d9012e12082e904a2012a0f6c6df154608a42be81ed04a20902121c7530e19090636f878d05da090208bc575022d090663e825284773d1c210885e84030bc43e541ff872e40620f8c013001e057a0f7c0cf205507461e683a8838f0a8c32c4083859e020a0cfc0511e860092041c2cb010505466b4844d1ac5040e01c8428810700b42de810301061c840bd8d78825705ec6b640e980222ca204dc2cb0cb5020e165865b005b00b40749065005a03a404a86531fea00b40748817012a194c09582710bde09ac11981510b460fbc1e5896f010605840cf809b18be32cc1438ff302960e043a78222833f453435a888f0d160fd2082c091083d03a608280e9005a10540cf40e9805a020c0b08105033e21bc1f785a3059607641e5902b1fe631440e38ff501d209bc24c812d0b220c6c37988cc838f40ac05885a305960764324864f0de21bd423885fd073215243f88f9507e9067e0a8819f00590546041814582c22122097c55b0ac20c3c2ff412191de1ada085c00f02310416016819f020a020c8318fa4820b04140858b6117c6020c0168bb502c23e940c68b9301fa0b541ad83cb20563fcc1f785a317d202c423384bb05ae2fcc4548121029a04bc2c384dd025615a44818630825f2d845f4866307022e4c08e8bef1b8e1a8409988830d6a3722082c083020a042c566914f0a662fca085c1bb010504160d8808281f7051409d812c8107042c07d802d012a194c052871b14ae3fd401683cb0ca6))) (q (q (ReplayFast.packedGroup 6 0x1d41fb8027037e059c5534027805e01d41fb81bf045a0b7c017807507ee06fc5638027159e3bcc422873710861f9442087a90d3e0edc160857101ca2adc1ae852d15a643a456581cf01ea064c20b81850b162b1409e812d0972119c664847c83cf01f40dcc4b501b90396072802f00ea0fdc16085711a5205240c280f50226066c2e888fa804f06fc017807507ee14dc5648587004e00bc03a83f7058234a40dc84dd0812037405980b7012206b4157402783ce0fb41e5822f025e1bfc37e8067004e193c34788b10ded06e6017807507ee0b04117826b079634a42cf84dd081202cc05b80cd0c1e240c4b7413f9a1619942e64075836a00bc787813f005e01d426181b8827f06d40178f0f0a5a099416f802f037e04fc54d8537096e0b2c2cf802f082e0c1c048808b035a314c1574307963213740df8307096600bc0698f1301461efc3f68ea71de6129c1e585871ffe164403b82730c9211c2132c2df20563fcc81680b104ca10740df8daa804b0994012441f8e06146a16fc02f1e1e14fc17f81bf205a0b7a20ac2cb01b91026160859f222a034c3818091011606b428d4323876643ea16ec2cb06fa0c8a071c2c107da09dc40580e30ba218d432782dd00063b6a185c08b045e0b0413b81ad06163a7a13ac27510c5029e2c980a687cb1a7c4294399875a0f9209dc3ad0275017605b805c870b04041c2434b86fa442a18dc3ad10510bb644a902a850f11ac07642778122110a097c39b025d093e0c68898842f09dc5a341b785ce0e62078c0f10635023e047828680eb0fdc090402f836a030c10b802f05da15c403a831515062a545458a8d1fda249c42187e52266064c34f852d1522232488d8a84818700bc03a81b505da105c29f8a88805f06d4017807501860ed40db837f050610547ec88410f52093c204895e849f0dfc14184150d3e2644161840d222244944b141b7849e00bc167837f05da01d406181b70962073c112821d0c32182c29f82ff0312015c78e88c9082e0d2c20f852d056a2a82258cfd910861e4442087a9076a206434f8ad3153223242968aa0836f093c0178d9b0e360dfc16782ed00ea06dc112821d0c16062402b8f1d119214b457a41b780ea2a9415a802f06fe0b3c17683150a7e0bfc0c58189022607a431081b71209093e0178d9b07c60b3c1bf840522220a141768075049e08940c58189022604340e085d102be454c3ad859f0e060be67968d9e849f00bc1f182cf06fe101414282ed00ea366c0618315049e19040c58113021a07047d585d11a22454c381817582ea002a127c1cf1b360f8c167837f080a4444142871b0ae20ed4560835d05aa062c57580f5022604340e082f90ba202343d5886b15c61f9403e824e892f182c78e835180ae0622061c02f05da01d418a8351156a19047ec88430fca15c429f82ff082e030c4f18aaa86a3419c1cf42ed836a01d4176835088f719045714415836a25ca1cfc1b512c10d4e1cf818a85db06d41a982ed076a00bc03a82170a6e2bc420a88410f521a7c1bf8189224a052455d4353836a01d476f42ed80ea0c5429b81b5155d069e08381a6842f343401741cb8ece1cba09dc3d11e7100be0df8075060e06d42598315037236142d290a30ae2085c05182ed1632021c32181df22662a6c3f480b3016e1da40e581c1030a34a429f802f0359039609d80e4842f01d46c281b500ea06fc54385a9042e2a6c1768b190c86021c0e287930f8e11ea176c07506a614fc20b82fe842f01d40df8571150e0d4c1768b190c86021c10b91330965085e58c86430fca210c7ec84a7058a21ac2c380031a5213747ff8073042d09d60c8827485db01d417684d086a706d403a84b085db132c3ad41cb99fe12da0dcc1bf036a2a9a09fc1b5092d030e0da8aac80eb01d40dc82ec80eb0d4c1f785a3037204fc0c6831509c640ac0a188c909ba14644708c6f19ee01540e58d0101863ffc03a858703a1138e0dc828e86a704fc1a98419883a0d7a1a9c13f20560d4c26e885886a706e4031852b1d2109d62c283530ad106e609f852d2056028c145851f0372106427381bf09c62f820dcd063027e0a2c296851f0ae22c145b78b77010e190c0df913316be1f940dc884304e9147e09f8ff3205602c4211826489cf06fc5914419a05602c41f785a318a20704277428ba29202d405881c102860612127c643226504fe127828b130604fc04e85a5037e276c42889c5010e06e426a865b02da3642145d02d049e148c031424f827e418c3c4902d02420a2c0df84190a5a2f1459c8bed16fa0f5c0dc8229049e308a20cc52d181d0a2e81580a320c604848168789027e06fc291841909ce06e428f8e1b0515147e59f8bcd010e0b541ae825889cf2c8c5af84e397ce163c0ef44198f122f845df81b905aa304c1ae8c94827f04fc1744335a05a0c9e2938062827f0cd4126813f037214dc2968c2316720bbc60b41a786ba43fa09fc13f049a40ac7f980b104ca069c5be852b08322d920d3c419064d04fe0d380b9058e04fc09c809301a513161fa813318d90cd60df902d1b550c5618a83351bb20b9c19a8399062a16944dc4335898a0cd417390630241134629f82fe898b0c540da84c39d8612c225bc1bf159112ce0df8ac6896306fc11644ab83e218cc792809e894f06fc5674497837e2b2a19ac31505ce) (ReplayFast.packedGroup 6 0x3634124824b1af9029e01381b70472029c5928acd16c20f6c0168bf717d202ac41e40a7804e2d84566802717e616540168bf701062e4c5f480ab0cc63bcc105883b17c61fac04a80a700362f6211cd063004e00b41c442038b0221820dbc027036e080c11c802d1756309c1b38ef3108e1f4c0d9891915e6418c5c14239840606dc11e823921de0a5c14382de852f06cc5584203804e06dc101802d04be009c0168243050e12a2121c0270485080e0db823d040608e68378de71fe60bc409c823921de0f3211cd02b07de06341d48d010989080e0db859b040608e414b885d10f90a5e0d9852703972b740e58ae4850f0d9c15c86e90c820f940c989208473166c15c86b321de12d426684cf03660bfc30e823915c6072c57542398d3e15f437342038472166c15c823d0d6643bc26684cf161a06cc55a8aad15521fcc754836e83970ae41d7857b0976021c321846708fa1fa43e98795039506fe1f7859d03b60a5a0dbc027036a0abc0db825f03662bca0dbc2af04060eb40da828720de379c0df8bcd170a3fcc8158727183a04e444387cb036e1e9c604863b083a308a0dfc1b504060abc1438de720de104c2ce81a906ce1a7c2be8ef30ade210415882b70f5206fc5a883990d660fbc41681cf052d0a1e14382df83662bd2143c3670d3e3bcc4208843108e1ccc41187d3063606cc5508a9107da166c16f8aed050e1acc30e84cd0dba2b7c35c863f0e2e198448e42df908e1f4c0d9831b154221043d4863b06622af2157c027036a0b7c157825f09510abe16f8203036a0b84837859d1bce0fbc7f9874f02460bbc2bf86b31112133415742ef85de0c6c2938b8085df1f243d78eef0a4e2f22174d15906650b8616f81b505c2133c0d9852f15b10b862cd86b30366149c57842df836a0b7c12f85270a5e009c0d98ae915ae2bbc20b849d15c10b7e101859b1de620ec42387af0fa6149c18d852f050e41bc6f38ff302463bbc5a786ef16950a1e77988470fa606cc18d88430fca15f42cd8287151e2a7c56a82c1099e217457280dd15ba01f423a42878d66133c17f425fa0c60e22101c027036a080c5d78bad076206cc55a906f1bce3fcc8158b8d12122d245d2812301461af41b08727056e198c3cb4203804e080c5d5857d03662ac48378de71fe640ac5c48413168a2e8409c888706c20adc42a87fb1736108c3924203804e06d412f8b150366080c559425f84be0a1c15fc4cf099a379c2ce906f07de1d3c157c1ef1e660a5e10f828f98be3f3a143c59d03521acc7f9813904e6149c5884273825a105212fc25f099e06cc2978aa884bf166c35982398366149c5574235899e3eea0e3c5d101b506fe5be8b85201e2d420dec4cd11d506de20885f1063506d601390ef0059068e38182390a9104be0978aaf0d3a2ad2097c69f1201049e38386c7024d04862cf841e822f0adc4ce4101804e068a072cb270c862f9206bc5950dbe045a052c6410c7e2c7a04bc027139101d60138be8805f26f483089b4804f06f40df802f00ea009c2d288490a5a242c0db4075805e16947d482e91bb1019e1ea846c805f01d4017802701ca418c03382ad012e01d401780e500ce025405282c71e260f0c1f1822f07520b4c13681cf04e618d48329063004e15c41db8297055e1a7c1ae88c2814b0f8c0524067805e01d41638f03062a00bc03a9063004e019c04bc1bd1265019e017807520c6009c84f81bd00ea00bc831802701ca0a5c7ec88450e6e0b1c29f82ff0996037403e81b519fe105c503402f80ea0f8c06b818d0b463fcc628802f0786025c6ff80670f6e0a6a017c02f024204041474121805e205420b894e81af01d42d280d71bfe0dfc4c040d7805e3b92052c1fb0149030e0fb83a4814b08bc15f83c31e163c4c4634075814a01d401382de80eb02940908075046a0e7a052c0750e360f8c09783c505ce030c03a80a502c23c0c1678ee4814b01d478182cf00ea1c6c2d280a501ae0a1c26a80c5032a369206bc02f199e01d2061d083104e4004072860d05063c0c7f9902b038e0d041a280971e5e336c12f8f62814b01d438d85a5014a030c4c04075837a1694170807505de035c072852d026a14fc530841709b5035e1708097051d01d61778f85060e0bbc17080751dca039416680951e26432441d87eb0a5a0cfc2cf80d7036a34aa06bcee501ca31c423281b50a82163c25f8663095e24ac05180d6860f0a5c177cf0f05c300bc170894701ca23c429b841714550b8601783932056028c18383bf02420b8407282ef0a7e14dc50a841714350bbe29686df1fb208a4177839c85c30e4c81580a3060e00bc1704385870a3bca183c121005e287c51883b504520ad42968a7f14ea453c2c784bf0cc60c1c525439d9076331c538914f148d0e4e017909f052e06d41c9893c870b331c41d434d8452331a183c2d507ae34842a88756840b0f6410242df837a01d2157c1b51df10a5e0da839c84d7095c3b8825a84cb07c444b422d80aa034a102c2b5040901d60da807481cb06d407282cf0459039601380e520c60d32072c027020206f4072852d1411039601381bd00ea009c08081bd045a0a5c781902b014603942968a7f070a082c53840e5804e0392116c027037a040429681b7837e2952072c101037a14b45164075836e04844fd4027836a00bc03a9077005e)) (q (ReplayFast.packedGroup 6 0xb2416182b110e2164406286410dca163c2c0848107c6121c2cd866103da02fc0048dad22ae135c32086df132e26544af85750b2e234c41c883b09361f022c8c6e50b3a0a041f087d119a231bc7cd85911ee6196a2c8c6411b3a064c6e9458f8c821b9432d809d1b3a34244c9458d8b8231d22c5c6410c7e2bfa23dc92708f62a2a2c4c6411dc61fca2b8c2d5107626443dd82290a8115466de81711aa90fce16a80fd19710b6629a80ab0a9503ee07d82de828b15440a2842d06ce0f9416c8179005a0e7c1f98849031a0f9c13d87212056418c21981f3014614d42e48723107a15220bccbb102f215963c48fa882f3025c1b08544828b05140b0855106d60da41da8565005a1c8480086c5005a07cc0c6801507d20b640bc90630e46402c1b786411af115961b58096898f00b439044a18942131a048c3c7075216ec40e80910ac915b612b81b3083d13fe33d88d10cea19f474441e3878e04140f184fe8acb0e5c6264563804e15861d990f8804f009c3a94083804e020a016c027005903b601380ec824b009c0924555804e327a2a9c0270b790bae01382ea8aa3009c6234509804e142227cc02709f1153e0138bca8a97009c5054549804e28722a2c02713751506013899a8a7f009c5834537804e2a8a29ac027145d14b60138b86898f009c263452b804e3052291c02713bd148601385448a3f009c5a94519804e2e2a275c0271781139e0138bba89cb009c5da44e3804e2f3a26dc0271809134601389ec898b009c57744c3804e29e225fc027178d12e60138bee896f009c5bf44b3804e3092258c027167912be0138c1a8953009c60344a7804e2fca23ec027184d11e60138ae088db009c55f446b804e2aca232c0271599110e0138970885b009c52b441f804e2fda209c02717c510460138bd88813009c58a43f7804e2e721f5c02713590f960138a3e87ab009c5d443c5804e2eaa1dac02717250eb60138bae8757009c53e43a5804e29221cfc02715010e760138a628733009c4c34393804e2c6a1c8c02716810e3e0138a928717009c59b4389804e2cd21b7c02716490cfe0138b3a8653009c60f4315804e2f0a185c02713cd0c1e013895885df009c4fa42e3804e2dc2170c02717050b6e0138b788583009c5b0427b804e29ca135c02715d109660138ba284af009c57b41c9804e302a08cc0271801043e01389d48187009c5cc40b9804e2da205bc027165902ce05b8cbd057a02cc47f82e104e2086406140b3857a07dc10f810f0ef232f405b82bd01660f0c1178eeb04b2456c13380b909aa07740ed8257017213540fb8eab0232431422d81c921823efc75640819f2e020205cc0b9099e2122133c2ff01723b4a12cc2bd03ee111c0ffcf33043d043e05b8cbd057a02cc1e18779021e07740ed80dd22b62ec40ff825781761dda0ffc1f703923f5c21641c98cca07247558d1303fd043e15e81f7043d039601380ed037606c461884bb158902060408dd4816f1de465e886d057a07dc07283c3078e099c10f821d1f2a0ddc08780b7025a2c2c31080b9073619940e681c909ca197c7a7859b1091043e3bc80351f5d039615e8cbd0ef207dc11780e5016e0faa072d1030d463ebc1fe81db0fae177c10f40b3845e3354752405b939600560878bdb002a14bc5fa4015821e2f6c00a853917e100560138bf70b32445c5f2810f09ba2fac00a86c302de146c8608b6302460d1c567859704d50056013810f17b62fdc2cc86b30c3a445c5f28beb08ce12d42bd8015164e3bd4072865b010e11f43f48769033603d47568ebb0bda42ec6ca4015804e2fdc4b385990d6613742bf9117021e095c6f383ed0582016c05b80b3019a0c7430790b921823d8436386bf212209c400a8ccb1d59016e160822f222a0a9c381805b2181095e0138bf712ce16643598beb096a137488b8be5021e2f6c5b1866304b22b3c2cb80ab04ae0f6c0d887f50fd61f9c52c87750f42207c464825b0d0a2edc1b281232172061c090831d172a32046d083b704f60ca212cc10f17b6137444e854314b105be361897c821f009c5fb816f0b32133c359810e838f166442e410f821e296429e8bf082df0c1c5fa410f804e2fdc171810f159e40b41778bf4821f009c5fb82e30b022f942b58beb062a043c899863502dd043e013831517ee133c171856b0b0215fc5f8830717ea2fac087859717ca1f843f487eb0ed2095c67f8b63172a0b0416d8277038d05be013831504b22fdc26782e30ad616042bf8bf1060e2fd45f5810f0b2e2f9423384bb02de13ac23c87e10fd21fac3b4825719fe066c5b18b9507560b041858ea4862b009c5fb84cf05c615ac2c0857f17e22fac087807d082909660138bf7099e0b8c2b585810afe2fc45f5810f0b2e2f9423384bb07220e2c12c807d01aa037405182b1058233645b14259804e2fdc267838f05c615ac2c0857f17e20c1c5fa8beb021e2f9425d85550aae3184048808b035a062428c818506ae10ec3a68259172905be0138bf7099e0b8c2b585810afe2fc41838bf517d6043c2cb8be508ce05bc3e187690e6a095c5b182c101ba01f41858cff1729043e5f284bb164e3bd4072865b010e341489990890fd213ac0874307804e2fdc17182ef8afe149c5f842e3804e08d45fb42e18bbe1f5a16fc1d9078e3bac171905c855f0e5483d42978562) (q (ReplayFast.packedGroup 6 0x1f5c0f183bb1fe63144788829b103619a462f902b10da060c2fe83a9044e15ac7a080ed061a1c0c49281330d621984167839d081e20ec42187e5082a18fc005821f086609840dc44338c7e0f9c36590f11b9e03f412c441589d6331c1fb440f9fda1f541fb43e78cba234a192c01306490eee1658ef6873b418c1f08925042e0e748a7878905c214cc29a439da0c60cb429f83e1017e0f0c20283570a3e00b429682d5191203f46588534865b418c016832d0a5a147c3f9839d10820b543d4869f06ba322440680f509de14d2196c3e1124a0eec14a802d065240ac05184e307ae0cb43cc878f038a14ac2658ff30b46063404182d701ba03bc80643bba056028c61e838d0cc6020c32083bd056a151c25a87f310861e448038ed4873b30f481580a320c60e3428c888b042d0e361ce838d06290e761f083bf0dbe418c16d87650452331c4928258871b453c25787890a6609ea1c1c4cf01b905460a8845508a611246b2437b84d6198c29b415182a211642278e708657112c2504321816e0bfa18ec55721150c3e1ca88c085e718fc2d38fec846306cc12b408b90563f5203dc231011601ec23788ec859b1c746f642bf8b06433a147c3ef0b460a3a0e4c1c906de0adc29f42bb8a5212e214ac0b7005a00942a1839e83c740ac05883ef123622a40f14293871a0e0c8558292851b14d415a8548835f107c15b852c811f0c74220843d011e003c0d7428b883e06ec1cf4281856e09ce0dd853483930ad415c82c0837f39946838e5c8357011402f4025804a05362d183ef20563144058823902320dec1874119a05602c444290630f121d3c0418119031600dc10e411986fe08e2012c27f004a40ac058902d035206dc3a690d48187339c22784591c7d0096101827f004a06d400a80a50cb602dc061834707de167426b82bf089e35aa012c1bd004a06a47f98139025a40ac0588de7205a167419581190b5a105208ccff3027240ac1f7818d02320a541fa4119831a3a74715872a818712f42608bdc804b1674359906f1bce40ac7f9874f03de02c40df8024816f02dc10180b704fe030c8778bdb019e2f4c331902b0162028c2ce83ef18a23fcc6f38bd10976119c41f8b1d050220ec3f582f30b262f5c8a7814d12361d3c13981db07de07bc0668591043d030e0da80c3037602dc06783d3056e09fc0e48119148629943758a5e823302dc08c84cd03920ec406181bb019e0f4c15b902b014640b41458663051a2ef40d58b2f10ea1c9a146c3d3056e0a342ba85270d3a103c5dc428d87a620f44758b2a823307240dd80ed205a0464145cbff0a4e2ff208cc0b7037603b4816827f036e40ac0588ff31bce009408881c90762033c14582b7014616742d8818b0ad60d5c41887c90f961fac753811910aa30b434e8bf8851706ec07680b7205602c47f98de7004a030c3a781ef1a05072605b81bb04fe0724076902d1d8606da0e4c203016d030e0dd80b7019e0f4c81580a320de297453280c3107a28520d5c0b71bce1d3c13f82bb14c904666018c0912962fea07bc5931b5d030e05b855f0b3a0f9c0d5814b025a41bc0dd80ed099a105205bc0b720c602e205bc02d0516072405b80c3023102de01681c9077e0a2c27383d70dbe104415b82cd016e08a438687f310763acc3dd83210b460a3407b42cd88220a2c13c874f03760e7415dd02d069606da145d14f0f1201341ce40c39fe6048c81580a307c2139c1eb883d016e0f0c166840506ae0a2c49280c2851715f416a87d51912325441d80fd09b61ebc1ce828b06661af4254428197b63fb45e8427f9bce1bec38e843321ce259c2e18fcd0849078e166861a8197190c15a80871cbe032c6cb40cf89361c740f1849b0afe0a042ce89670b6a033c6f390590aed078e24d8de705760eec873830d0b16078c5ba8b6d04fe2c0a0f1c3bb21ce078c29e80ec8aef120474290d087771c7424d42bb89360aec0f18de7170228c42bb80ff0e3a379c24d82bb16f6439c1868b73161212ec23383bb010e190c6bb42bb87c20a042ce8f5f019e0aea24dc49b1bce16540dd853316bd16560f1820301d9164662f8623059623fa2c7c59d0ddd126e24d81e30b1e06ec6f381e30936163c5ae8fd7099e150c5ab458f9bce03b443c8a2a8937126c0f182030ae706ec076449b9bce078c29e8a2283c7379c2ce902d20563fcc058802509360cac38e81e3099e1acc5ae803921aa06da0f1cde70ae6126c195871d1fe640ac0588025036a40b4837859d16962dac5b28b5706c21acc0db8ed1099a07bc06681e30e1a2bf224dc5270ae606d48168de70b3a2ddc5c28b67099e21743598fb516de2df45af84bb093515ce2b9902d0b1e379c2c8820316dd16466f382030a4e2db22c7c573205a379c2ce86b3099a14bc5b74573836a40b46f385730a5e2e122b9c539098211cc7f9902b0162379c01281b5205a10d41f781a920de167431f832b0e3a15cc26b858f0d6607040f780cd03160d5c2c8843116b622b40db870d03c62c022c8cb5f16a206dc1e881e30e1a2c122c7cb7d08622dd22b9c3ef11ae402c1fa8e9d09ea195226bce731ace11641478e74893718fc2b9906110861f94878852716ed121e1c8802d07310b0e3f982ee818b3b8c46940bf85860b3c2a082c3017e0b3c04c899c817f0b0c16480bf059e25d205fc71d059e) (ReplayFast.packedGroup 6 0xdf40318f41024604e41f585271dde13443d887b31d4e1f3405d9001014218343648f2f0d2213ec2b585870faa0bba05dc37d07d6168c2a28097031a3bcc09d82ef056e0ae42a08399017603c412740e380fe0ddc5d8407f81c601fc17780e321b2038c1bc80e3078206340a987830a89054e07183c107c2101481580a30a820f5c1648399107a0c2a071c0e3060e0fac07e8369035e0bbc2be869f21d23fcc2a281530a66018a0d7c0e3060e0fac07e85a3104e1c6c4408523023a0c2c26a84bb1b95038e07182ef05da1c6c841813304b9038e7f981230b463afc2a2824d00c60f8407183eb0782318c05f83d70f6e09e41df86df031a0e64178822910261fca071c3bf0d7a0b541ae8ef30d3e20ec42087af0f521ccc1998089197e1b741eb81eb039e186405f821e8123133c0d7407b878e0b2c13b83ed055a08bc071880b0ba20a9c03d81f90121082e2bc84750e924182100c57d05e50246307809083e73fcc028902a83db0edc1d883b483cb147c1ae821683c704c423e41b987da0734128414f84f202fc0a740f38a4e1344297841d021d03c61e5822f20ea03c440b8903057a0ff2046c2251f4e0872011c2c7081a0dfc7e683df058e102c0c1828503720e5c6f381e303ca02342c084cd217a008c825855d01e507960f181830852109c2e285c112ce1b2486841e383060b1c0dc8de71fb600d406e84cd03bf34bc07641b987be0b1c7f2859b037105a60b48d388373374408e41af87060d4c06d418386e60b1c0a7ccb7222210320a6ce570cda39620a5c583005905160cd80fd0231050614b8c78823306c423540ff803e095a07bc42900723ab2040c65f023a0202068c0ff07a9023e4d189d120fe275a00fd02b010a007c03a80a301ee0214831801f0582023c1b780d1229e222c27240f79fe6007c0428075094e164c05190630582023c1b781df082602c4051808520c6007c160866301a2023c1b781c90a8e20f425e83d70822094c272401f81a2007c1e980f70376053481589e504f503de0478085005a097c07b401fa0c6023c29f80d1003e04640dd870d0a6a05041b0851e8233418c00f84f9028209ca00fc085011e046400f854903760dba00fc085003e418c06886df077a19040a282c1076a08a4469883b198e453c2724145837603443208119010a007c831808f039210b429a83e5229e0f4c11481e5074904de1e982290402246200fc0d1026e19040429063011e072401681f303da007a09bc085011e0dbc0db80f78376152200fc083005a007a05ac3c704e2179c136408f811e021401680b504be03b205ac1bb016a021401681f3011e00b446b9063201502d604280b500fa023c20980d10af202141798074816b3fd40429063058203dc21680b50cc601d207bd02d014d02d60688085076a0ee41658271039e023c20980b509ca0fcc3d488411fd902d60688085011e104c65a883b0fd60214815914f00ea028c07b84a6811f021401681f3059602542d183ef011e0214831902b016a02c409b842d005a1144165862d0c4e32cc011891b1dd2129c2c282ba811f0b2c04a813720c603441d98281205602c42be81bb0a6a09ec33188eb096a132c72980b7068e18d41f7814b0756149421884c31c860514047414b9966246a047d06302660fbc04a82cb201604d411d80b7011e0a3c0614145805a021483185c908a104de00d8024826b0254265823a81a3418c01680850e420284800860d04be05142d183ef01a206340d78e3b026a3da4334900b19ba08cc1814135810a00b412f81450e4206bc20f852d07a602843308391026a2462068c085005a107c15882cb07220ebc06884e30e42097c0a2906305ea14b209ac9d30f9103460168789010a0a2a065c57d010e0bca042c3e1005a168c8318ff320560e74042874f0692453c3c480d103060dcc38b8925059e0f0c3a281370d62032c09a84b10a66152209ac641056a002c71986cf1cc1032e042902b1fe6418c3a781830786052c8a7839d014600b4194829508fa0e4416b859303be14aa042c02d010a032c1968135072206e414a4135810a032c19683e1124a0e742d18c511fe6418c0c6814f07863c441dd813505360ea411381e307ca14cc1e241e3877e1b7c779883b198e153c29983a48373132c475414f87c224941c9840905aa3bcc34f88410f520d744068c890a161522065c2cf205602c47f985a307c2053c1b9832511ea088a042c3e1124a3fcc0dc83f5068a1ae4167839d2056028c091802d031a032c0f1865b0416198c0428fc1117217bc10f420b871a0e2a0f1c18d07c240ac7f98123073a06e41fa86b9124a0d1406583bf0dbe0f0c0c183a9044e078c7f6883b093a0c54663825883c715f41df86df082a20ec20740cb924a028c01683290a560eb433183b701960f0c7888183075203b4271822707ae0b5466687b10f6a1d2c39a854d0f7d032e016852b0cb6032c1c841b9859e0f84492839d2056028c831802d0cc21d1409987d70d6206e40428329072214ac19681df229e164c23e4085805a154c46988430f22078c0e280850715078e1c483f7056a1a7c730408588ce12ec2be88d3107e0bcc1f3883b0812021430e87eb0d3e082c2568e290b263e3c6ba41b987c200b483187450fae078c78880ed037214cc23e41b9877e1b7c2d183e120c60f0c0c6802d0e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc32f912a839706f4547864300462a7c0f28aaf06ce021c1a74023837a2a3c0f28aaf098a008c38c871d15e20a1c5644023898a166c0f28aaf037a2a3c01190bd03962b220dec1b5098a3ff45648af103ca2abc0978ef30376210450387a9036e06f40ad8add15760bf45728193040107960f2903d1591079626281e505ae06f454742d7898a07940da859b15e2190415c885d041e031405b8ae483cb06d45788add03ca0b5c54741e5836a2bc483088470fa6210c411863f07661314165807b153e0adc41881e506ae0dac0488a0685af2b740658ae481ff00b407f40bf803e0b3c01680bf0462005205fc2c5017e0b2c16782d7003e0b6c23287f310763acc139807485b70b2c16282cf05ae007c0d980a885af007c85141e583ca083c343404d809a0a3c1d5429f809e17ec0638f870512198c14f42c9a1de01fa163c1b101d90b0e2bc8322828b05144b642bf8afe3e7a052c0a500290aee7878ef308110ace2238520855b111c21b4001888e000214fc4471f4502de25e80b6853714e405b429788aa02da14ac531016d0a3e29780b68517113c05b4285889a02da141c44b016d0a0622480b684ff116405b427d88a602da09ac64b026909de1be82de84eb15e423a41b787e206da139c2b5113d099e165833684c314443fc425f84fe007a12ec2bf035d033e067801e82df167c0b7425984fa06ba025c2b5009508de03b82368217178c08140198032042a061c0b71eaa030a10bc3b509ca403c25c40bb8176085a129cac304b509461df86df11b21fca127cfeb09ba236a125c53b016d092626e88af1fd604f413a414583662712087c1b31385020e2a5838f04ae01fc3f988410f52211439b8083124a11aa041c2570afa0e3c1de82e70d3e0da407e814501060c04406807d048e073c23683730ba6043a11fc4cb099201fa117c22f07860f7c1d4417d82761324032414d89fe23440be814c84773ecc7ea417d91a219c433b8e5e81df062c0be80ec81d703ac07781df830a077a119c48908e201dc069420f8c3a02da00ec01d003203220bbcd6102ee37120f2c4c1016d06be016807e8297052c2c1807e82f304c42534151886202da0a0d003028235fc1248d8e8283091c1258e068277118c0a880b6821f0e3c2358369028102a629b82b3045200b412b802704d60dec42a883d107217cc23c80a3097a01f405480b681e7150c05bc0b7035e05e417f40b782760bfc05b80f300c614cc17f859d021e1cec07640f385fe03cc17f80b705fe168438e81e4840f053c07641f38e3a28d2087c10f049a0bfa087c10f03e6166c17f86fb03c9043e0878d9b03e70bfc38e80f2820b0b2c08241e58e7642820d7c32107e23b4c17f80b702760bfc816859d00c6149c4e886b3227e3c820bcc0b7137d034606883e5020e130a068c0fd01a105b60d88aca829f16042668fee818306cc060412b8a7a2712047c4291f3a109a044c089067a023c095859f00ae1d3c1b280ef02a904ae0bc833d00ae083c1f68379011e084c0d78f1902aa202c0f280db029e43847dd858101da196c0b68551025619f40f5c17b1ad5079619e81af0112167c10982631eae14540a8846305fd06be0bc833d01120de404782132056098c1fa851502a2118c133902a82f3023c044859f067a05e41f1849f041e3ed40d78ffb00fd06be19e83e3093e015c78d8155031e06bc131829f12621c520d7c0db130105e6047833d070103c65d8801f1091023e044859f04260cf402b8357205a023c107837f06fa03c428a8f5704c6036c0a78fd721c2054c0d9896d12c62584807897282a726c44e289cb201e26820a7c0db1f5103c60a88463205a0bfa047d02d1e3a2004094815105fd02267e2821308c603c419e812302760bfc870859b03d602dc0318fb513660d5c35e80890f623a9c76986b306fa023a09dc2ff01e702dc08740f18426054205fc0bf0582007c071c1b30a6d02ee05c82c104e602e41738541058206dc0d9902d0a6d02e62a080bb0a6a02e46cd40bb8a82021405d40b980fe0f8c38d852d0afa249410b869f0172147c0f2850b21d102e61f180bf06fe10141cb830905c2149c25b871b0a5a3c3c29f82db01960b8c20b852f017102ee0d88536812f0f8c1dd407f80fe3ea44c080971a1a0bba04bc07f012e15144c08fa901760efc36f837f188210341cc80bf04521fcc41d8cc7146a0faa05dc07f13023ea41bf807f1f520f8c1df8443012e15141ec898101c6101415880bf01e20fac62280bb073103c61f183bf0dbe15141ec8ef30ae23c441cc40e38dca1b7c1e183c108020e641f582c30c820b541ae869f1082211c3e287a9047e32a204bc07f13023ea41ba814f00fe3ea44c08443012e15041cc837501c60a0c17740e3856a02ee3f9883b1d66227c185409780fe3ea47a8898080ff01fc04b80a18aca2ec204bc07f176202ec03f8545205a018c35e8ff3024640ac04b83d102f202841fa900104c61c8407880970a8a0f441d883f90e4e44dc15885410732357c1af40a1a05a018c7f9813920560fbc2d181791d3a13d40718721014203cc18940e38a8a40b403186bd1fe604e4091809707a2038c078c7c90f5e3bbc19983eb05a6081c29384d081c70fbc04b854507a20ec40c68727226e15041cc824f03f6159c68040bb81c6151403f8097176240b47f9902b03e6) (ReplayFast.packedGroup 6 0x444c59040cf819e07145ef8bdd107a14f41eb80ed1d7e2eca0cbc203017d05c605f83ef0b3a0d1c43d813a82d3170c210847082cf234c421882304a5058e16782cb0149046e08d817102c6350a08dc1691b6102ae0d8802281530b3c83940a186da2122016c0a901e201fc3c4802d014202ac2b681b3000e03e442a8536815302ac03f802d023603c2050c0a1015603c401680a90237212c0cb81b6815303c405f802d015602a404a884b04ee06da054c0ab01e21e240d980a92145035e2a9865b03923992055c0a1005a02ac078884b014e035c198836e81af00b442584a7083e149c25c8075017e032c2098417023502ae078819701e2035c03a878908ca0b041ed802d083e02ac0b3883d06dd059e05f809504ed035e016841f077e03c443b84a70f121194209807508ce035c25c83711d81053e016841f1fda20ec3f5829100e903fe0b381b6812f025c03f40f9836609aa00fc1af003e0e940a7839e803f03e4068801f0aaa12cc25f83d50afa0d8c87440f981b2046200fc1b100fe007c07f80f908d9067e0d8827a832b197c068811d0aaa37220b2c43502ca0c5a0a7c4c30d3a15f41f280d12235036600f807e810b01ec0cf807b01b23e4c0a781bd03aa06544a1894707b620f404241d580f603b42c081d5096a3fba0eac1d5029e06f403d80d91f26120433087f31086208c38e864101da1a0c33f82b1041e13242038f7b1bc9075603d8085037b081c03d414f80f603b40a7807b01b23e4c38e81bd1289021604c895a80f702141d281af073e01ec2a4827b0756036432081d50a6a3fcc2a588d310761ebc76490d907c90756102854b04be01fa042c27b00f615240d7839f03aa14d403f80850a960b6412041d5830601fa03dc0ed00f641941cf407b81b201ec7f9898080f709ec1d5801f0a960c141d2812500f60f9477981c38fba3b2203dc01f0a9603b404a807b0a6a096c3b68ea710b6234a06cc1c30756036413d41c38e7203b20cfc20712a50366147807f024603b400f82cf099605642a58183033e14d40f280d90a9106f62dc8f7e835308a415a85f2833308e4209417d851e018a0a0cead09be261209cc21302710186039806082730864866411b86ee07dc8ad889b0c0e18143c34061890a11c2027c04103861434109811b0272013c1458e4700c238842f086010a2640447248d871c863aec2e4817d1c8205042ed81d50c4a08243bd86bb0a0d013e08d8d4d1a9e356c3668d5d1ab2178c28990111d7634b46ab85c9009e35540bec48b2075013e301804f0386176c0ea86250ef6031c7be86bb03e904e608d86071f9d046e08d8d51051638f208dc281052e353a030ce450d9a391a020cd47008209fc14b828b1bea00146f886091f9d01060208d4702f60182020cd470082010c0228dd71bd637c408d8def042637d436881bc8237351c0218deb008a37c430b80411bae1b643698df91cb637ea030c0611bea05f408d8dfb1a8e38443ef87470002351a08dcd47027237c408d80ed00c237d40d485e308c2105c0cc82d7098637e434e81af073d04e6030845d1be9018609c845b0daa37e43688dfb0db637bc34581a91a8e404c2f68db3005201843a18805056613a416b90e10d5d04e63688dfb0daa37e436d8def0c3206a46a38df10276046c09c82da837b3d346fd410f821e25aa0d4c1d9037a0a3c12281a91a8d091627e8245051e0a7c6eb850302f90a7e147853301da13242c084fd053e37e436c8def06823ec40ac429f8992438420b90da837b14cc1478527037a130c139c41701d909166fd85050a02375c49b8df0837b07646a384fd0379076627e8df50da21b5436d8dfb1bf237bc827821e837b046c1228df08353046c0bec45d1be1046e145827302c2046c6eb8503037a05f46fc819908c21b546fa4199808a16dc0ec82de82fb05f408d8273208206220bec185023709cc022842f02c2046c2308df505c217dc0cc817d1b6600a4030873d1f0e0ab417184fd1bde3d2c827860d1bd60a7c6fb4199823611848298df4823705840cc81811bde000408d86d91bf1066600282731b6600a46fe8703033237da08dc2730c26046c39e8f87018e01140d485cf09fa06f416f85b683530c7c1a481a885c70d5c2308df505c21b5426488dd1bf10b866fa82e10db637ba170cdf5037a13f4139821f209e414a0dec273008a05840de8def05c2118436d8df485c337f4217813b0bc60b7c3ed880505661b6427482d71bf10b7e15685fb206106f66fe8273008a058416d8df9037a01fc0168f710aa906f621781bc85b710bc2f682d7037b13a415988031f0e0ab42fb86031bea37ac23081bc85af06bc3d642739bf6058470881d98fbe1d1c00041a99c2637aa09cc4c901d9041601687211bf9038611c827307e206ec076810500420b2c0ec837d01220894070808c820b06ec0768ec3037603b4082833513b504160dd80ed047209cc16581a91fe640ac09c8887025a04141c18e1484730fc403f81bb000e08e4076427392fe06ec076838903662a2c1f79101004a2ccc2c785271661094e107868083cb094c13940d58c6603520e5c8d3108a1cdc2be8087033603d407741bd842604ea09bc96d004706f454781e5155e13140118a9f056a072c38c871d15e22b243208367026d072e262859b037a2a3c0f290bd15ba190c0e58ac90132)) (q (ReplayFast.packedGroup 6 0xde10e8223006e44ea089c27f04fa3542088cd53052e392a07ec51d02923c7c36382a081c31ca4214816909ed011e2f18efa8043011c4b480e1134a00844e0807f22620b1a010c3f1008e0082070c04712d203840d989c081c301fc070887113b5038603f80e1136a149c166806281c30b541ae80e1192a2782070c07f09b20c9a023c047136a453c03180e10a6603b2023c111134a0384076835b05aa011c4e080fd00fe21cc64489e0822301fc02381f31381038602381271381011e03f811107de01fc070897f08fe27847f98123008e26940dd80ed2202018c77987dd1ddd011e1f781bb01da4404023812100c503861f78113134a096408f8572808f011c08f812701c22702093c07f07de44040938062823f01fc1f7910100c6047c4e081278e3a3c84090c52713b5047e03f89e120de26d41e883610e19044e089807f023e27840dd870d01da0d6483789b4823f085403f411380fe0f44088c9b520de15ca085c03501b9041e085897b02262514083811100c5044e08581bb12f504460d9902d12b9042e03f810700c6042c26c89888217041c031810b130604444ae807f02260b344bc41138aea01fc0d889452262069c4bb4111849a14f44a2410b80fe041c42b8062820f041c088897a820f042c08389770a4e3b0c4c14107820e0b244c4410780fe166c088897b020e3bcc4bc883b03661ebc4ae8eef07de30d2088c07f0a4e21c44c14107820e042e0dd8944820f01fc83784ec810f0e3c043847881c7038c16040e5857a04e2067c0cf036604da067c107223e06cc23640bf8972149c25340b18c0a2c2a056c02b0159026e83e84c680f30e5475c406983620e3a033c69f090d01460158cfb2165008e0158cfb1f2100160588005004601441678065837605b2028c00502c202c416782cb017e014403280670b0216b432d811f01ca07aa033c0bf0b3216c426780f30009019605f871900a3014405f85b7000a02c405f84cf049602aa028c967017d008e03280b1059e02fc033805100b6149c2cd80230dde02c416782cb150e1904158820f018a02dc563406783620012032d0ef017d01460dd8004808f1ab412e40178fca444a002c0bf0eba001200acf0701a900160028015017e03b41bb90d51d8e3b040888047099e005c2c1809b023e224c076837700ca07541a48174808f43541bb8ec10e51005e11a80be802b02fc076800506ee166c00a8dd1037a03ba00ac0bf0e3203b4002815b002e058c04d83e90b360ddc0778047002a042c06a4047817e1bbc0674017836e03b200acec5202a1c5a002c017017e03b405882cb00a2166403c84cf0dde3f542c1865b023e0054002821b06fa197c74581b3025d001615882cb0162005c1ab80bf00a201e426780ed1faa15ac2c1811f002a0ec403381130cb616643778619025204ec862843b008e0012033c7c910760fe43768066800b00143388d1b1ae6386471380010bb200ac2fc8068800b3a046b58d0518fe001471285f500021764034c0430e7e1cf479880c71022075c034834d03e90056076801700a201e408980bf099e3f542c1811f0596196c2b585990dde13f41ab82cf002a049c09986190bea19c4094813b1ad6431421d8c7f000a011c2ec8e2502420002099c3bf0dda210c41182b10d0e211439b87e50f222104399883b0ed602c416782cb0266066c07a8185024604f413a8171058a2d6a09ecbdd158a2ecc25184a5045504ce0998bdd17be198c34e8b59226a1b72099c08709762c82093c2cf017e014403c84cf1faa15ac2c1811f002a0efc376884310460ac434080ed002e014405f8079099e3f542c1811f0596196c0898d73059e00542cc86ef09fa0d5c30c81290276431421d8e19008e17640158e27000217e4090c0430e7e1cf43a18f31018e20140eb81f5201e0aca089c0bf099e3f542c182cb0b6e156c18e8599059e1c2c0908703027a145c21c82c5026619a41be82e50c5e074203cc0bf21de01e207bc75f0de211a203cc0bf00a2005c07682cf0596196c10d837d079a047c00480d5022601e40a384410b820cbc07b842480f316640c2851b02061ca44b384f7024e01e40b4411389ba143c394818480a3005c076805104360df40db843f017e43bc04d816301ab083c6b6828b1ce9014605f84cf01da02c406a826500a1035600b80bf099e086c09d82cb0b82111482180d480a33ef405f4017817e03b405882cb02260574267818b0312039c0f8815f002e01444b2415d817e03b408982c521de047c16580ef059e0ac43948ec102ba06dc00a8167059e0b2c0e2866316b2072c57d41c5859e0b2c59081cb17b9044e05f90ef017e03bc0898967037b16dc2678728822703b416281bd0596196c00480bf031203bc0a38599059e07142bf8ec10dde070408984dd0ad20f341b28079024e43041278441044217040f441c581da0b1405f8189028e03bc0e28729058a02fc2cc84cf063a0d9428b81d5a18a117411041c581de3ee439484cf10ce188401c8fbc837b02fc877811f81620b2c08f419782a239ea08fc163036611ea067c18901de039c08f40b1817e080c06780b1032e03b2058d02b016240b444281b7022243520cbc1bb019f07bc0674171838a213c59040cf817e05c42c782cf21c2005481580a3032e058c2be80bf0b3a0b3c16588d310861e443f280cf163e) (ReplayFast.packedGroup 6 0x74011800b0426000406c81af07c6007c26e88e303f200a41a181551e32063c20b822f01da154c32d811f02ed00a600580010046007c2cf850d2171008e0a3801c801701fc002800b212e002c00080d900fe001405680a0803b0004078400b805a241c01381f7035e0f7400080d9010606bc013860b1616084c000807f000a002c0ca811d01a2155432f8d3d1b7e05fc146400b836209ca000c0270c16008c58581f7004601fc00280010152056c013820d005201040d7815b00fe02a41ba800503fa00a478781611f8a00742a9865b1c663554720804500a23984005865e803b036403f8005003601ac00e809280170dd403f80051e1e06bc20b85530cb606247198fb70da6002a014c0b91e1e036404d82b5071e12c415d883b0fd6149c19f841707120a441c540018046056c013807f000a084c00081c91d8e03ec0534001804e084c03f84c7041a058400281051aba38ec01580010e7e3cc48598e6700521b4c73440298bc6008c01381af0692436c0c38fc0804701fc013860b000a178c311802308c20372011c033004e182c2f1862300fe008c0028029035e0f8c750821306a23c7478780d9007a105c0c581c10cb612ac24c81a30b3e0be43ad403d80fe3c3c00283c900da062a019c02704260622014c07f1b36008e013816101b206bc04685e30426083407f803303f200f408d80ad00463f146a58ddb1c0638240af80df01ce36ec01481ab0e7e3cdc17582e706320424021803709d2190435787bd1c39008e04680ff007a046c01983ed004e178c0b081af1f8a014c6a28de3008a008c02f8de88237036408d82b908ca05e4272411b81b20e3c1c981310961014e06c8027006607e407f815f01ce014a02fcd19026e195a029c0270426062a01ec027006603fc046816100fe00140568fc51c923574021807f000a009c1068041005606ac39f80531e6200f47324053804e06bc68c87bd116100f631c86411f0500ce07f8027041a02340b0860b0c3201fc00288011e3a072401e805700a6010405382e7098e072403f8005035e035c6ae8e491bba368c239802b00be00cc39f87411e621fdc0e9832b0b1103fe013820d0426178c04681610c1601fc00281af0b3e031c31184c710023c740e488251aba38ec01e8057008242e486d80511ccd038e06c85090e1a428a046c02704260232063c07f098e01a2046c027041a178c03f8005018e23ac11f808c818f062401380c703f2178c03f80d901de131c073806902bd03361008412818f125c013403781b2428a019c0d9035e095c0f184e2804f009c0198037018e0dcc1bc821900ce0d5c08c8f0f00fe03b4133848b11d5031e063861901c6033407f806781b206bc033825681ff01fc00286410352079c06240cd81b20332071c0d9056a03361bf8d1e818f0de405d409b835e121c15a852c804f00dc019835701b2009c0e4804301e2428c2be80e306ee0df432085630452139409983b4808703640d7856c804f03640d7856d006602b401b8357004e18d402180d908ca0b042ef807f01e20d2c053814f20aa1c3c19c8412808715f406c8563056e038a013c35700fe009c10c8266804f03640218027000e038c15b82c28087036403f82c108ca053c20940378066036403f8005035e00dc2f182190086099c1388c5d00fa0f0c05680690ada03c400380ff040201d2021c0d9035e010c04d856c815b131c03f409b81b206bc02182570066019e1bf81b1073d010e01980d900fe010c1c78067098e0dfc0d8854880cf03641c785e306ae1864026854906ee0df41c9840900ce01a425886bd1d9220d436e406987da04fa026c0d900d1010e01982190bc600dc03f80050c8201347328e1d048e36746bc8e2d04f201fc00280430c46181430482ab019a049a021c043015a1cf406382890a1a39ea026c07f000a190400183bd0bc600cc01b861901b20fb4263818306fe0ffc02681b90c46026c65d82a9054e0ea424985d118d619843848695046e03b42b4811b0ad600c437680dd108612d47fb409b8bc600cc03f84c706fe013400281b921b206bc1d1809b09c2167c35f869707f6197c15188af01b63cb428b409b806600dc03f84c706fe060c06c812502b202140bd8d42809b187c247804c806f177c03f8005035e026c0fd86f70fae025400d8622806700dc2ef80330272026e0d7858d013504e6019807f000a087401b85df035e09a40fd86f71136006c3eb409b80fe00140d787bd037100ce03f8005043a00dc019826903b6084406e4033806606bc03f8005043a073c06c856d21460c44071403380fe001410e8037035e025c32d858d028e226c019801a806f01fc002821d00fe00142f280370272025406e82af047e026c31180470c0a1c4204dc07f000a025404d413980fe00dc01d8005027a01ac09c801a828f40f403f413986a601fc0028138827b00ec03f80051dba3b0409cd02f01e100de03f8005027204f41f18405078200dc077413d827206bc2a9807f000a131c12a805b08260dbc2bc880f10861f9488980748273025c0cc807f098e03640d7910b005a0bac737863f0ad904de2e78710823315f406c81b102323f9c2364133877e1b7c1c2412f80fe001403580d3082601f413a412980fe00140d78e3b06fa0402093cd791d0e0a0c73d410b800a042a090c27f1c7d047e1b483630a31))) (q (q (ReplayFast.packedGroup 6 0x42ec2e18061005a002c0bd8d65188605cc0b58d371a8213dc073804500a200ac0ac8157004e0db400c407fa176170c03085c10f163ccc3468441087e014403f84dd01960e6c1d3826f0c650216026808f19be354c14580851c7d023e026827f18720a146a78085888210fc02c805105323faa032c661017e19ac71f828b1aa500b601e80410045009e03281511861000e31a8f331c2a0cec783808f03be004c00780ad015e00140428027043e000c220833d005a008c63940af89a602b670a8099809a01b2047c33b01dd00b6016802b01ee3d82044c1731b9a09fc69d4085804e2c2a01fcf55084a109c2e0803f027501c602881ad0a2201c203cc029017501ae035807f09ba134c241809880ef178c0574071805206444e7405d804212ec4e14049810a01ac03880850052052c03581850316050c0a48089218a17a402e813b0a2a01dc01d806b00921f5c7078c7a80ef01ac0428491021600a40a5856b0cb617a4035845f1c2a431401d86350fae01dc20183c309e101de035813b218a0d5c63d9165079e0ac40a9856100e706cc4b9405d80d60214248810b08be00a470a90c503160d5c0c281490286052c05680510c32117428b865b0d72086c05a837f00b901c601c849080bb3e5c0a988330181015e053807101b5009614d81448047001409d8f33044a087c1be837706fe008c06a80250e52040c0c08073021a17142e09085036e1b24052827100f204b402e8745003e1c5a012c13b000a3ccc10f822506ee008c1be8185004a0014799821f00ae01dc0f8815f084e03ac062407780ae0014047803501a6098c03b80c3017f035433c866f1cee0a2c6b74077817e023403a8fbe8047001431a8f07004e1d7c19d80230006004c00788971e3a418c05f815f00a23d3a039c14b000a1ca486188cf007213cc063839b005603842b4807700e6034a000c2150001032e7fc8000818f411400040c5857e000205fc141000102ee80d80008173071c00040b78b5e0002047c08f0001024604880008117022c00040af84760002056c31d000102a62c78000814f0e0c00040a19f6a000204dc203000102663dc8000812f2194000409390ba0002046d0c10001021e7d08000810b3f540004083a1c2000203fc967000101ee850800080eb43bc000406d9f760002035cfd7000101a67e8800080cf3ec4000405f8d660002029c099000101462cc8000809b15fc000404b8e320002022c59d0001010e38e80008083133c000403d899a000201dc5b7000100de2d98000806716c4000402d8b5a0002015c5ab000100a62c08000804f06d446b40238c5208ca00fc59b0001006e000859b003500763ae800080370fb443d400b80021d74076400792e6258c4cc8960800300040b080f1000e0f0c03f8005196e00040b080f1000e01fc1f183bb0016019a00bc0170881002e000800b023e0462005c1470015005e002822c800f000406c807f035e001c005818307be06c412b846d06c6249408c400b800205840784007800e036429b81b10001001e00382b500fe00140058017035201f400d80070c8200040b080d9041e031405b819f04d5005e00080d9035e005a005c00101b206bc00580178362095a005c007000203640d481b1010d001e0268001803a001c06c80010a96002c00b83db017100760008007028e0f9406c854b035e0e7c03f835706ba025c1d285490306012c05c4017800e0f8c000807b001602e400e83a511fa1b1c3308017120e06bc0038147017200041cf83e51de620ec759828d06e622d200bc1af00020e7c003814707ca3bcc42087a910761a7c1df86df01da01fc00287bb002e0bea00ec1af00020e7c003814707ca3bcc42087a910761a7c1df86df01da01fc00282d5198e2b4c00bc251044e073c2a483c3012a09b2005c001000e01ec2cf83e3035e0e7c0a383e51de62104399869f01da01fc0c1801f09ba105c10786dd0d72237c63d400781e2000603f8005000e3f84003807f1e1e0004002837f00760892003c02d000e036400b800b05d600740638023022a036428482eb035e1c342b64023835e016c1b78075042e032c2108412803b002c06c807f036e00dc021846509ca0ed425381c30fe5002e00b800b018e000403f800506fa0782005c00b0086038c76180be801701fc263801700020364002835703c2088c0348fc5001600dc02183610fe619042328075094e20ec42183d90b2e032c098876b0fca104c0d080a3025e115c0cb401780fe131c0008005035e035c0e48e5d041e105c11f8101025206fc1be81e10dae1ef43578e66800f00b406c81af004600742848007017608c415b857d0ade090a003c00700fe00b4011801d036e031c2eb859f098e44e411e8001000a35c40ee88e71c2e098c0158da70efa02ba003c02d00fe008c00e81b7018e17140b780d9035e15b406c80f90afa083c06c850905d601fc0d9846b019e1f542b781351086001c33c8016803b008c17581ed00fe131c06c8005035e016c23284e500ea0ed400e82170dbe0f6434f8ef305aa20ec42087bb0f5e1ea439982271d922b4c25381cf0b3e09c413683950e261c5435c86c30d7e402c36e81cd0836083a011c07f00020b7200ec07f00fa0254066400b81b211b40d984e480030074011800b000203640d78027010a047c0d8811904ad009e013860b1616) (ReplayFast.packedGroup 5 0xc00e800d0046003c01480870916120c2468011061e00642b4803520563fcc1308717053a1d14637842a806b000c1f88024801b000c011800d02fa007c001808d115e352438b83a100d50036011800d008e00d2006c023202a003421088a4806b008c0018019006301ac0be402b80060ec4883898c803b00ac03c801d0046000c07e80f3129900ae03c802a805b0064786402b800600ac031802d129a14f44e2801f00d20a52015c0b9000600b44a68031031a00ac095403180063e02016c003136201d402d801d205a007c001857d012600940168ec3030a268407a893a803b007c001809302f9003600e800c8057000c035401b808628d200ac3870525004624588e4801700d41aa4005809e0872001c01500160014001801f00be14f405540058136000c0508ff3205600540768003000a004406e8165093222a40bd802b0296196c00a80ed003605cc69c402b8006019a008c003002202a404d810b11250036008800d00f5007602880b6803300741428018803b310c1458cf4803309fc61f40178226044200ac00300da00a400b8019218a004400280a70276117c0159165002a053200cc0030131005e0018099007a06140018011000a029c00c801d002d006600c8003002200f40c28005014e00c406d80951a6a224a00cc011000a029c01e81850062000c02b803b01b600ac81680b90092022c00c809f0e06015407280c8807b0014001801100ae00f408581ac807b000c0088005014e036c00e8d3511d100b601b828f004a00b4031400d8052003201bc37f006d00b60288423005900de0c4818b01ce00dc01cc04d017500de01c8043203900b603882488057001404880108047007c049401b8376029200cc13b007201da00bc09d0062001402b809e802b000c00283771dc1004e00184d2802300740018099007d003e014806c801b007c01b40038056010400280030b82178c2f480170059000e0158015000a034c011803d0082040c21480110026003c0068045003610fc00180191615011643490ad20da17242ac8ebb005b02fc0304003807a077c0158023009a0104002802d0016055c02280370006022403280d4805701040588015000a034c01e804100560a940ff402b802a0014069803d00821d1479984291f2a003c01580e88047010401e84250b8200f402080171616008c079800a80c30184145812080c3353c1428d528057011410f822500de3c7200bc0150082005a013cf4f0df1006e028804d1e75006600a800501a600f4303804107ea006c0749008802b144c020803d0d1a001403f90bb0b8601842e08035010a005433c8041007a144c002807f0d1a)) (q (ReplayFast.packedGroup 4 0x28c7f9812300020d841d880bd133a003c1748726801f000c1b0899d022e005433189e88017000c003902d00c61af47f9812306c20014010857b0c7e418438685610a4e20ec08382b70f5e0ccc777828f05a6002c4658ec3132d002e001898b083226a2003c00300160fc4002802100ea0ec40399061108e1f4c0d9800712c23b0c0a2852700c621dc4b183d106c21c9c386801112bd001e00181b3000a008403a807320c2211c3e982870636041c4af80b300060fc4039836705ce06cc0028021000e064c007401185ee041a005c00300160fc403e8005004201d4039800f8416043a005c003000a1a8c881800b20550036001836106ce25843c4899e801315cc002c01f0126007c014803300060014245803100060034083801d000a003c0c680090c8201ca007c01f0052025c041804b0916120c0134005803a00147f98034800b000c0be8003003e00741f8800d020e0ae40078029000a011c288802d02750016001801d001a041c15c83f1000a02c40308ca5205600d2002c01f00060074006810705720fc47ab82d100c22c2c76e860b0009003e001801f00523d3402c90bf0a1e11046a4816f0e2e0b441d08f0d002d00360018023001e00741f8800d068e0092007c01f001a008c007887b003e00a476e8495061e122c019400f803e) (q (ReplayFast.packedGroup 2 0xd7c031800f083a0a3a000c01f000600140038789033a002c000902d005e018c42387d3001e3b0c02f800d00560d7c20e8012801f000c00387890a4e26da005c00306c20ec400380011fe640b409180630d7a002c00789af1012149c3d989ef0f9a069414784191339003e001800b000e40b403186bd2056) (ReplayFast.packedGroup 1 0x10072006c001800100a6010c01b80808003000c0028021000201d402d89c308ce017423b40018012000c003878900020f3c1e888b32202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32006 : (runProg 6 (evenMask 217) (s32006,get4 s32006 0) p32006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h44 h56 h60 h64 h68 h78 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z972 84),Z4927,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1647,(R Z5763 u103 103),Z1647,Z1647⟩,⟨(R u49 Z2590 49),Z7517,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z256 14),Z4078,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1155,Z5049,Z1155,Z1155⟩,⟨(R Z1950 u34 34),Z6155,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7808,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z475,Z4518,Z475,Z475⟩,⟨Z1333,(R Z5423 u103 103),Z1333,Z1333⟩,⟨(R u44 Z2197 44),Z6606,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3209 u125 125)⟩,⟨⟨Z594,(R (R Z4805 u8 8) u103 103),Z594,Z594⟩,⟨(R Z1462 u124 124),Z5570,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2357 109),Z6954,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4966,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u98 Z1755 98),Z5838,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u84 Z2670 84),Z7569,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z299 u78 78),Z4199,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1187,Z5229,Z1187,Z1187⟩,⟨Z1984,Z6246,Z1984,Z1984⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z511 u78 78),Z4583,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1362,(R Z5456 u103 103),Z1362,Z1362⟩,⟨Z2241,Z6683,Z2241,Z2241⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z750 u13 13),(R Z4827 u8 8),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1491 93),(R Z5626 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z7103,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1098,Z4989,Z1098,Z1098⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5998 u68 68),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u56 Z2749 56),Z7655,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4234,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1230,Z5256,Z1230,Z1230⟩,⟨(R u56 Z2042 56),Z6390,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z544,Z4703,Z544,Z544⟩,⟨Z1396,Z5501,Z1396,Z1396⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6773 u68 68),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3353⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4850 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1527 93),Z5675,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z7237 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3594⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4015 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨(R u98 Z1856 98),Z6071,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2787,Z7679,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4391 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z5280,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6474,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z565,(R Z4771 u8 8),Z565,Z565⟩,⟨(R u60 Z1420 60),Z5537,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R Z6834 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩,⟨⟨(R u84 Z924 84),(R Z4874 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),Z5719,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z7351,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1016 84),Z4931,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1655 u80 80),Z5777,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R Z7538 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4090 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1165,Z5212,Z1165,Z1165⟩,⟨Z1960,Z6170,Z1960,Z1960⟩,⟨Z2916,Z7833,Z2916,Z2916⟩⟩,⟨⟨Z483,Z4526,Z483,Z483⟩,⟨Z1343,Z5429,Z1343,Z1343⟩,⟨Z2209,Z6618,Z2209,Z2209⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4811 u8 8),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5592,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6979,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R Z4971 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5935,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2713 113),Z7624,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z319,Z4207,Z319,Z319⟩,⟨Z1196,Z5237,Z1196,Z1196⟩,⟨Z1998,Z6270,Z1998,Z1998⟩,Z2989⟩,⟨⟨Z522,Z4615,Z522,Z522⟩,⟨Z1374,Z5464,Z1374,Z1374⟩,⟨(R u44 Z2246 44),Z6694,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3320⟩,⟨⟨(R Z772 u80 80),(R Z4831 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5633,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7163,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z4997,Z1108,Z1108⟩,⟨(R u44 Z1823 44),(R Z6018 u68 68),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2769,(R Z7659 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u103 103),Z4314,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1238 84),Z5261,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2067,Z6414,Z2067,Z2067⟩,(R Z3049 u124 124)⟩,⟨⟨Z548,(R Z4738 u8 8),Z548,Z548⟩,⟨Z1406,Z5519,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z6798 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3366⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4854 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5691,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z7245,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4027 u8 8),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1140,Z5022,Z1140,Z1140⟩,⟨(R u45 Z1886 45),Z6090,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7687 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4415,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,(R Z5287 u103 103),Z1309,Z1309⟩,⟨Z2136,(R Z6490 u64 64),Z2136,Z2136⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z570 16),(R Z4775 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1429 60),Z5546,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6857 u68 68),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3458⟩,⟨⟨Z934,(R (R Z4881 u8 8) u103 103),Z934,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5727 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7391 u64 64),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),Z4953,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5802,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),Z7543,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z4098,Z285,Z285⟩,⟨Z1171,Z5216,Z1171,Z1171⟩,⟨(R u98 Z1967 98),Z6198,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2933 113),Z7844,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4533,Z499,Z499⟩,⟨Z1353,Z5436,Z1353,Z1353⟩,⟨Z2231,Z6662,Z2231,Z2231⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4816 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1481 29),Z5602,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2386 45),Z7011,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4977,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1770,(R Z5962 u68 68),Z1770,Z1770⟩,⟨(R u113 Z2726 113),Z7637,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,Z4218,Z328,Z328⟩,⟨Z1201,Z5241,Z1201,Z1201⟩,⟨Z2002,Z6286,Z2002,Z2002⟩,(R Z2994 u124 124)⟩,⟨⟨Z531,(R Z4643 u103 103),Z531,Z531⟩,⟨Z1382,Z5474,Z1382,Z1382⟩,⟨(R u44 Z2251 44),(R Z6752 u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3331⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4838 u8 8),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5653,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7183,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3983 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,(R Z5004 u103 103),Z1116,Z1116⟩,⟨Z1828,Z6034,Z1828,Z1828⟩,⟨Z2779,Z7664,Z2779,Z2779⟩⟩,⟨⟨Z395,Z4334,Z395,Z395⟩,⟨(R Z1251 u120 120),Z5268,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6434,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z556,(R Z4742 u8 8),Z556,Z556⟩,⟨Z1410,Z5526,Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R Z6821 u68 68),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3373⟩,⟨⟨Z901,(R Z4861 u8 8),Z901,Z901⟩,⟨(R u29 Z1554 29),Z5708,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z7285,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4043 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R Z5030 u103 103),Z1144,Z1144⟩,⟨(R (R Z1920 u97 97) u103 103),Z6114,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 Z2846 56),Z7770,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4442,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1316,Z5296,Z1316,Z1316⟩,⟨(R u98 Z2170 98),(R Z6530 u64 64),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3195⟩,⟨⟨(R u16 Z576 16),(R Z4779 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1442,Z5554,Z1442,Z1442⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6873 u64 64) u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3464⟩,⟨⟨(R Z957 u20 20),(R Z4889 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7503,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1030 84),(R Z4958 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1751 98),(R Z5818 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2628,Z7557,Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),Z4115,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,Z5223,Z1177,Z1177⟩,⟨Z1978,Z6218,Z1978,Z1978⟩,Z2946⟩,⟨⟨(R Z506 u78 78),Z4547,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z6674,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4820 u8 8),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1486 93),Z5612,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z7028,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3868,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1088 93),(R Z4983 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,(R Z5982 u68 68),Z1799,Z1799⟩,⟨(R u56 Z2745 56),Z7641,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z334,Z4226,Z334,Z334⟩,⟨(R u56 Z1216 56),Z5248,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,Z6366,Z2032,Z2032⟩,Z2999⟩,⟨⟨Z539,Z4667,Z539,Z539⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6759 u68 68),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3339⟩,⟨⟨(R u16 Z787 16),(R Z4843 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1507 29),Z5666,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7212,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1120,Z5010,Z1120,Z1120⟩,⟨(R u44 Z1838 44),Z6054,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2783 u120 120),Z7674,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4362,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1281 93),Z5275,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6450,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z561,(R Z4746 u8 8),Z561,Z561⟩,⟨Z1414,Z5533,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z6826 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3405⟩,⟨⟨(R u84 Z920 84),(R (R Z4868 u8 8) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5712,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z7312,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4066,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5037,Z1148,Z1148⟩,⟨(R Z1946 u34 34),Z6138,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u56 Z2853 56),Z7789,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u14 Z465 14),Z4470,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1328,Z5419,Z1328,Z1328⟩,⟨(R u98 Z2182 98),Z6586,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u16 Z582 16),(R Z4801 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1450 84),(R Z5561 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2337 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3471⟩,⟨⟨(R u84 Z968 84),Z4923,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1628 u64 64),Z5754,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2579 49),Z7509,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,Z4928,Z979,Z979⟩,⟨Z1650,(R Z5766 u103 103),Z1650,Z1650⟩,⟨(R u49 Z2591 49),(R Z7521 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z264 14),Z4079,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1158,Z5209,Z1158,Z1158⟩,⟨(R u98 Z1951 98),Z6158,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7809,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4519,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1335,Z5424,Z1335,Z1335⟩,⟨(R u44 Z2198 44),Z6610,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4806 u8 8),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1469 29),Z5572,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3829,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4968,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u98 Z1756 98),Z5841,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7575,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4202,Z300,Z300⟩,⟨Z1190,Z5230,Z1190,Z1190⟩,⟨Z1985,Z6250,Z1985,Z1985⟩,Z2965⟩,⟨⟨Z512,(R Z4591 u103 103),Z512,Z512⟩,⟨Z1365,Z5458,Z1365,Z1365⟩,⟨(R u44 Z2243 44),(R Z6686 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3317⟩,⟨⟨Z767,(R Z4828 u8 8),Z767,Z767⟩,⟨(R u93 Z1493 93),(R Z5627 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7117 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z4992,Z1101,Z1101⟩,⟨(R Z1815 u97 97),(R Z6006 u68 68),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2750 56),Z7656,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4235,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1232 84),Z5258,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 Z2044 56),Z6394,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3042 127)⟩,⟨⟨Z545,(R Z4734 u8 8),Z545,Z545⟩,⟨Z1400,Z5510,Z1400,Z1400⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6774 u68 68),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4851 u8 8) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5682 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z7240,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4019 u8 8) u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1132,Z5016,Z1132,Z1132⟩,⟨(R (R Z1869 u68 68) u108 108),Z6078,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2797 56),Z7680,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4399,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1299 93),Z5283,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6478,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u16 Z566 16),(R Z4772 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1423 60),Z5540,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),(R Z6848 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩,⟨⟨Z926,(R (R Z4876 u8 8) u103 103),Z926,Z926⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5720,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7369 u64 64),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1017 84),Z4932,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1656 u80 80),Z5781,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2605 113),Z7540,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R Z4091 u103 103),Z276,Z276⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨(R u98 Z1962 98),Z6178,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2921 113),Z7834,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4527,Z488,Z488⟩,⟨Z1347,Z5432,Z1347,Z1347⟩,⟨Z2215,Z6622,Z2215,Z2215⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4813 u8 8),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1476 29),Z5593,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R Z6981 u64 64),Z2382,Z2382⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4972,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5939,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2714 113),Z7625,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,Z4210,Z320,Z320⟩,⟨Z1197,Z5238,Z1197,Z1197⟩,⟨Z1999,Z6274,Z1999,Z1999⟩,Z2990⟩,⟨⟨Z524,(R Z4623 u103 103),Z524,Z524⟩,⟨Z1377,Z5466,Z1377,Z1377⟩,⟨(R u44 Z2247 44),(R Z6698 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3321⟩,⟨⟨(R Z773 u80 80),(R Z4832 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,Z5638,Z1500,Z1500⟩,⟨Z2469,Z7165,Z2469,Z2469⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z5000,Z1111,Z1111⟩,⟨Z1825,(R Z6022 u68 68),Z1825,Z1825⟩,⟨Z2770,Z7661,Z2770,Z2770⟩⟩,⟨⟨Z382,Z4318,Z382,Z382⟩,⟨(R u84 Z1239 84),Z5262,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2069,Z6418,Z2069,Z2069⟩,(R u60 Z3054 60)⟩,⟨⟨Z550,(R Z4739 u8 8),Z550,Z550⟩,⟨Z1407,Z5522,Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R (R Z6805 u64 64) u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3368⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4857 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5693,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z7271 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩⟩,⟨⟨⟨Z194,(R Z4030 u8 8),Z194,Z194⟩,⟨Z1141,Z5023,Z1141,Z1141⟩,⟨(R u109 Z1905 109),Z6094,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2841 56),Z7724,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,(R Z5290 u103 103),Z1310,Z1310⟩,⟨(R u44 Z2140 44),Z6502,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4776 u8 8) u103 103),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u60 Z1432 60),Z5549,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,(R Z6858 u68 68),Z2329,Z2329⟩,Z3460⟩,⟨⟨Z936,(R Z4883 u8 8),Z936,Z936⟩,⟨(R u93 Z1593 93),(R Z5730 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z7489,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1024 84),Z4955,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5805,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z7544,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z4102,Z286,Z286⟩,⟨Z1172,Z5217,Z1172,Z1172⟩,⟨(R u98 Z1968 98),Z6202,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2934 113),Z7846,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,Z4534,Z500,Z500⟩,⟨Z1354,Z5437,Z1354,Z1354⟩,⟨Z2232,Z6666,Z2232,Z2232⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4817 u8 8),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5603,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2393 45),Z7012,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4980,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1787,(R Z5966 u68 68),Z1787,Z1787⟩,⟨(R Z2731 u125 125),Z7638,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z329,Z4219,Z329,Z329⟩,⟨Z1203,Z5242,Z1203,Z1203⟩,⟨Z2003,Z6350,Z2003,Z2003⟩,(R Z2995 u124 124)⟩,⟨⟨Z533,Z4651,Z533,Z533⟩,⟨Z1383,Z5475,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6753 u68 68),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3333⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4839 u8 8),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1504 29),Z5654,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7203,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3990 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,Z5005,Z1117,Z1117⟩,⟨(R u44 Z1835 44),Z6038,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2780,Z7665,Z2780,Z2780⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z4338 u103 103),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1254,(R Z5269 u103 103),Z1254,Z1254⟩,⟨(R (R Z2079 u103 103) u120 120),Z6438,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z557,(R (R Z4743 u8 8) u103 103),Z557,Z557⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6823 u68 68),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3375⟩,⟨⟨(R Z904 u20 20),(R Z4862 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5709 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z7286 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R Z5031 u103 103),Z1145,Z1145⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨(R u56 Z2847 56),Z7771,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨(R u98 Z2171 98),Z6570,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3196⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z4782 u8 8),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u84 Z1444 84),Z5557,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2334 45),(R Z6874 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨(R Z959 u20 20),(R Z4892 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1612 16),Z5738,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2575,Z7504,Z2575,Z2575⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1033 84),Z4959,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 Z1752 98),(R Z5823 u103 103),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7559,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4194,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1180,Z5224,Z1180,Z1180⟩,⟨Z1981,Z6222,Z1981,Z1981⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z507 u78 78),Z4555,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6675,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4821 u8 8),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1487 93),Z5619,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7029,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3539⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3873,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1091,Z4984,Z1091,Z1091⟩,⟨Z1800,(R Z5983 u68 68),Z1800,Z1800⟩,⟨(R u56 Z2746 56),(R Z7642 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z340,Z4227,Z340,Z340⟩,⟨(R (R Z1222 u8 8) u20 20),Z5251,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u56 Z2033 56),Z6378,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u60 Z3003 60)⟩,⟨⟨Z541,Z4675,Z541,Z541⟩,⟨Z1391,Z5489,Z1391,Z1391⟩,⟨(R u44 Z2257 44),(R Z6760 u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3341⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4844 u8 8),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5667,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2490 49),(R Z7214 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z5012,Z1121,Z1121⟩,⟨(R u98 Z1845 98),Z6058,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2784 u120 120),Z7676,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4374,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u93 Z1286 93),(R Z5277 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z6458,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z562,(R Z4749 u8 8),Z562,Z562⟩,⟨Z1416,(R Z5534 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6827 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3413⟩,⟨⟨(R u84 Z921 84),(R Z4869 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5715,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z7319 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3647⟩⟩,⟨⟨⟨Z244,Z4067,Z244,Z244⟩,⟨Z1149,Z5040,Z1149,Z1149⟩,⟨(R Z1947 u34 34),Z6146,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u56 Z2856 56),(R Z7790 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u14 Z466 14),Z4494,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1329,Z5420,Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z6590,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3206 u125 125)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4802 u8 8),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1451,(R Z5564 u103 103),Z1451,Z1451⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6912,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3488⟩,⟨⟨(R u84 Z969 84),Z4924,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1639,Z5759,Z1639,Z1639⟩,⟨(R u49 Z2587 49),Z7510,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z4929 u103 103),Z980,Z980⟩,⟨(R Z1653 u80 80),Z5769,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),Z7531,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4082,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1160,Z5210,Z1160,Z1160⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R (R u56 Z2865 56) u64 64),Z7810,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4522 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1337,Z5425,Z1337,Z1337⟩,⟨(R u44 Z2199 44),Z6611,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u127 Z3243 127)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4807 u8 8),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5575,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z6971,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4969,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5845,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2682 49),Z7607,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z4203,Z314,Z314⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨Z1987,Z6258,Z1987,Z1987⟩,Z2978⟩,⟨⟨Z518,Z4595,Z518,Z518⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R u44 Z2244 44),(R Z6687 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3318⟩,⟨⟨Z768,(R Z4829 u8 8),Z768,Z768⟩,⟨(R u93 Z1494 93),(R Z5630 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z7151 u64 64),Z2435,Z2435⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1106,Z4993,Z1106,Z1106⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6010 u68 68),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2754,Z7657,Z2754,Z2754⟩⟩,⟨⟨(R Z350 u103 103),Z4246,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u84 Z1233 84),Z5259,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u56 Z2047 56),(R Z6398 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z546,(R Z4736 u8 8),Z546,Z546⟩,⟨Z1402,Z5515,Z1402,Z1402⟩,⟨(R u44 Z2264 44),(R (R Z6778 u64 64) u68 68),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4852 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5687,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z7243,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4023 u8 8),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1133,Z5019,Z1133,Z1133⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R u127 Z2828 127),(R Z7681 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z429 u13 13),Z4402,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1304,(R Z5285 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2128 109),Z6482,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3158⟩,⟨⟨Z567,(R Z4773 u8 8),Z567,Z567⟩,⟨Z1425,Z5544,Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z6850 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455⟩,⟨⟨Z927,(R (R Z4877 u8 8) u103 103),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5723,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R Z7376 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),Z4935,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1657 u80 80),(R Z5791 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2612 113),Z7541,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z4094,Z277,Z277⟩,⟨Z1169,(R Z5214 u103 103),Z1169,Z1169⟩,⟨(R u98 Z1963 98),Z6182,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2927 113),Z7835,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z489,Z4530,Z489,Z489⟩,⟨Z1348,Z5434,Z1348,Z1348⟩,⟨Z2229,Z6654,Z2229,Z2229⟩,(R u127 Z3255 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4814 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5596,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6987,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4973,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5954 u68 68),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2719 113),(R Z7626 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4211,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1198,(R Z5239 u103 103),Z1198,Z1198⟩,⟨Z2000,Z6278,Z2000,Z2000⟩,Z2991⟩,⟨⟨Z528,(R Z4627 u103 103),Z528,Z528⟩,⟨Z1380,Z5468,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6719 u68 68),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3325⟩,⟨⟨(R Z774 u80 80),(R Z4833 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),Z5641,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,(R Z7166 u64 64),Z2475,Z2475⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3975 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,Z5002,Z1112,Z1112⟩,⟨(R u44 Z1826 44),(R (R Z6026 u64 64) u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2777,Z7662,Z2777,Z2777⟩⟩,⟨⟨Z383,Z4322,Z383,Z383⟩,⟨Z1241,Z5263,Z1241,Z1241⟩,⟨Z2071,Z6426,Z2071,Z2071⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z551,(R Z4740 u8 8),Z551,Z551⟩,⟨Z1408,(R Z5524 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2304 45),(R Z6806 u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3370⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4859 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u78 78),Z5696,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2514 113),Z7279,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4031 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z5024,Z1142,Z1142⟩,⟨(R u109 Z1906 109),(R Z6098 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2843 56),Z7725,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,Z5292,Z1311,Z1311⟩,⟨(R u44 Z2152 44),Z6514,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3182 u64 64)⟩,⟨⟨Z573,(R Z4777 u8 8),Z573,Z573⟩,⟨Z1440,Z5552,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R Z6869 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨Z953,(R Z4884 u8 8),Z953,Z953⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5732,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7493,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1026 84),Z4956,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5809,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7545 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z4103,Z289,Z289⟩,⟨Z1173,Z5220,Z1173,Z1173⟩,⟨(R u98 Z1969 98),Z6210,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2939 113),(R Z7847 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z501,Z4535,Z501,Z501⟩,⟨Z1355,Z5438,Z1355,Z1355⟩,⟨Z2235,Z6667,Z2235,Z2235⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R (R Z4818 u8 8) u103 103),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1484 93),Z5606,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z7022,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3864,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1082 93),Z4981,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1788,(R Z5974 u68 68),Z1788,Z1788⟩,⟨Z2734,Z7639,Z2734,Z2734⟩⟩,⟨⟨Z331,(R Z4222 u103 103),Z331,Z331⟩,⟨(R u56 Z1205 56),Z5245,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,(R Z2996 u124 124)⟩,⟨⟨Z534,Z4655,Z534,Z534⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨(R u44 Z2253 44),(R Z6756 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3335⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4840 u8 8),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1505 29),Z5658,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z7207,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3991 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R u44 Z1836 44),Z6046,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2781 u120 120),(R Z7666 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4342,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u29 Z1255 29),Z5270,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6442,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z559,(R Z4744 u8 8),Z559,Z559⟩,⟨Z1412,Z5530,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6824 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3382⟩,⟨⟨(R Z906 u20 20),(R Z4863 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),Z5710,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7291 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z5034 u103 103),Z1146,Z1146⟩,⟨Z1940,Z6122,Z1940,Z1940⟩,⟨(R u56 Z2850 56),Z7782,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨(R u98 Z2179 98),Z6578,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3198⟩,⟨⟨Z579,(R Z4799 u8 8),Z579,Z579⟩,⟨Z1445,(R Z5559 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2335 45),(R Z6875 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R Z960 u20 20),(R Z4896 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1620 16),Z5741,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2576 49),Z7506,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4961,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u98 Z1753 98),(R Z5826 u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7560 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4195,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1184,Z5225,Z1184,Z1184⟩,⟨Z1982,Z6238,Z1982,Z1982⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z508 u78 78),(R Z4559 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1359,Z5454,Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z6678,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨Z724,(R Z4824 u8 8),Z724,Z724⟩,⟨(R u93 Z1489 93),Z5620,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z7030 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5986 u68 68),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u56 Z2747 56),Z7652,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z343,Z4230,Z343,Z343⟩,⟨(R u84 Z1228 84),Z5252,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 Z2036 56),Z6382,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z542,Z4687,Z542,Z542⟩,⟨Z1394,Z5494,Z1394,Z1394⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6761 u68 68),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3351⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4847 u8 8),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1509 29),Z5670,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z7233,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3591⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4006 u8 8),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1122,(R Z5013 u103 103),Z1122,Z1122⟩,⟨(R u98 Z1847 98),Z6066,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2785,(R Z7677 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4378,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨(R u93 Z1287 93),Z5278,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6462,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z563,(R Z4769 u8 8),Z563,Z563⟩,⟨(R u60 Z1417 60),Z5535,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R (R Z6828 u64 64) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨(R u84 Z922 84),(R Z4870 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),(R Z5717 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R Z7342 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,⟨Z1153,Z5042,Z1153,Z1153⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨(R u56 Z2859 56),Z7803,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u14 Z471 14),Z4495,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1330,Z5421,Z1330,Z1330⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,(R Z3207 u125 125)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4803 u8 8),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u84 Z1453 84),Z5566,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6948,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3489⟩,⟨⟨(R u84 Z970 84),Z4925,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1643,(R Z5761 u103 103),Z1643,Z1643⟩,⟨(R u49 Z2588 49),(R Z7511 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z988,Z4930,Z988,Z988⟩,⟨Z1654,Z5774,Z1654,Z1654⟩,⟨(R u113 Z2603 113),Z7534,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4087,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1161,Z5211,Z1161,Z1161⟩,⟨(R u98 Z1957 98),(R Z6166 u64 64),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7811 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4523 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1342,Z5426,Z1342,Z1342⟩,⟨Z2204,Z6614,Z2204,Z2204⟩,(R u127 Z3244 127)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4808 u8 8),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1473 29),Z5579,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),Z6973,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z4970,Z1042,Z1042⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5855,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2708 113),Z7623,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z316,Z4206,Z316,Z316⟩,⟨Z1195,Z5236,Z1195,Z1195⟩,⟨Z1996,Z6262,Z1996,Z1996⟩,Z2979⟩,⟨⟨Z519,Z4603,Z519,Z519⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6690,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3319⟩,⟨⟨(R Z771 u80 80),(R (R Z4830 u8 8) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5632,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2450 16),(R Z7162 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,(R Z4994 u103 103),Z1107,Z1107⟩,⟨Z1818,(R Z6014 u68 68),Z1818,Z1818⟩,⟨Z2768,Z7658,Z2768,Z2768⟩⟩,⟨⟨(R Z351 u103 103),Z4247,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1235,(R Z5260 u103 103),Z1235,Z1235⟩,⟨(R Z2052 u8 8),Z6402,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u127 Z3044 127)⟩,⟨⟨Z547,(R Z4737 u8 8),Z547,Z547⟩,⟨Z1403,Z5516,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z6794 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4853 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5688,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z7244,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4026 u8 8),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1138,(R Z5021 u103 103),Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z6086,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u127 Z2831 127),(R Z7686 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4403,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z5286 u103 103),Z1307,Z1307⟩,⟨(R Z2133 u97 97),Z6486,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3179 u64 64)⟩,⟨⟨Z568,(R Z4774 u8 8),Z568,Z568⟩,⟨(R u60 Z1426 60),Z5545,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),(R Z6851 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456⟩,⟨⟨Z928,(R (R Z4878 u8 8) u103 103),Z928,Z928⟩,⟨(R u93 Z1591 93),(R Z5726 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z7390,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1020 84),Z4952,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1658 u80 80),Z5796,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2613 113),Z7542,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z4095,Z283,Z283⟩,⟨Z1170,Z5215,Z1170,Z1170⟩,⟨Z1966,Z6186,Z1966,Z1966⟩,⟨(R u113 Z2928 113),(R Z7836 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4531,Z495,Z495⟩,⟨Z1349,(R Z5435 u103 103),Z1349,Z1349⟩,⟨Z2230,Z6658,Z2230,Z2230⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4815 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1479 29),Z5598,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2384 45),Z7004,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4974,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5958 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2720 113),Z7627,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4215,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1199,Z5240,Z1199,Z1199⟩,⟨Z2001,Z6282,Z2001,Z2001⟩,(R Z2993 u124 124)⟩,⟨⟨Z529,(R Z4631 u103 103),Z529,Z529⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6748 u68 68),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3327⟩,⟨⟨Z776,(R Z4836 u8 8),Z776,Z776⟩,⟨(R u29 Z1502 29),Z5645,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u108 108),Z7180,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨(R u44 Z1827 44),Z6030,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2778,Z7663,Z2778,Z2778⟩⟩,⟨⟨Z389,Z4326,Z389,Z389⟩,⟨(R u84 Z1244 84),Z5266,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2074,Z6430,Z2074,Z2074⟩,(R u60 Z3056 60)⟩,⟨⟨Z555,(R Z4741 u8 8),Z555,Z555⟩,⟨Z1409,Z5525,Z1409,Z1409⟩,⟨(R u45 Z2307 45),(R Z6820 u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3372⟩,⟨⟨Z883,(R (R Z4860 u8 8) u103 103),Z883,Z883⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩⟩,⟨⟨⟨(R Z218 u13 13),(R Z4042 u8 8),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1143,Z5027,Z1143,Z1143⟩,⟨(R u109 Z1917 109),Z6106,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2844 56),(R Z7726 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R Z2161 u34 34),Z6522,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3183⟩,⟨⟨(R u44 Z574 44),(R Z4778 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1441 84),Z5553,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2332 45),(R Z6870 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨Z954,(R Z4887 u8 8),Z954,Z954⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5733,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2557 113),Z7501,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1028 84),Z4957,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u98 Z1749 98),(R Z5817 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2617 113),(R Z7556 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4114,Z292,Z292⟩,⟨Z1174,Z5222,Z1174,Z1174⟩,⟨Z1974,Z6214,Z1974,Z1974⟩,⟨(R Z2942 u125 125),(R Z7848 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z505,Z4546,Z505,Z505⟩,⟨Z1356,Z5441,Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R Z6670 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4819 u8 8),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1485 93),(R Z5609 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z7027,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4982,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R Z5978 u68 68),Z1789,Z1789⟩,⟨(R u56 Z2738 56),Z7640,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z332,(R Z4223 u103 103),Z332,Z332⟩,⟨(R u56 Z1210 56),Z5247,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2031,Z6358,Z2031,Z2031⟩,(R Z2998 u124 124)⟩,⟨⟨Z537,Z4666,Z537,Z537⟩,⟨Z1385,(R Z5483 u103 103),Z1385,Z1385⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6758 u68 68),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3337⟩,⟨⟨(R u16 Z784 16),(R Z4842 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5661,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7210,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,Z5007,Z1119,Z1119⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨(R Z2782 u120 120),Z7673,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z402 u68 68),Z4351,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u29 Z1266 29),Z5272,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R Z6446 u64 64),Z2083,Z2083⟩,(R u60 Z3067 60)⟩,⟨⟨Z560,(R Z4745 u8 8),Z560,Z560⟩,⟨Z1413,Z5532,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z6825 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩,⟨⟨(R Z907 u20 20),(R Z4866 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),Z5711,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z7308,Z2522,Z2522⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z5036,Z1147,Z1147⟩,⟨(R Z1945 u34 34),Z6134,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u56 Z2852 56),Z7783,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 Z460 14),Z4462,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨(R u98 Z2180 98),Z6582,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3199⟩,⟨⟨(R u44 Z580 44),(R Z4800 u8 8),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u84 Z1447 84),(R Z5560 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6876 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3470⟩,⟨⟨(R u84 Z967 84),Z4922,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1623 16),Z5745,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2578 49),Z7508,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4964,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u98 Z1754 98),(R Z5830 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u84 Z2664 84),(R Z7565 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z298 u78 78),Z4198,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1186,Z5228,Z1186,Z1186⟩,⟨Z1983,Z6242,Z1983,Z1983⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z510 u78 78),Z4567,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z6682,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3306⟩,⟨⟨(R u16 Z729 16),(R Z4826 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),Z5623,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7087,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z4986,Z1096,Z1096⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5994 u68 68),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u56 Z2748 56),Z7654,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z347,Z4233,Z347,Z347⟩,⟨Z1229,Z5253,Z1229,Z1229⟩,⟨(R u56 Z2038 56),Z6386,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z543,Z4702,Z543,Z543⟩,⟨Z1395,Z5497,Z1395,Z1395⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6771 u68 68),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3352⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4849 u8 8),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5674,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2505 49),Z7235,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4007 u8 8),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨Z1850,Z6070,Z1850,Z1850⟩,⟨(R Z2786 u120 120),Z7678,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z406,Z4387,Z406,Z406⟩,⟨(R u93 Z1292 93),Z5279,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6470,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z564,(R Z4770 u8 8),Z564,Z564⟩,⟨Z1419,Z5536,Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6831 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451⟩,⟨⟨(R u84 Z923 84),(R Z4871 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5718,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z7345,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4074,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1154,Z5045,Z1154,Z1154⟩,⟨(R Z1949 u34 34),Z6154,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7804,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u14 Z472 14),Z4515,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1332,Z5422,Z1332,Z1332⟩,⟨(R u44 Z2191 44),(R Z6598 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u44 Z585 44),(R Z4804 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1456 84),Z5567,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2356 109),Z6950,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩,⟨⟨(R u84 Z971 84),Z4926,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1645,(R Z5762 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2589 49),Z7514,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32006 ok32006)
