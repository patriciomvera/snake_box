import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s24179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297596391964716) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 9298059838636526469184) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078755400) (lf 7305658325498614562824) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443662517)) (node (node (lf 110511187370119) (lf 11678122030) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416606375) (lf 1044920335097200652) (lf 12416606375) (lf 12416606375)) (node (lf 15101272265) (lf 10066984982) (lf 15101272265) (lf 15101272265)) (lf 3326217)) (node (node (lf 99516071190675) (lf 963853888912982040) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074909) (lf 1130504672546062372) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 16509747280) (lf 1876131) (lf 1876131)) (lf 3490139)) (node (node (lf 319523) (lf 138551351017536) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 972885282054144068) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930637) (lf 101160438923312) (lf 68727060930637) (lf 68727060930637)) (lf 13087473688))) (node (node (node (lf 1597587) (lf 1135002774548742190) (lf 1597587) (lf 1597587)) (node (lf 131404458746023) (lf 1135030259721961548) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832836757) (lf 91268860657676) (lf 14832836757) (lf 14832836757)) (lf 7986683961)) (node (node (lf 1155085) (lf 864786795630952494) (lf 1155085) (lf 1155085)) (node (lf 1107989974287171734) (lf 10403086356) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056415) (lf 135250937036836) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 882796796832153638) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 17181868148) (lf 7852564549) (lf 7852564549)) (lf 3342701)) (node (node (lf 1026919682161262724) (lf 783720898263105580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 138003205521488) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135039063399415980) (lf 140753058463792) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 1008913529116033048))) (node (node (node (lf 11074117765) (lf 1135014321366990912) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1130511267736879112) (lf 7583834161) (lf 7583834161)) (node (lf 65426915254295) (lf 140746884251660) (lf 65426915254295) (lf 65426915254295)) (lf 14020088509751603462204)) (node (node (lf 774704907278172292) (lf 131951059927116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115288703129) (lf 11007123492) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 14496235568) (lf 16980386013) (lf 16980386013)) (lf 3375425)) (node (node (lf 48929945329673) (lf 9298122869240100470812) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 138001863180336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 8707691955289546227748) (lf 7449927751) (lf 7449927751)) (lf 3375485)) (node (node (lf 7046750217) (lf 963864884029259820) (lf 7046750217) (lf 7046750217)) (node (lf 1044953874296258756) (lf 1071984265065775208) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856946257) (lf 1153040265016705092) (lf 62129856946257) (lf 62129856946257)) (lf 963856087936163868))) (node (node (node (lf 9597689991) (lf 1135039060579942512) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593222676) (lf 1130484879725854732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 90169885884436) (lf 1777753) (lf 1777753)) (lf 141304157569216)) (node (node (lf 79724123619464) (lf 138548666662936) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564851) (lf 14496235547) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 118760409858116) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293511)) (node (node (lf 972878684850651272) (lf 117659421818926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681079912863791333380) (lf 882806692436803640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 860233) (lf 828753594659766310) (lf 860233) (lf 860233)) (lf 1335440)) (node (node (lf 11745452171) (lf 8855446057362144362542) (lf 11745452171) (lf 11745452171)) (node (lf 16040681671) (lf 101164197019656) (lf 16040681671) (lf 16040681671)) (lf 1153054011731837160) (lf 13422362691)))) (node (node (node (node (lf 1106053) (lf 94568939356204) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 8855446067257749012544) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761491) (lf 1153012773199069192) (lf 1761491) (lf 1761491)) (lf 16443547829)) (node (node (lf 110511187435657) (lf 1179724) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819308695) (lf 1130537656284774412) (lf 12819308695) (lf 12819308695)) (node (lf 1008925627905540248) (lf 1044917583902015510) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244303)) (node (node (lf 12147925139) (lf 94568469331996) (lf 12147925139) (lf 12147925139)) (node (lf 8389107741) (lf 1130512369127571492) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 17181638744) (lf 1892515) (lf 1892515)) (lf 3408225)) (node (node (lf 1368227) (lf 131954818023496) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1062957274601717828) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630630988) (lf 140749836845104) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 810737553325326360))) (node (node (node (lf 1409359877) (lf 98961147322420) (lf 1409359877) (lf 1409359877)) (node (lf 1071952929991475342) (lf 698140414741495816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482309) (lf 118756651761676) (lf 16443482309) (lf 16443482309)) (lf 7047159865)) (node (node (lf 9887797121270128132100) (lf 864790094165835828) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737953542169) (lf 85222083657748) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 11140726822) (lf 1728667) (lf 1728667)) (lf 3391789)) (node (node (lf 10268893319) (lf 810733699934355484) (lf 10268893319) (lf 10268893319)) (node (lf 12953575599) (lf 137999850012710) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 7231871364596804927524) (lf 15638241477) (lf 15638241477)) (lf 3408241)) (node (node (lf 11745419399) (lf 810742496027377708) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745161) (lf 138004547862608) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 140753998102576) (lf 7584210991) (lf 7584210991)) (lf 1134990677303123992))) (node (node (node (lf 13221798021) (lf 1135017070347386952) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 972862740790706184) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 9529851918) (lf 122610110881991) (lf 122610110881991)) (lf 9445872513900345000124)) (node (node (lf 148437156880394) (lf 6420169582758764707864) (lf 148437156880394) (lf 148437156880394)) (node (lf 499739) (lf 1269808) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 16375513136) (lf 16980353181) (lf 16980353181)) (lf 3506497)) (node (node (lf 10330573028832560971784) (lf 98967589650476) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441906360) (lf 16844980272) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 7969876235535350530084) (lf 16577798375) (lf 16577798375)) (lf 3473789)) (node (node (lf 3825508361) (lf 9298122878036193493036) (lf 3825508361) (lf 3825508361)) (node (lf 1044953874296258696) (lf 140754334580840) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856716849) (lf 1062977062656868432) (lf 62129856716849) (lf 62129856716849)) (lf 1135014318951071772))) (node (node (node (lf 10134610055) (lf 810731505474502680) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 747682759690207244) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 9932767252) (lf 5973401673) (lf 5973401673)) (lf 1157563658807279808)) (node (node (lf 9731932296) (lf 8855211858086892765208) (lf 9731932296) (lf 9731932296)) (node (lf 1466539) (lf 15838961772) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 17181474884) (lf 123709958095064) (lf 123709958095064)) (lf 3457357)) (node (node (lf 1269899) (lf 105565196386356) (lf 1269899) (lf 1269899)) (node (lf 13490495621) (lf 138001057972280) (lf 13490495621) (lf 13490495621)) (node (lf 131957033582820) (lf 140748628820006) (lf 131957033582820) (lf 131957033582820)) (lf 95668451541038)) (node (node (lf 59926403964941) (lf 9298023803242437673012) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040648847) (lf 118756383326216) (lf 16040648847) (lf 16040648847)) (lf 140753663525096) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 1008900885470511148) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1135017065582264392) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1098953083654111240) (lf 14430134419) (lf 14430134419)) (lf 16577880279)) (node (node (lf 900803497552822404) (lf 16912613500) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16577405079) (lf 1130494775464869902) (lf 16577405079) (lf 16577405079)) (node (lf 12765570287955020955674) (lf 107763145932836) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408153)) (node (node (lf 99516071190661) (lf 109961632350236) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980123837) (lf 1130533259848810532) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 17181769832) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 3557138469) (lf 16107044940) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874311) (lf 1130538759554515012) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 140750776483888) (lf 139104127639725) (lf 139104127639725)) (lf 900803493190197272))) (node (node (node (lf 4630618117) (lf 1080962877555081268) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 1130493675550572552) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679371776148) (lf 9002749775282748817420) (lf 990910679371776148) (lf 990910679371776148)) (lf 1693417238545760312)) (node (node (lf 86321394720901) (lf 105562780565568) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825639449) (lf 1130531059751780372) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 130853024677926) (lf 1810525) (lf 1810525)) (lf 3277107)) (node (node (lf 14429642887) (lf 8265006121918684200988) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568176) (lf 1062940781927301158) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 828752495148138532) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 3825524773) (lf 9297969755648862617644) (lf 3825524773) (lf 3825524773)) (node (lf 110514274869385) (lf 135250333057104) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 1044936275599687736) (lf 16175194343) (lf 16175194343)) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 131954482479180) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1130533257969762312) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 17181032462) (lf 135804653068487) (lf 135804653068487)) (lf 210014640652350)) (node (node (lf 96216999387271) (lf 95667712540696) (lf 96216999387271) (lf 96216999387271)) (node (lf 417835) (lf 13153894427) (lf 417835) (lf 417835)) (node (lf 778327) (lf 108863999754296) (lf 778327) (lf 778327)) (lf 3195205)) (node (node (lf 101715094446217) (lf 117659287601196) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 129752774836272) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 9076689887159191650340) (lf 16040911047) (lf 16040911047)) (lf 3383707)) (node (node (lf 7046897713) (lf 7379508373079091216430) (lf 7046897713) (lf 7046897713)) (node (lf 1663115) (lf 140754334679156) (lf 1663115) (lf 1663115)) (lf 62129454063665) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 963853892805378072) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 828747552983023628) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 7969732111551181389844) (lf 6510288921) (lf 6510288921)) (lf 3350935)) (node (node (lf 12013707411) (lf 783709903146827800) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 16510050422) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 129755660517446) (lf 140752589652184) (lf 140752589652184)) (lf 3211601)) (node (node (lf 10478164998020038606860) (lf 123157382692916) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664485213765386246) (lf 1071957876786708536) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131957033566408) (lf 1153022670817132582) (lf 131957033566408) (lf 131957033566408)) (lf 107215269789760)) (node (node (lf 59926403915789) (lf 1080962874132234292) (lf 59926403915789) (lf 59926403915789)) (node (lf 130855441318030) (lf 17180983304) (lf 130855441318030) (lf 130855441318030)) (lf 16443662515) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 1135014320024813612) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 9298239987019668127816) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443400389) (lf 1062924286098538504) (lf 16443400389) (lf 16443400389)) (lf 7986913369)) (node (node (lf 9597722763) (lf 94567664287788) (lf 9597722763) (lf 9597722763)) (node (lf 855785096216887446) (lf 1130531059349127182) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056413) (lf 127554355527716) (lf 2056413) (lf 2056413)) (lf 3440925)) (node (node (lf 10537312389) (lf 131951865233436) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 91269867372582) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 17181802604) (lf 7315726437) (lf 7315726437)) (lf 3178861)) (node (node (lf 125905692565637) (lf 138552827412566) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 1044943975603830854) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127590573) (lf 130849266335792) (lf 139104127590573) (lf 139104127590573)) (lf 107212584878104))) (node (node (node (lf 10000343173) (lf 107215269232704) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 137997836484616) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269854576788) (lf 7969876222341210996748) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2072701)) (node (node (lf 6346382602072256233604) (lf 963880281084444744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 466969) (lf 882790749182656534) (lf 466969) (lf 466969)) (node (lf 8389369933) (lf 12348489776) (lf 8389369933) (lf 8389369933)) (lf 3359035)) (node (node (lf 31337759301653) (lf 963856087936237596) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187618913452080) (lf 1130537658029604902) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9003074085041038983332) (lf 140748494602276) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251)) (node (node (lf 3288653833) (lf 900814488574951468) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906181) (lf 1130537661385048152) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 9003074058645175894072) (lf 16040911023) (lf 16040911023)) (lf 878307490923020316))) (node (node (node (lf 4764852231) (lf 1135024764781297750) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 1130538755527983112) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 9002749776382260445198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224686273)) (node (node (lf 11745222791) (lf 10201169944) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 13288824902) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 135252279214136) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 972861642219094152) (lf 98967723868206) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1728707) (lf 138005084799024) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 8707908128071660404772) (lf 15503777959) (lf 15503777959)) (lf 3539327)) (node (node (lf 3154485291) (lf 900815588086579246) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 7305586267904576503816) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107241) (lf 13087703092))) (node (node (node (lf 4899151881) (lf 864776900026302492) (lf 4899151881) (lf 4899151881)) (node (lf 9002857885867424759956) (lf 85221547048972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1153055654958497812) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 1220629) (lf 864774696439644184) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 747687708499165220) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 15570108496) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 990895282651873428) (lf 12885524544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503794375) (lf 891820488761327684) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 8707908129171172032550) (lf 16040943819) (lf 16040943819)) (lf 138551552508028)) (node (node (lf 90673421238059478307651596) (lf 9298167918430513791028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 9002749773083725561864) (lf 53331750395977) (lf 53331750395977)) (lf 8389566579) (lf 16912769148))))) (node (node (node (node (node (lf 90117) (lf 810742501865848876) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 963875879145537600) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052884082760) (lf 747672310303211528) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16980549861)) (node (node (lf 84122371432581) (lf 12080775220) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416606359) (lf 1130531059214909452) (lf 12416606359) (lf 12416606359)) (node (lf 15101272217) (lf 135249997512726) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 10268876947) (lf 8855401009271242670104) (lf 10268876947) (lf 10268876947)) (node (lf 8389107765) (lf 882795697320525860) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 2097232) (lf 1925351) (lf 1925351)) (lf 3539291)) (node (node (lf 352291) (lf 13422395464) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1130522266879852612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 1044936275599491120) (lf 68727060930605) (lf 68727060930605)) (lf 774702703288090648))) (node (node (node (lf 7158066364012550996100) (lf 864790095440904244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 9298167937122211463254) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449541) (lf 9395634188) (lf 16443449541) (lf 16443449541)) (lf 7852597337)) (node (node (lf 24740957888523) (lf 95667175915566) (lf 24740957888523) (lf 24740957888523)) (node (lf 1107989973884518550) (lf 738675560972320788) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1826971) (lf 17181212708) (lf 1826971) (lf 1826971)) (lf 3326245)) (node (node (lf 10256777027746147745798) (lf 8855211860285916020764) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 532543) (lf 1130511269750145062) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 17181884534) (lf 6778560549) (lf 6778560549)) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 7895990184446622285868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 127553751547984) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598572) (lf 140753326932016) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1080953530968047640))) (node (node (node (lf 13221601413) (lf 109964249628744) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1130512367248523272) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 8707836057283482812428) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719085)) (node (node (lf 774704907479523460) (lf 138548129792076) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105565532881048) (lf 16845668388) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101304989) (lf 15570108464) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 10330428896601853558792) (lf 8855446047466539712540) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231151800) (lf 108862053597232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 9002839860469435924516) (lf 7986798663) (lf 7986798663)) (lf 3391869)) (node (node (lf 3825606693) (lf 1008900880974053420) (lf 3825606693) (lf 3825606693)) (node (lf 972888033719779464) (lf 1130534363923857512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856946225) (lf 1062968266563715152) (lf 62129856946225) (lf 62129856946225)) (lf 1080953531236483100))) (node (node (node (lf 10134560903) (lf 702645114417414168) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 698140415009931276) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 9932505108) (lf 53332287348809) (lf 53332287348809)) (lf 141304157438144)) (node (node (lf 79724123619464) (lf 774702703892070424) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564843) (lf 14496784472) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 127556503011396) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342663)) (node (node (lf 237595) (lf 123156980039726) (lf 237595) (lf 237595)) (node (lf 11953940559313576148996) (lf 1130511270958104632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 91264834207782) (lf 132506789404873) (lf 132506789404873)) (lf 1179715)) (node (node (lf 15772016811) (lf 864790089602433076) (lf 15772016811) (lf 15772016811)) (node (lf 13624729743) (lf 107761266884616) (lf 13624729743) (lf 13624729743)) (lf 132507124990184) (lf 13423370312)))) (node (node (node (node (lf 1138821) (lf 107213927055404) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 9298167925027583557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 828737101985349640) (lf 1990867) (lf 1990867)) (lf 1135041812513980596)) (node (node (lf 684626317392527492) (lf 14362476630) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16577454265) (lf 1107970729880502284) (lf 16577454265) (lf 16577454265)) (node (lf 778333) (lf 91270471270436) (lf 778333) (lf 778333)) (lf 3293461)) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559221) (lf 1044925283906158628) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 129757942218856) (lf 1990891) (lf 1990891)) (lf 3440993)) (node (node (lf 1400995) (lf 138551887888456) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1071964473856475204) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 107757508788272) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878300893584719896))) (node (node (node (lf 4630585349) (lf 963869287243235380) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 10402988040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832672917) (lf 129751768203276) (lf 14832672917) (lf 14832672917)) (lf 1693418338862825528)) (node (node (lf 86321394720907) (lf 900818891184865332) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362543157) (lf 137998641790996) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 118758396592166) (lf 2056395) (lf 2056395)) (lf 3457325)) (node (node (lf 118207768879239) (lf 7896017197248293535772) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564847) (lf 1130522264866586662) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 8707610890496253411364) (lf 15638241445) (lf 15638241445)) (lf 3457393)) (node (node (lf 15503581351) (lf 7896017206044386557996) (lf 15503581351) (lf 15503581351)) (node (lf 99135754527523827993837576) (lf 138004682096720) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13503521126143666995246) (lf 882806687403638840) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1135014318682636312))) (node (node (node (lf 7231862348606289805445) (lf 117658683621452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 1130522262853320712) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 101164599672846) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513899808129212)) (node (node (lf 148437156880390) (lf 702645109854011416) (lf 148437156880390) (lf 148437156880390)) (node (lf 516147) (lf 2056240) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 16509747248) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 138003205521456) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 7969885242734605287460) (lf 15638257863) (lf 15638257863)) (lf 3506557)) (node (node (lf 7046897701) (lf 8855446056262632734764) (lf 7046897701) (lf 7046897701)) (node (lf 1044953874296242312) (lf 1130537662727225452) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722695761) (lf 1071984262045827152) (lf 62129722695761) (lf 62129722695761)) (lf 11544059948))) (node (node (node (lf 11208351879) (lf 864774701003046936) (lf 11208351879) (lf 11208351879)) (node (lf 134702859493557) (lf 1130494775330652172) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401625) (lf 127553281785876) (lf 5973401625) (lf 5973401625)) (lf 3187075)) (node (node (lf 1543675923) (lf 6641611576436974796824) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 16846258284) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 13288210502) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490125)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 1130522266074546232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 828753596270444582) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 107214061830190)) (node (node (lf 26941055082509) (lf 900818886621462580) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845455) (lf 127552476479496) (lf 16040845455) (lf 16040845455)) (lf 7986913395) (lf 14362894422)))) (node (node (node (node (lf 1138823) (lf 1080958479508570156) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 8855401035659521736776) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 140746615554056) (lf 14564352197) (lf 14564352197)) (lf 16577781975)) (node (node (lf 900803498022609030) (lf 783720902826508332) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16577355943) (lf 137998239137806) (lf 16577355943) (lf 16577355943)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 3424537)) (node (node (lf 10268876933) (lf 10469605404) (lf 10268876933) (lf 10268876933)) (node (lf 12685058221) (lf 1071946881670430756) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 130857722298476) (lf 1990819) (lf 1990819)) (lf 3539297)) (node (node (lf 88255274414894044026257412) (lf 16912449612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 140750642962500) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 118753162035248) (lf 139104396091621) (lf 139104396091621)) (lf 900827138058944536))) (node (node (node (lf 4630683653) (lf 1135006073083625524) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 747682759421771784) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854691476) (lf 1153011673955860492) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2072827)) (node (node (lf 95117487743109) (lf 1080969473349779520) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543129) (lf 10403102742) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 134151559610406) (lf 6510321741) (lf 6510321741)) (lf 3309875)) (node (node (lf 963853893275631750) (lf 8855301932278463594524) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1441187619047702584) (lf 1130533259983028262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1044925280483147812) (lf 16443547845) (lf 16443547845)) (lf 3375481)) (node (node (lf 2617548809) (lf 7379562415175108132908) (lf 2617548809) (lf 2617548809)) (node (lf 128107668906183) (lf 138005219033168) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507192058031) (lf 1062950674377605176) (lf 132507192058031) (lf 132507192058031)) (lf 774708756574732316))) (node (node (node (lf 4764803079) (lf 138546787221571) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579221) (lf 1130534357481406472) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 7231862345302922264590) (lf 135804116066455) (lf 135804116066455)) (lf 210014640521278)) (node (node (lf 9731956871) (lf 98966247473176) (lf 9731956871) (lf 9731956871)) (node (lf 417819) (lf 13154607172) (lf 417819) (lf 417819)) (node (lf 15101321431) (lf 12348686392) (lf 15101321431) (lf 15101321431)) (lf 3227973)) (node (node (lf 119307280490633) (lf 123156845821996) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 138004547862576) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1153030367264423972) (lf 16040911015) (lf 16040911015)) (lf 3408255)) (node (node (lf 7046832137) (lf 8264952088618760306734) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 76974940848136) (lf 59928820162629) (lf 59928820162629)) (lf 13577312605488510992432) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 1134990678645768216) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 882790748511567884) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973286937) (lf 9002839851673342902292) (lf 5973286937) (lf 5973286937)) (lf 3449251)) (node (node (lf 14161191059) (lf 7895990173451506008088) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 16846340214) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 135253218738246) (lf 843877) (lf 843877)) (lf 3244369)) (node (node (lf 85837127663780156267462668) (lf 131953475846196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736542807803314182) (lf 1130537659237564472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 882796791798988838) (lf 7449976939) (lf 7449976939)) (lf 13087408204)) (node (node (lf 90671650296583557193433100) (lf 1135006070465986612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130856783528078) (lf 738665108900970504) (lf 130856783528078) (lf 130856783528078)) (lf 16577880275) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 810743601377476654) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1080981565829988428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14161584277) (lf 8707908112678497615880) (lf 14161584277) (lf 14161584277)) (lf 7986913337)) (node (node (lf 13624254603) (lf 963864887921655852) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287270054) (lf 1098963530759962638) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810587) (lf 129753378816036) (lf 1810587) (lf 1810587)) (lf 3473693)) (node (node (lf 12147990677) (lf 138548935098396) (lf 12147990677) (lf 12147990677)) (node (lf 16980091053) (lf 137999849750566) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 135255903092846) (lf 7047258181) (lf 7047258181)) (lf 3195245)) (node (node (lf 810742502000967812) (lf 131956428636256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 1130531063107223622) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135039063399416036) (lf 17180524592) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 963853888912908312))) (node (node (node (lf 11074084997) (lf 1080971125838446656) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 828747552714588168) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 972854491232206860) (lf 1761367) (lf 1761367)) (lf 1711436585663037500)) (node (node (lf 702640716170477700) (lf 1080973871396290632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953526453) (lf 1044920335768289302) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 13153894448) (lf 6241755165) (lf 6241755165)) (lf 3391803)) (node (node (lf 48929945346069) (lf 1134992876326453276) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197744825) (lf 140754334040102) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 7305739405685070168100) (lf 7449944167) (lf 7449944167)) (lf 3506553)) (node (node (lf 7046832167) (lf 7896107278036934131756) (lf 7046832167) (lf 7046832167)) (node (lf 119310502109321) (lf 1108004265991782488) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080995317913796782) (lf 972885277557784644) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 900805692213452828))) (node (node (node (lf 2617434119) (lf 1135024762163740739) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 140747891343368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 9076536752677232869390) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224555201)) (node (node (lf 783705509597364358) (lf 117657945423896) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548459) (lf 16845946950) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 17181376568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211591)) (node (node (lf 972878684850667668) (lf 105564793733166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 138005219033136) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841)) (lf 83572547936280)) (node (node (lf 11745468587) (lf 9298059828740921819182) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 90169080578056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419363565) (lf 12886237248))) (node (node (node (lf 9740205143286557491204) (lf 900805697045331996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002839869819446395028) (lf 137998105182220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 90170020102166) (lf 123709622509769) (lf 123709622509769)) (lf 3178761)) (node (node (lf 29139004497941) (lf 8265006119719660945432) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362575901) (lf 90170355744804) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 15838576720) (lf 1925349) (lf 1925349)) (lf 3359067)) (node (node (lf 990895282651873420) (lf 117660629778496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 1130512371275055172) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 1153049059096592422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878287699444989976)) (node (node (lf 90673421238057828838834188) (lf 9298239976024551850036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 1153011673687425032) (lf 62127843418185) (lf 62127843418185)) (lf 8389566517) (lf 16912449603))))) (node (node (node (node (node (lf 90119) (lf 864785697394393132) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 1008911876090331200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756684) (lf 8707610875103090622472) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 139104664461493)) (node (node (lf 110510650499205) (lf 12886081600) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577405107) (lf 1062934733606715404) (lf 16577405107) (lf 16577405107)) (node (lf 14564270233) (lf 7305658333195195957270) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 99516339626131) (lf 9298122867041077215256) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 1130511269615927332) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 127557845188696) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1044942876092203076) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 1062950674377408560) (lf 62129722466349) (lf 62129722466349)) (lf 878296495538143256))) (node (node (node (lf 1089541) (lf 878307492533633076) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 9298240000213807661152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564237461) (lf 107761535320076) (lf 14564237461) (lf 14564237461)) (lf 7852597305)) (node (node (lf 42333143932933) (lf 1080959577745129518) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515577) (lf 747682760227078164) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 11140464678) (lf 1728715) (lf 1728715)) (lf 3227943)) (node (node (lf 10268893331) (lf 7379481341585722294300) (lf 10268893331) (lf 10268893331)) (node (lf 516143) (lf 1130512369261789222) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 747687701318516772) (lf 15906709733) (lf 15906709733)) (lf 3244399)) (node (node (lf 1368103) (lf 8264925065921484406828) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 138004279394384) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135039063399366828) (lf 140753461166128) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 1080971123154092056))) (node (node (node (lf 11074183301) (lf 963880277192015939) (lf 11074183301) (lf 11074183301)) (node (lf 11289920812058490978322) (lf 85221278613512) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 103367511432038939215151174) (lf 90169483231246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224653533)) (node (node (lf 1171471) (lf 1080981567977685078) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 11141341222) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 15838576688) (lf 2072797) (lf 2072797)) (lf 3440961)) (node (node (lf 10330573028832560988180) (lf 9298167905236374257692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441922748) (lf 138001997414448) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 9076626836764408348708) (lf 6912794663) (lf 6912794663)) (lf 3416479)) (node (node (lf 3288637449) (lf 1080958476085723180) (lf 3288637449) (lf 3288637449)) (node (lf 1044945627757707400) (lf 1130537662458789992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913489) (lf 1071975465952673872) (lf 62129856913489) (lf 62129856913489)) (lf 1080971123422527516))) (node (node (node (lf 11208302727) (lf 10201727000) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 10403020812) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 101165002326036) (lf 6510288983) (lf 6510288983)) (lf 1157563658807279808)) (node (node (lf 9731948684) (lf 7895981166252251250712) (lf 9731948684) (lf 9731948684)) (node (lf 1564827) (lf 15570526312) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 129755526299716) (lf 141302345490649) (lf 141302345490649)) (lf 3490121)) (node (node (lf 1286299) (lf 131953073193006) (lf 1286299) (lf 1286299)) (node (lf 11953940561512599404548) (lf 1130512370469748792) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789388489) (lf 1044926379994775590) (lf 132506789388489) (lf 132506789388489)) (lf 1597584)) (node (node (lf 1417261) (lf 7896071253637961613364) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 108860778528776) (lf 16040681615) (lf 16040681615)) (lf 140753663541484) (lf 622659)))) (node (node (node (node (lf 1204357) (lf 963864889196724268) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674252) (lf 1008916274136842312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728659) (lf 74772159791112) (lf 1728659) (lf 1728659)) (lf 2023543)) (node (node (lf 7379382255801213173892) (lf 15033565280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508055) (lf 1130538755796418572) (lf 12416508055) (lf 12416508055)) (node (lf 761883) (lf 11006246948) (lf 761883) (lf 761883)) (lf 3162391)) (node (node (lf 99516339658901) (lf 98966515908636) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559213) (lf 1130531060825522212) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 130857453863016) (lf 1925315) (lf 1925315)) (lf 3473761)) (node (node (lf 1466531) (lf 14362001484) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1130537660042870852) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 140750642249776) (lf 139104396091627) (lf 139104396091627)) (lf 864780748853870616))) (node (node (node (lf 1409392645) (lf 963869282075697204) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 16845438984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443285653) (lf 135249326424076) (lf 16443285653) (lf 16443285653)) (lf 1693418338862694456)) (node (node (lf 95117487743115) (lf 98965710798900) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825639449) (lf 85222083919892) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 127554489745446) (lf 1663131) (lf 1663131)) (lf 3359023)) (node (node (lf 14429659287) (lf 8264952078723155656732) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 1044926383417786406) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 9002758795676143108132) (lf 16443613413) (lf 16443613413)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 8264952087519248678956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 134150821412944) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 891813886658396216) (lf 16175194347) (lf 16175194347)) (lf 10940022812))) (node (node (node (lf 1105927) (lf 117653516156995) (lf 1105927) (lf 1105927)) (node (lf 1466515) (lf 1044920334828765192) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 130851414065166) (lf 119311441649815) (lf 119311441649815)) (lf 9335178535360133824700)) (node (node (lf 96216999387275) (lf 7895909108658213191704) (lf 96216999387275) (lf 96216999387275)) (node (lf 516139) (lf 12349300792) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 2097200) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 101715094462601) (lf 109962706092076) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 127553751547952) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 8560181053094384680996) (lf 15638257831) (lf 15638257831)) (lf 3539325)) (node (node (lf 7046733833) (lf 9298167914032467279916) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 1108016360619688046) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 140753326932048) (lf 62129722695729) (lf 62129722695729)) (lf 11543273516))) (node (node (node (lf 13355835527) (lf 900803498022076440) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 85221546786828) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 135249863294996) (lf 6510288969) (lf 6510288969)) (lf 3260675)) (node (node (lf 3422724115) (lf 7084333434206809341976) (lf 3422724115) (lf 3422724115)) (node (lf 2056371) (lf 15973179502) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 118760544075846) (lf 140752589668572) (lf 140752589668572)) (lf 3539277)) (node (node (lf 10478164980977407000588) (lf 12080218164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 1044936279022436408) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 8560118003799113007142) (lf 128108541542600) (lf 128108541542600)) (lf 107214464483380)) (node (node (lf 59926672416805) (lf 963869282075770932) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528134) (lf 129751499767816) (lf 130856783528134) (lf 130856783528134)) (lf 7852679219) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 1080971124496269356) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 8855446071655795523656) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449555) (lf 828737103596027912) (lf 16443449555) (lf 16443449555)) (lf 135805928259798)) (node (node (lf 900803498022609028) (lf 864785696119324716) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16577454231) (lf 828747553117241358) (lf 16577454231) (lf 16577454231)) (node (lf 1810643) (lf 11006509092) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 12147957909) (lf 117658213859356) (lf 12147957909) (lf 12147957909)) (node (lf 12685058205) (lf 1130537657895387172) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 134156257230956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)) (node (node (lf 99517413499013) (lf 123159664394326) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 138001997496390) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057823917) (lf 127550328799280) (lf 132507057823917) (lf 132507057823917)) (lf 89620398833688))) (node (node (node (lf 4630814725) (lf 900827140743299136) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 1130494775062216712) (lf 4362477615) (lf 4362477615)) (node (lf 1098997070428668052) (lf 76971183046668) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2056435)) (node (node (lf 95118293082253) (lf 1135012668878323776) (lf 95118293082253) (lf 95118293082253)) (node (lf 532537) (lf 738675561106538518) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 135251071254566) (lf 8389402717) (lf 8389402717)) (lf 3391797)) (node (node (lf 1253401) (lf 900805692481929244) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702576) (lf 1130534359494672422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 1062939679261065252) (lf 16443547813) (lf 16443547813)) (lf 3408249)) (node (node (lf 7046750245) (lf 7896071249239915102252) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125705) (lf 17181139024) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194287) (lf 1098979471933440056) (lf 16175194287) (lf 16175194287)) (lf 783715955829489692))) (node (node (node (lf 1543626759) (lf 138551552344140) (lf 1543626759) (lf 1543626759)) (node (lf 64324987412517) (lf 1130537656016338952) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 7305649321597894688782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014103650366)) (node (node (lf 11745239183) (lf 105563317338136) (lf 11745239183) (lf 11745239183)) (node (lf 11584834534455200006170) (lf 16845930564) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 127555697705016) (lf 1843423) (lf 1843423)) (lf 3293509)) (node (node (lf 119309428007049) (lf 131952938975276) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 138004682096688) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 8560262117887677497380) (lf 16577781959) (lf 16577781959)) (lf 3441023)) (node (node (lf 7046897673) (lf 7379562416274619760686) (lf 7046897673) (lf 7046897673)) (node (lf 44535388872717) (lf 81372987424776) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488242360368) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 10470162460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 1130511268005314572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 1044916484390387732) (lf 15101272279) (lf 15101272279)) (lf 3482023)) (node (node (lf 14161207443) (lf 7084360455804573614104) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 2097307) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 17181491270) (lf 876647) (lf 876647)) (lf 3359063)) (node (node (lf 846763051944411276) (lf 138550545711156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 1130538758749208632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 891803991053746214) (lf 16040960235) (lf 16040960235)) (lf 117660831580246)) (node (node (lf 90673421238059478307651620) (lf 9298122882434240004148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130856783495310) (lf 6789140484234552836104) (lf 130856783495310) (lf 130856783495310)) (lf 9224480056519836713138) (lf 16107044931)))) (node (node (node (node (lf 1597579) (lf 864786796906020910) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 1135024762163740748) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836805) (lf 1153049057083326472) (lf 14832836805) (lf 14832836805)) (lf 7986815065)) (node (node (lf 13624270987) (lf 1080958478233501740) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287270038) (lf 140754333843470) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827027) (lf 130852890460196) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 12147925125) (lf 774704902915325980) (lf 12147925125) (lf 12147925125)) (node (lf 16980091037) (lf 828753601303609382) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 17181818990) (lf 7315693637) (lf 7315693637)) (lf 3244397)) (node (node (lf 1026919682631049378) (lf 138553498501216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 1130533262130511942) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167084) (lf 140751984590896) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 963877532842246168))) (node (node (node (lf 13221568645) (lf 1135012670153392192) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 1130504670667014152) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254343) (lf 1044912086343876620) (lf 65426915254343) (lf 65426915254343)) (lf 1711436585662906428)) (node (node (lf 774698310208405636) (lf 1135017066924834888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416622745) (lf 1107970730551590934) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 13288128560) (lf 8389369885) (lf 8389369885)) (lf 3522875)) (node (node (lf 48929945346057) (lf 8265105201110486532124) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197728441) (lf 101165472088112) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 7969822192339821985828) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 3825524745) (lf 8265042159511796252716) (lf 3825524745) (lf 3825524745)) (node (lf 128106595131529) (lf 1130538760896692312) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 1044942872669454404) (lf 1974385) (lf 1974385)) (lf 900827138327379996))) (node (node (node (lf 4764917767) (lf 1135030262339436640) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 140754333794312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 1153022669206519822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303419248833)) (node (node (lf 79724190736521) (lf 123155503644696) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548443) (lf 1269840) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 108864805060676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227975)) (node (node (lf 7969822186296669536392) (lf 109962840309806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940561512800755778) (lf 17181138992) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584161865) (lf 1153055656032239652) (lf 7584161865) (lf 7584161865)) (lf 107212585435160)) (node (node (lf 11611234443) (lf 1080959575597350958) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 91268592222216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419363561) (lf 12885450816))) (node (node (node (lf 84122371432583) (lf 85771571265564) (lf 84122371432583) (lf 84122371432583)) (node (lf 9002857884217955877012) (lf 972862741059141644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 10066722838) (lf 123709622509721) (lf 123709622509721)) (lf 3211529)) (node (node (lf 10182836929063844724740) (lf 7896107267041817853976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389140541) (lf 137999715532836) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 15972810832) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503909063) (lf 107762542051396) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 1153055656166457382) (lf 1941613) (lf 1941613)) (lf 10939990040)) (node (node (lf 90673421238059478307602444) (lf 900825483691229248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 747672308155727880) (lf 62128917192781) (lf 62128917192781)) (lf 16980549875) (lf 16913031292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827139401121836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 1135012667535753280) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890756680) (lf 9002758780282980319240) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980549813)) (node (node (lf 110511187370117) (lf 13422952520) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819308711) (lf 1071941932861472780) (lf 12819308711) (lf 12819308711)) (node (lf 123709622395033) (lf 140747555078166) (lf 123709622395033) (lf 123709622395033)) (lf 3162383)) (node (node (lf 10537312403) (lf 8855446045267516456984) (lf 10537312403) (lf 10537312403)) (node (lf 8389107757) (lf 891802896575283236) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 135254426697816) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 1130531062973005892) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 1071957873766367280) (lf 68726792233005) (lf 68726792233005)) (lf 783715955561054232))) (node (node (node (lf 872488965) (lf 98966985867316) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 698134917183275016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449493) (lf 9395896332) (lf 16443449493) (lf 16443449493)) (lf 7852466233)) (node (node (lf 42334217805837) (lf 1135002773273673774) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543157) (lf 1130494775867523092) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 101166210285606) (lf 2056403) (lf 2056403)) (lf 3326247)) (node (node (lf 118207768879251) (lf 8264925057125391384604) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581247) (lf 91269867634726) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 6789149506826970382372) (lf 16443580645) (lf 16443580645)) (lf 3285391)) (node (node (lf 10847144907794593103878) (lf 7379508371979579588652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 129752774836304) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 140753863868464) (lf 1957999) (lf 1957999)) (lf 1134996726496591896))) (node (node (node (lf 13221666949) (lf 1080973874818842696) (lf 13221666949) (lf 13221666949)) (node (lf 1482931) (lf 137997836746760) (lf 1482931) (lf 1482931)) (node (lf 119311441748167) (lf 91268994875406) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513900345131196)) (node (node (lf 1215997189164187654) (lf 85772107743256) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499755) (lf 16845684774) (lf 499755) (lf 499755)) (node (lf 1810589) (lf 15972810800) (lf 1810589) (lf 1810589)) (lf 3473729)) (node (node (lf 10330573028832560988168) (lf 95669054717996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140750441922744) (lf 10402529328) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 7305793448880598712356) (lf 16040927463) (lf 16040927463)) (lf 3441021)) (node (node (lf 7046832165) (lf 8855401020266358947884) (lf 7046832165) (lf 7046832165)) (node (lf 8560262138234951729288) (lf 1130538761970434152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856913457) (lf 140751984590928) (lf 62129856913457) (lf 62129856913457)) (lf 1134996726765027356))) (node (node (node (lf 13355786375) (lf 783709907710230552) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 738675560435449868) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 107762072190996) (lf 53332287348761) (lf 53332287348761)) (lf 141303352131776)) (node (node (lf 9731948680) (lf 8264916047727113371672) (lf 9731948680) (lf 9731948680)) (node (lf 2056383) (lf 16846225512) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 135253084520516) (lf 141302345474265) (lf 141302345474265)) (lf 3391821)) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 15369576645) (lf 101165472284728) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 1098969576328527910) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 107213927612460)) (node (node (lf 26941055131661) (lf 8265006135112823734324) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966907023) (lf 9127460872) (lf 14966907023) (lf 14966907023)) (lf 140753663541480) (lf 1597516)))) (node (node (node (node (lf 1335429) (lf 963864884029186092) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 1080973869248512072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1044909887320358920) (lf 16309215443) (lf 16309215443)) (lf 974935)) (node (node (lf 900799099506311300) (lf 16107307120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16577405095) (lf 140747891376140) (lf 16577405095) (lf 16577405095)) (node (lf 778315) (lf 101166076067876) (lf 778315) (lf 778315)) (lf 3277079)) (node (node (lf 10537345173) (lf 105563585773596) (lf 10537345173) (lf 10537345173)) (node (lf 12953559197) (lf 1062939682415673380) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 135255500439656) (lf 1925283) (lf 1925283)) (lf 3490145)) (node (node (lf 1351717) (lf 15033172044) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1107993270875504708) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057873069) (lf 108857020432432) (lf 132507057873069) (lf 132507057873069)) (lf 878307490654584856))) (node (node (node (lf 2483134469) (lf 1008905283517022260) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 738675560167014408) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269854691524) (lf 17181016076) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1693418338057388088)) (node (node (lf 95118293049483) (lf 900825488254632000) (lf 95118293049483) (lf 95118293049483)) (node (lf 466997) (lf 1044920335634071572) (lf 466997) (lf 466997)) (node (lf 9224371956932425629850) (lf 129753513033766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162419)) (node (node (lf 14429642899) (lf 864776895462899740) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568176) (lf 1130531060959739942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1153012775078117412) (lf 15906676933) (lf 15906676933)) (lf 3506545)) (node (node (lf 3288653861) (lf 8855247897879028072492) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147973) (lf 138005084799056) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090799) (lf 9002902921859335503928) (lf 132507192090799) (lf 132507192090799)) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 117660831105100) (lf 1543577607) (lf 1543577607)) (node (lf 1990835) (lf 1130531058946473992) (lf 1990835) (lf 1990835)) (node (lf 135804116164807) (lf 135249460641806) (lf 135804116164807) (lf 135804116164807)) (lf 210014640652382)) (node (node (lf 9731956875) (lf 94568200896536) (lf 9731956875) (lf 9731956875)) (node (lf 516123) (lf 16845832248) (lf 516123) (lf 516123)) (node (lf 794719) (lf 107764488110136) (lf 794719) (lf 794719)) (lf 3178821)) (node (node (lf 119307280507017) (lf 11543347244) (lf 119307280507017) (lf 119307280507017)) (node (lf 614467) (lf 138004279394352) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 9002902910864219226148) (lf 16577847527) (lf 16577847527)) (lf 3359103)) (node (node (lf 3825606665) (lf 9298239971626505338924) (lf 3825606665) (lf 3825606665)) (node (lf 1925323) (lf 1130538762775740532) (lf 1925323) (lf 1925323)) (node (lf 62129722499121) (lf 9076897090125446414440) (lf 62129722499121) (lf 62129722499121)) (lf 13087637548))) (node (node (node (lf 11208417415) (lf 83572548010008) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 137998104920076) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287234073) (lf 738671705970737172) (lf 53332287234073) (lf 53332287234073)) (lf 3318163)) (node (node (lf 10134659219) (lf 7379481339386699038744) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 16846274670) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 127556637229126) (lf 140752589668568) (lf 140752589668568)) (lf 3178833)) (node (node (lf 10478164998020038606868) (lf 117659824472116) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736550504451858498) (lf 1130531062167699512) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131957033582792) (lf 8707691956389057855526) (lf 131957033582792) (lf 131957033582792)) (lf 105564056191040)) (node (node (lf 59926672416781) (lf 1008905279020564532) (lf 59926672416781) (lf 59926672416781)) (node (lf 122059348295822) (lf 135249057988616) (lf 122059348295822) (lf 122059348295822)) (lf 16577896691) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 1135001675037114412) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 9298167929425630068808) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564352149) (lf 8707691939896383438856) (lf 14564352149) (lf 14564352149)) (lf 7986913385)) (node (node (lf 1006739467) (lf 900814493138354220) (lf 1006739467) (lf 1006739467)) (node (lf 16577257623) (lf 882790748645785614) (lf 16577257623) (lf 16577257623)) (node (lf 1810635) (lf 118758262374436) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091061) (lf 140748495478820) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 135255768875116) (lf 1876069) (lf 1876069)) (lf 3309923)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1130522267014070342) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091565) (lf 129749620490288) (lf 139104396091565) (lf 139104396091565)) (lf 83567984533528))) (node (node (node (lf 9463472261) (lf 105564055633984) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 85221278351368) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269451923604) (lf 1098955282677366796) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2056427)) (node (node (lf 95118293049477) (lf 109960827076680) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543129) (lf 85222217875478) (lf 4362543129) (lf 4362543129)) (node (lf 6510321693) (lf 17181229094) (lf 6510321693) (lf 6510321693)) (lf 3424565)) (node (node (lf 13745439023113) (lf 9298059818845317169180) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047669808) (lf 1098969578946330662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 1098968476816900132) (lf 15369543845) (lf 15369543845)) (lf 3424633)) (node (node (lf 3825606695) (lf 8265006130714777223212) (lf 3825606695) (lf 3825606695)) (node (lf 128106595147913) (lf 1130533263338471512) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 1153049060304551992) (lf 16040943791) (lf 16040943791)) (lf 864780749122306076))) (node (node (node (lf 2617368583) (lf 1008923977362178134) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 1107970729612066824) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 8560027918612425900046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304224686305)) (node (node (lf 11745222795) (lf 109961363914776) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 13288128539) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 129754720993336) (lf 1827031) (lf 1827031)) (lf 3342661)) (node (node (lf 828746454143238280) (lf 138550008840236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 134150821412912) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 9076770951952484466724) (lf 16577781927) (lf 16577781927)) (lf 3506559)) (node (node (lf 1400875) (lf 8265006131814288850990) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 6124994647185017716744) (lf 59928820162573) (lf 59928820162573)) (lf 13577312604388730732592) (lf 12080144436))) (node (node (node (lf 1122313) (lf 810733704497758236) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 891797947766325260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 140747421122580) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 8264952076524132401176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 2097403) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 14496235600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 990878240020267148) (lf 109964048269376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430052551) (lf 140749837656120) (lf 14430052551) (lf 14430052551)) (node (lf 15906726091) (lf 140748629082150) (lf 15906726091) (lf 15906726091)) (lf 123158389719136)) (node (node (lf 90673421184014633310388236) (lf 8855446060660679245876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071978770662473870) (lf 8707601867903835865096) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007157) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 878307492130979886) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 1080987063388209228) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482329) (lf 90169349013516) (lf 16443482329) (lf 16443482329)) (lf 7986815033)) (node (node (lf 7453250302387237781643) (lf 810743600102408238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986675349635222) (lf 9932333076) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827019) (lf 134151425392676) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 6641530511650192507012) (lf 7895981168451274506268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 1130504672680280102) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 135256305746036) (lf 7315693605) (lf 7315693605)) (lf 3309933)) (node (node (lf 1026915284114751620) (lf 138554572243056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 140754334302278) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080994218402152620) (lf 1062977062656868400) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1008895936929988632))) (node (node (node (lf 10000375941) (lf 1135012667535679552) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 882790748243132424) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1062926485121794060) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585126035516)) (node (node (lf 774704907479523466) (lf 117657408553036) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953526425) (lf 11006148635) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 655408) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 31337759285257) (lf 8855401011470265925660) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304824) (lf 138001057775664) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 8560118002699601379364) (lf 7986864231) (lf 7986864231)) (lf 3219847)) (node (node (lf 7046897703) (lf 9298059827641410191404) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906121) (lf 1130533264412213352) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856946281) (lf 8707836088069808390212) (lf 62129856946281) (lf 62129856946281)) (lf 107212853313564))) (node (node (node (lf 4765048839) (lf 1135039058432458864) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 1130481581190922252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 140747018469390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304157569248)) (node (node (lf 79724123619464) (lf 131951596797976) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 2056272) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 13153992772) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260743)) (node (node (lf 972878684850667656) (lf 11677564974) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953832472922519257092) (lf 17181925424) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 925801) (lf 1153056755543883812) (lf 925801) (lf 925801)) (lf 107212853870620)) (node (node (lf 15772000427) (lf 8855401021365870575662) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 9127198728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419347177) (lf 13087801408))) (node (node (node (lf 110510650499207) (lf 11543904300) (lf 110510650499207) (lf 110510650499207)) (node (lf 9002857885867424645268) (lf 1130522263121756172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441666201) (lf 108861718052886) (lf 119311441666201) (lf 119311441666201)) (lf 3227913)) (node (node (lf 86321931657363) (lf 8855337958876459368472) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074925) (lf 828752501791981604) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 16375513168) (lf 1876163) (lf 1876163)) (lf 3440987)) (node (node (lf 303139) (lf 131954281152576) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 138001863278660) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 882806686598234160) (lf 68727060930667) (lf 68727060930667)) (lf 10201096216)) (node (node (lf 130303739125925) (lf 7896107289032050409536) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 6789149491433807593480) (lf 62128917192777) (lf 62128917192777)) (lf 139104664576181) (lf 783720904101576748))))))
set_option maxRecDepth 524288 in
private def p24179 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55413f42a186aa0a8272ec1891cb939ae31a8e6a9ccf017c7334ee98652380207bc16701ed17d631a85f4835b06240d6417582ca05d20bec16502f9068e0c381a28343061c0d0419d830e06720cfc187033d15ee31b857a8c9318cc32446478c66191a1c1c3550705066e0c3819a8c9b18cc3264ddf8612377a1b5c35306d5114e2aa84528dab0d4c36a4ee785d20b8c14d420f8046141c0d6420b84160b6c1074ee5892e0fca771c5b50bc53b761da835508960a82762c493092e0fba6f4c52f1d8908861958de8843f062472e821f04423b02134c33d04d11a9e35f86a69d830a0417a4eab8a9e1852719c03d07763a9a075c0eb1d5510ae2678e32865f37cc197441b8856106a1b1c34b06c53a7e29e83728dff035c01146f7888a124437b87390dfd048e075813b02451c960a88edc88a31144760471b80e23a7a352c417095d0f9e1f384ae88a70d5403884530705127e10985450302127c39287310d4a069a24fc5730b8616aa1fac73f0e350fc61f8849f07e91a1e39e86869dc31cc43924ec383de14741ec8ec29dbf054c76ec03901213b6e06a80928d731d4435c82d49db317bc30a4ed78a4a15d42ec859e89e713cc1b94371869a0dc221cc14b012110d621a849508713b561b98ed3818e1a2436e4ed18a9215a2767c4a5093e1152766c2e904493b2e2b4851503c616bc1154ec985b60892763c54d1d730ef475c468d806603ac1b181230d9e1cf43464ec586a6010c1b5426984d20b0a761c5730b153a7e2a5835507663a7a141c28305e93b0622784ae9d7f15cc2e185410b553af62a083729d77152c1d78eb98a5215b275bc0d501cd3ad60f182f49d67102422f4eb18da21b6a757c50b0b7511761a5852106c5116e22d849d08b93ab623c84289d570d2c02e838b08863aa4091868f0dbd3aa62a1844306e93a9e0a78ea580c60242150c55500ce0e0a14fc29f05c20a82751c03701ba39fa750c5270ad91a2639886889d3f11341c14e9d801204ca347c7270d1d09fe1df809284f709fc16c827a9d37135c1bb845489d312fc26984e89d33043c26384329d2f13542764e95854e23d2749c1870082066a47ac2b9056a23d2077c0ef023d169625f848109d116862d284fb0b413a463a486ab8e5a1aaa04ec3f507da027406d4177898e05da20dc41b095d0a2e2f785330c150a16145828505e93a3e25f84e89d1b03bc0994e8b89f23a2627d85ba9d0f12841f7417b82ca131c0bd4e85823609e2741c09901b53a0626b84ae9cff026405e4e7d8c66198a73bc1071ced39ee1948e209cf3124c24b83ec89e312fc06144ef89e2124c27746bd8eb20b5436686bc9cef131c19c4e7582ca05ea739c099017539c60c581dd004539be194833e9cdb034c0734e6b881617d2734c0150a29399e2a28373869a0dca732c34d00be0dd2731c24705e939860c485530a29397e26a83ee9cbb154c03281ac9cb7393437746d98db21cf433d4e598c2e2d6a72bcbaf0c2e2eca72ac1db044917ce28a86350be612ba729c5470ad11a860bf86a10325394619083309c9f1d1c39bc62d0ce719cc39b436186960d821b7c34d06dd393639e86d89c97392c7268cad035e3262726c1c70376322a725cc8d198606d4652408d80c60232724c415095d391e030806707dd3916181863a9c872bc4571861d15c939061a5851b07360d82061c4d509d102fe3038648801702fc00580c29c6f38dc26e4e2b864238aa71fc6030bfa145271ec60f0c9d38ee18385870c7d38e626f8e37866a192e38787110d910d2631986490c9617bc2968514868f061c01d853504de068204ac34905ae0d1a049c0950012024a71ac09b017938ce26f8e318caa1a4e3a787068d171ce4349466f8cde1a2a214c40908b1106620c8429095d38be12782f49c5b091c14d4e2b85fa0cd2714c353030e012401147238e7a1c8a36ac53700920daa351c7050da903c607882f48ce319c4351409f82d2027a713c4bd096e2732712c31902f1388e08c81070045044e0818113004538860ed822a82f3131c0bc4e1f9c26137a70ec30f0689386e36986858e621a1270cc311068938460b28e108e3b1cc438e4e178c66192a368c73f0da11bd63a886f49c2b1a5c38446a98e8a1aa2709c7430e111be638886f89c1b05947064e11861e05ea350c6d50e0a1a82707c30d1bf53836264831d02f52756191832513a9382e2fd83030c79382635b87390e8d381e0ed82268ae315242b3456f8ade13e42b8424384860972395c6770e9519d633a872a9bd70c146f54e058e9e1d02701c7431bed3806186833e9bef0c046fb4dff858237626fec18b031a0bd26fdc1db041937e609681588bab157c2ea4df7897a17ec31e4df59bc60cca6f9c6c30d2f1d1434b4df185fa0be44df46b58e8a1ad26f7c35706b212ba6f6c0f90bee10ca6f5c4bd0b0618fa6f4c2471bcd24de17e82fb126d379e0ed831305e937960b184bd02dd378e3a186c29bc30c5408683389bbf12f431e4715822a0582365c759066219e633c86ca8cd719ac38a84f68d5b1d443564ddd81de008a6edc40908651d0e3a287428e9f1d443a74dd986160cfa6ebc3130411375619a869d8e9e1d4436046778cee1a726e9c31d099205e60b2810f02f10ce60b28178866f0ce4162833689c7058c25b82fb02dd1386271848b09c137462bd82ef095d) (q (ReplayFast.packedGroup 6 0x353601d820a9a9715342958d49835a0684110819e9a8f14dc0d04d3b8a6e067a694c063029a022a64ecea90db5326601d819a992f019c1db808e992700f41de808e99230a9414f4363806a0d8a63dc4d90ccd0d7e019835e98af156406a81ac988b088c38246a588421a9236fc2bf067d015e02b8c4486830c9c1a0468f80620f5413544f389ba1ac4384426b88061bc437786d11c9a13ca134c0591d7a085c76942578aae06b20c0c24f1cd5048e11582e903c2008c07b80cb893a12941f940c98196001406440578302019402b838504d60db402c8257051e2b045618ca10a860dcc36e86df1dc21a3c62b83bf0a9a0a3464b81ad1e0a31ec30c82110246327c6518c610a4e05441348569043e32342ef8c9d1d7e326a62bc059070a0a3c650854306e61b6c3688c9918ae185c64b8c9f0776324428d842706c600cc630425784d60db40c08057191e324c1df8c970c4e188412b4c93991e326430f86251942324c64f4c71894612b41f74c5b9d623af2584c36d07e11a9e281859a84d7060402b8c710d4e351c1ad855b18b62c1c58483c11a5205541478d510c2e353c6a983f1043e09ac19e82c29a5334ec30f86251aa2353c649c5571db131c66388d291925351e6a38d4d077e352a6a3c3b5076e355262dcc5b00ad315e62b8c989a8b0a841ea88709a53015c1db8c9898e306042ad8c579e0618741478ca0920711c42328902830331146458c5700ae0e140c04c6f8a3a025c01881ef0152386c1b04c5780ae315c7254c5b876a325a62cc5470a4a17642b44c57876e324a629c3d31c8122ae72088719156100a353c871076a1a9a438cd4b0762352212bc25707e11d16292856884af328412b8c9e8e6309c4217434386520d0a396c4d50b491a9e1dd8d4681d711c4232887080af015c03280eb0e5917be048803701c9042608480f6854300c474a42578bde3aaa02bcc451916095c02b81819cce1b8c353854500b206041098c8c84af392c77e8c9280af015c12b8c9505423bf477c8c5285433bbc62b8ec30542108c62d861718b1015e075805700ca1cb6048803701ca024a02bc0eb0e621cb464a8745070e015c77d8d2880af024c0728c951e0e323475c8de90a8e326c02b8c9c8e8b1cb46494731992a1cc4396c067093e0e0c27c8c951dda00f41b547118a9215b212bcc950e5a019c24f8d4481d703ac0aa874504ae00dc6378d5700fa31c43884d5782aa3c343884c6f82aa356a45cc5b503591176187833884a700cc22e40eb81d61d1477a8253117201f46378c718a9a06b478083f098df1d14075871102a23b1478447119916323c0db8c8c81d7311472582531dea1d1403282571ab60a3c0a88189006e04d41f8873d1cba16d414082bf18f603dc02a8711192631bc6388d551aae03ac6a44d5b991e32640e88c8c8e8b019c150849f1ab605543a28c8e9e23026c05d4d5b80ce127c6ad4f018b6a15ba77acc951dea3c02787c5dd0acd3c36032808e9e17093407b4f0987e21cf42a38ea10865095e60f8c9504ae3c0464883d501ca22da780cf011e0f324c1c38c909e03019c24f8eec91571bcc36942579dea3c040a981550846039413d88ab191e318412b8c9e98df10fc1b889ff14261b7c120868f024631ba780cf011dea039412988b991723c166498c97087e31ea71ecc8b1c7a323a781cc990c52323a780c03d00ce0e0c77fc4f906d5356e1508d5a9dfb019c24f4efb87e2151c75c4ef59dea3be601e8ef29deb325477a80670e613bd664a8ef50e613bde5838b09095d3bd61298c9505421a3414f81551a8938f60df8c9898ab1b441af473f87aa0d82279c4f306c1094e71e806304a6127c39f4c5398aa0e1c629425384a638f60318e3d001a04ca129c2530e7f38f401e8039029e3b1439e843084a738f400680630266114c0a6814f0e7e094a754c6d106c538f671e80631d513bce294836a91fb119423888fc9de315441c14eef98ae0e4462a4eed99320e6c6484ec398ae0e6c6294e5b8a7a17441b98e5b080d3aa6048814d191d356e64c8c970c3a32826a2cc99074a325a69fc5d10b92356a129cd3d1a8a187469f41e783ce094c16a4e9587aa390271ec06301223a9c0a5873f093e0fc4762873d0a8e38f42b585dd194538f629484309ba30f541af47518a5e0daa3a2cc990c3e328239fcc970c52326239ec49d094a0fba39cc32b05351cc664c839119251cb664b838f19251c9e05580228e2f197404a47119d8a0d4c01183d106d60fbc299849d08651c3e2ee856e8e0b154c0d64703897e3a5a346c5590705127e2a58382827704ec346405780ae127a380c6371ba11bf62e18ec28df70d3475446cd865a3a5205fc633017d0d962688e3c82df058c0b7419382fe064a0b8c16302e105ce0b1817282db058c0b6435d86960d721afc34b06bd069e1a58364830306040d34375869a0dd234fc6cd0d3d1ace38886b28dd71c4438746e58e221baa35fc7110dc91a0635f86808dc31c1437046e98e5a1ba235bc7390d6d1ac63a286b085ab1d1416a46e78e8a1b9a35dc7510d7519b6393866c8de71cc437946838e7e1a0a357c73d0d5d13de38b84f689231c0c24846bb8df61242359c70109211ac637e849085ab1aec16a42458d660912357c6af048919b63588244800f19b4003417782ca05da75ec0591d793bae23a84e884ff) (ReplayFast.packedGroup 6 0xec542803d05ba0bbc10682e50a3e089c57684a3095228bc4d081c703862e145b0828f051a09fc5c78ab917021164220889a945f2cc401d8a85007a00942e18b7d0a3a15cc5a3858a93432684024803d145d268651f803b16051c8609f813715fe0a3455a451f94d22b0428f8a69174e07140e381ad0a9a293228fca6516620b74177820d14d22bb4542803d0b86147c58183d91342271410a8fcb15f1147e01e81c7035e147c1ec8b85164e2c8228fc1af0a3e00e42e18573004a059448e858b138a1c8444c867101063f2c0c988e301f62a92534ca6915d92c9e2a681ac94d305a40b38e29166200ec01282dd05de08345938a27037229a40d6854d03a62a02593c5c303de2d441ec851d0dfa26844e2871f042a1a8c1b08fcb14660e745934fcb835a15342f14b51947e06e459081ad0a9a074c5c24b478e3e2c3e35181a6841f06241074a85961e3f2c5424b0f83d607bc5874b3185ba0bbc1068b3116a229b47eb8afb03e23f4c1eb8b469faf0b74177820d1f9d3f561aa83ee9f9f059c0b48fd496632cc416e82ef041a3f3c7eb8a69035e06ec5338d5515013f5e0b3816903de3f4c5be83d71c522c9c0d78c949fab067c0c384ff00453f4e0b381691012202c0114b7d96fa0f5c1e98a7296fb29e41ec8b7c9fa32e241de8ba7974e06bc0e28a32974f2be40dc8a2e97132e240e381bb15f12e2658581af16592cc616e82ef041a3f3c0b3816916622e240118187035e2c3a5c4c2dd05de0834542835317123f445d38b0e9fa313fc0cf4fcf82ce05a40c4802309fe3f3c5428fd1033e2c3a7e8c35317122e9e0f5880b07aa2e9a7e7cfcf06a607b44058fd114e60f4c53c4fd186a63f427e7c4ff06a63f3c0f7880b1fa30f641eb8b7c9f9f067c5334fcd82ce05a440087ff00453f2e0f68a66817f131418b80be9e0f15640398f06833b09bc0ce4fc9814e05c27e3c35906aa115a2bcc6370af212ba7e2c18b031208927e1c4b71e553f06706803f1eed1ac62678163096e1ac27dfc40908ee10c27dec1e104550b1e2c9858d0a2907f62ff86050a2907de0fe82c703ed3eee23c8fac9f73034c1bf83f09f6f0c743244fb5884e030a7bec4c91ef93dde2648f769f630b6c7994fab85f208c47d84d5997ee35640e08d2a845b13247d54229845a0b8c1144fb3821e05da7ccc3151f313cce06a85b5045538ee2598f331c753ec60ec81f89f5f183414d4fad821e10c27d5c10d1eef0c7419c463b89823dda0fac5fb060e160c31d87470e921adc35581f49f531a743294f9789823e5a7d3c4b51c153e9607f8fa3882203da7d0c3111c2d3e7e18781789f3b130474b4f9b8bf618b27ccc10d02e9086e25e8583043618fa7a0c0f91e8137fe1948dfe9f2f196c70b4eaf8a0a3aba7cac4b90c7d3e4e26180c29f23130432d8e969f1f393c6ef4f8d9dd6284a7c5c0a103f53e2669c8da31f0f14c40ce4e099c1209727bfc4c31d2d05ce7bf872b02e5134e25f84d28d5b0f7424784da83eb08f40c881f505a2097210dc1d90e821d2435686ab0cea086c0fa81b50ba53e160ce8f838a6a14c43264f8183b208cc0fc4f7f8b0e12e43204f7d863a385a7bdc4b91c753de62da80d507e53dde32b8e969ec30f447b04f758c86082a2cac5950b1e14527b9c08301d13d4e2688f529ee3183c7b7c3230ca539461538e508dbf0c9c36f4f6d81aa08927b5c48309dd3da62af85d69e9f0c6405a817501fe042c03e8e711e9d3cd618d8f349ec702cc7b14f67854e09041984f658b5219527b1c0ad00453d86067809e9ebf0cc47aecde30c7d3c5e78b83da9e970c0c7a54f3589823cd27adc53306d53d4618c8f509e77130479d4f59836635927abc1a901a2089279ac6571e693d5632b84ee9ea7183c3294f51898637627a7c0b502ea0834103810b1e9b14c40d04f4b84be1adc3a3863c9e930c3478d4f478812115a7a2c0b51c193d0e1be85149e8317dc13c4f3f88fa030a79ec4bf1e77120c0614f398abe18aa79bc06b00453cbe2618f2e9e6b165c70b4f338e961bac26d4f3181aa39ea797c65d1d2d3cb674881f49e5703ec0b74f298e86382a793c27d1e4b0ba41044f2385c60822790c48f07b93c7e08d83389e3b381431e4f1b86520d1278cc329045513ae261845c89a7134c23a84ea8df31be43ab4f178dca1d2a78ac53503393a361ad83da9bb302d473a4c85864e0aec6ec4c01808a066a5ecc52b03392f5e2618e1080bf32145ec805f00ba2f5a5eccc851802016c5ec4c85809e01440298c848297052c7464f138076067a77ec3b71df937760348ddc9e1f14ac2b44c4580d63112784c041033d3bd60228ef486c7148c1b14f078a6e01246a44f05844206b2139c0450a6a09cc0d048c591760ddc4624f03864e37fa224c6c30665111e2248447095d3bee0248d4a9d8714a476143e787c60f9a33fc6f30cfd3bd6295826d84da0682777c5270acd3bb629183608e7f148c39f4ed3848e0a721d7c54b075e3a821d9c54b076615b2761c3af06d53afe2ac81ac9d7b150402980270db20dca758c3850ad91b6636c807a8403099c1004ea980ca0242046c14f01193a561df803b1d4d3a0629a81a09cd70c4c6fd4e5d8a560edc2a5856c9c8304546ed4e1b824e03da6abc03b00ca352a6aac52b033d354e2048e80840308040cd4d51881a03da6a7c5471e1d))) (q (ReplayFast.packedGroup 6 0x64c33f80250aa606b41088a650b4e04f40c489eb034a23145bc86d70a7a016404b48c582d2059c33f8189118a008c0128c4514ca0f540728772918b2b240c985d1033a19fc09e818913d6009462c8a651a8a2312513c871054124d656481930cfe04f40c4816702d20d54011803b038e2b02462c03b1269064e0ce867f027a06244f5802518b231145648a6505de059c16e8169170a0f546388355004600ec01c820716162abc0f585230325225e7ea8022804b225c09e867f03122b240b38169004a2e8c5388355004600ec28fc1c71929009609e867f031212b40b384a302d2009401d88c4804b2b2409e867f112e00940c489eb05de0b74172820714e23afc1158a27126a035428f4935970a071c58148c5804622ae1aa83ec804b07940548025126902a601d8fce804b06244f588c5004a0e6c54081eb161500960c489eb118a059c0b480a914520d540118025144e07ac1ea8b0b1a7e22aa513ca67038e2a0244bc4ad027a19fc0ce84a30a4a153444b83ec926b29e40f58c94918b2314539400587aa001245cc5df0ad11a0e56081c3159919fe09e8ac9033a19fc3418a711712149445c8897876e15b2341c897159219fc3418935144d28a625684a3093612a453b81eb1ded289e25684a3093612a41f48ef7038e2e624f5c16702d20d4c01e8022912f2b2417782dd0cfe081c0ce84ad09462e2476b83f290f722dc43d80a7112d24d60ce82dd05de19fc1038ed68d070b74177867f040e06743418ac8918b07ac581468386da12b425183ed1dae2e2233fcadd02d2059c0c3813d0076008c33f8ac914ca05a40b381870076008c7148ad3093612a41ea838710862b140dd81b715ca2b341df8ef5086119fe1aa8ad881530db45384005870e00c4201868f0de2001434180a8827b2b24542813d0cfe22fc0ce46d797161b5c54b48bf895a128c459cc5907d91b5e6228b208cff059c0b48a81149a2e8c5cc80270726014c36b867f03d62c2c0c38e29078a2e144218023008a2abc62a867d00f606e40e78137165a22cc5b6467f950229345d18b990dae014c1c9802702ce05940b481c51616061c71483c5170a24d44dc8843004601140ca8aaf13d603ec33f46d782ce05a41ea8b851c520714585467f8dae01ea09eca8515ca067462c819d0a4a05a40b383551466062401180250ab22b2417784a305ca12a475d8aa3051a3afc1d9828f0456116424f8c57144e04f42b485df176904f61c2813d17162e045c78ab90b92110446285df172504f625184a908b204f453e8bbb07aa22fa09ec38514522a2c5e68abd07aa1724027813d080619fc03d4a29870a22fc1ea8a8714c6172422088c50bbe2a3a45fc60f117d289e25184a908b2289c5228a3f1452292452b83d5088222fa551cac9033a2a8c55685df039e2dda556ca330ab21d140ce4aa3833a14945198559154615a2552c71108b12a8e2ef8a5a94771c6c1514a33955a28cc551819d0a4a2b240b3849b095205a40db8ba7154a28ea556c19d154614945648167093612a40b481b9039e2e9c58e8aa59c523bd41d9843095472a145648a4d03722cb254ac1cf16d922ce1468aba914b15342b4489d914a227444a82331165227611882391139229644988a5047e228204bc0971da92a1656481d3145529c625684a307d909a604b826881df011c0774a2f8aea3982398c1b515f50f1e1a98355078d1bee24d84a90862059c0b2849b09521cc408f46d98db21bea4d0c167089a04ca028c051009e2c641468ab6923b07540e68b3d04da2bea338c6710ad122e625684a31137151c2a583ec8e03140c2d146d798aa19f2338c5df16b906760ce8ac88a3f0f5444c419d833a2ba2285c03d007210c21d7c0970151067616e82ef041a2cc41d7819d1456147c01e8ad3007200ec0f7851d07b2064c5518aad0b9e27140d78aa50aa622e20c9c193010a22620c9c50b137200ec0b2891d004a1c0447180fb034e1b5c338856103262c2a380c0831131142e01e80390a16151c750451f944e00f401d803914ce071c54085470a16147c1df8ea08a3f126c2548430833b29940ce81ef00ee0b74177820d0a3e03a444c451f87ae074c5d1419d838a0672285c49b095210da0cec50b00ee2e9c59882dd05de08340b3849b095205a471480450a56073c28f819d086d147e0dc8b1c8a17073c1d7854703de2cc4007801105ba0bbc10682e5188a06b4380852b0a3e142c765472187b231ba380cc4500ee0b74177820d01c632541eb88988a3f31142a3801102ce05a4714852b1cc2147c54a8b6107b23ac4637451f85d612a41478720875f2cc4007801105ba0bbc10684ad09460b9424d82eb09521c0428f8227113607140e981cf145e0ebc5898bc113422dc2517c2eb0952299c5408a71134314ac2a6828f13410ebe24d84ad1662128c254870105de0b9428f8227113607140e981cf075e08ac16e820d16fa07bc5174a698e3e1a8c1b049a18a2a1c860ce85f4875f003c00882eb095201240238a6716162bfc551854d0a520a3c39085150bea3a841d783851d7a2c1a44dc2ef05ca147c113849b094612b425487011662003c00882eb113629a41ad89a1038e070c5268a3b0a9a14a414785150bea0ebc1f64a699136289c0f782dd05de0834172851f045628fc1ec8a2f81aa226244dc2ef05ca147c11580d51662) (q (ReplayFast.packedGroup 6 0xcd26f1cde30669379e6f18dde95170f4c54545d78aba175a6b2c1cb1ac934ce2538499086134966f38be1194e070466a4c0f9be60cca138c4c91eee09c43264bf397e634cc7ac8c0e97e72fcc0e081cd1a490996174826504113ac615a82b911f52be6319831315f2082424d826f0c992ff66098d69036634e2131c31304c63ac25f9cbf3036a2ff2522c313032a2912302c3130c0a16643234b7d96fa16ea75fc659017d37962da8228983b0c246f2457b8b2a15ec28a4c099812304c0dd8c1c970b0c245c24ebd848e0a62758c1ff05e93a6605d8206843332946248219198d3a1601b808a9cff39ac51e81d1149d39ae51c8b3f03aa2d3a734cb3f163606f451c4e5b86ee391e26b83ec9c870ba41034e1f8aae01ac0d64c8b9c3e07240de8c8a9c3f2f740d88bda9bcf379c0df81bd17d5379e65681d517b937661928f5296e30c245b84a45806e081a341c57d1489065e0cb86829a8b13445514acd898e2b3269fc4b907ae18fa69dc2fd0c7931be73e8af698b3199c6664c5785f60be44904c55898a19325e6c47917830af428f4bbb86ee0f0a524c2bd048e29225dac667017d2ec60c78276975b131418b86070c992e9e562875897470ddc1f84b9982560dec22d4b93856a0cda5c7c1ab1c0d2e2e1ec8daa97131cac3404b858e861a5c25e86810c7e02842be8e6a96e31d0c34b8313097a2934340863f05d22dc25c0c66519992df631b81df05e92de62d385e296ef01840474b71814215f41064b6d88f2102474c4b67897a18fa5b0c7430c7d1bfe06c86fe96a3059c1248de6969b12f41848b4302dd2d1e23f815e96871cac6ef4b3d8d561a6a598c11504e92c0e03781ac822f15940cb8b02820b041408b8022965b37cc19a4b21862a3a12125c24b0be92c7613b8279008a067a58cc583138515ee1e7857a962f053413e4b0b86722c2c73a4b1380823552585c03f01792c1e73a8339007e39fa581c3670c1214e257fc2f51bfa077c28a48ab86ae22aa57cc31315f12bee57a822095f30824571c26305e92b3608d817c94b7131c52d4ac58cf20cca55ec0f90bee10d255dc4851f592ae63558faa950b0c545424ab78b023e5255ac55f1a212abe0ed8dd6879729f40cf803b07952ab62d685b10a292aa626b83f2954b076c10445b38b5e16cc28a491d923a3d3a347c3870d1d2a8e1928f64952f10247dd41f5855e07d254ac3011e551cfe1c98ebc805f00bc39f48fd88da23f2357c1850d5d09160c282448cdb06143364a8f860a29b2340c3090d012a2e01a8eec934301c44d0414b80c6052a543c3191bb12a162638f1e840301041004a818b86150410b85730b5528fe1aa8a3e94fb012469d4a7986223e5a53bc4c91f6d29ce1de8ef88d1b01cc3464a7189660ff426f4a6d89763f22197c4bb065e3f22533c4bb066637cc7e44a65896e0c0423884dd1c2a3f0a531ce751f8202f252dc3391cea02647114a57823205f2526c309097a1a5c3a1816f1e82377a524c317022a181c13c4a3789a20c8c3078fa9117d113e2aa844f070527ae26784dc923b02d47cc48c5899a12dc26e48bf856e0cda44dc31502f11cc632c8e188df7137434986528dc7089c11580991e6d1a0e1898f2504ed1a0625e81708ce314c4101819e8c030edc77c42eb82ce05a4175458f80c21cc229ecad315c60e2456c44ad802e39a2175c1870082008a0cec1a9044904f670f863e81532ba4013c0a90df60674341814d004a01cc05486fb0d060534012819d00d61bec25684a307ee15d405482eb0952067409e828d004e074c0e28b0b0a6205340128017001239840d0826f051e17d2028c3850da9009e054813d118a2adc5a18b4d00a2073429e8afb06e614c40a686e3004a29b43408009004e01ec48e8137155104f609e81d503a62cf209eca95169902a62c785250152053409e8ed08b1f12b4251889b05d612a4054814d004a00246aa85250342005c0c385690b1e145430085f4829b01040a640a9815222cc2a686711172296a338c0a9116619c42a68b171173149445c46718a9a14940e2867091672e9c58c8afb036628da44bc04508691bee0548a2a8d072b040e68ae48a3f04b40ad414d8a6208140cf40a98a3e2b14032814d1592009405486828a3f053456681b71591053637d81550a3e0a3c721815509460534254828f08b212b477e88b28a3f1bec0a68155094612a444b851f0a4a0edc5528efc912f22fc28f473181ba0092054c20501511bee37d8009006e009204bc16702d2025a37dca5713d62924048808b004a037444b8731077e1bea44bc4ad02ce128c0b48189112d27ae5248a57012227ac0c48a4c94af12b42518e468e632e243984a4d877a3f44398cb4d0e622c62524c4ad094614c40cf82051c8e0092522c2ef05ba05940b480bb001601041044a3f82ce05a40c48073004528ce01f80c0926b05940054193818a0fba09ec13d032624d2514c4bd061218fa49ac02500da29c2462cb4d072e2d0a36bc0731d7d04f60c9813c8cff0e4472d451f95922b940dd8ac4833b067458c81d3165906760dc81c11699064e2ed8af4827b12b425183f2812f13fc2808022804b06740128097027a31645d1413d827a19fc04b8ac9032607445b3828f068e2ec430b8bac8327025c28f8ac8812f04f433f818913d6064c49a809707220e6c5bc4097926a) (ReplayFast.packedGroup 6 0x136417080e7019e03a43318247175a0c5c321814d1f750b8615d903b05c1065e2938196a0070c943e94e31899e38c426e4f2b889a4182170c0eb01d2039c06782e1150a2eb43218f2b01810b86170904e9c3711c446742e181d6386c067830b20060cfc170902a8f9312d425b87c8a0572a14815500381d203aa70dc0e701d52d8617e8b609ac7004c00480c0981f303c0b84be98202386a58ecc0d0366358a075cbe901d5224e21182788e571cac7bd424b8c7e1d2c37589ea81d7413407584d9163a41ac33183f10196178c3218597150a092c114889314fa400a125c35503120a3c2ac824b058d41ae15d8b1da09a13646428663062e178c3218597048e2c72834c4a109560fca833c4d9209541962ee83f0a0c7135c22b43f7893a0fda830c0710705417e2ac851495532aa41c1505d87a22aa22bdc51503be15ea82dc3170c9922864508756987f161c61f5059899e3dba82bc4cf06460be471c50558c960cda613c3d9184d414e0d781c5180540fe0c3903ea0a3132432640eb81d62fa62ed8be8a09f13643314bf397e6099c5a78a3903822c6a73fc323085539ae73f8e6a81d703ac81dc4d920921c52813c4a109560fb25f4c4d917d103ae6428a85209e0f1c2be80a9209a409c26c86631cfa40ec23080eaa09f178c826c4d90bbe2fa65d68715990a198a075d049175a2a1438a80eb209a2fa2566c3151599409e15d9026995711b46554109881a0422813c4d9150a31bc3318bad2092177c1e3903b08c2409c826c4610afa02a423680eb195711c443643c7896e12cc43e40eb878e03aa205cbdf1986070465240eb898a0f241f3837906ee102c16380eb031232aa825c6632093165c5d64e7f9cfe073c0e98b6ea08f29343845045899e137a821c0a120830bec0b8503f83160822765c2fd1d9540f629885a2a077133c26e90398e121a5c614503785f20c8c1188334a06b11b4492503384ae3b4a7c4cf8910fd298e2648e0d0132298a458c5270a5609da44cc899116132ae6608cab03763412138c31704e140c6709863c84cb0c4c1324a67860a299a817c31703fa193237dc4cf0df540b67a3829708a9386e2068e1a985321fc43a8a8f11112fa60058be919ee30a468283a710f540ae7d580c093ff11b44ff502992f209264a58a8f121d04261248108a04f0af438a4f138a02143c2d14e498a623c4a70dc2491c351c0627c8700927712d425b84b3127536ce25a84b31185107e20f8e4895ff0c4c57f4b8b971636ca812c697151d3c9e1898f26a04703cc1f34b93846a2e4a7ddcfbb0181408601c827ca03f019c01d808ea0071b5c4498ebb1c95224e00588931846086465f900319752dde44480a710e92b8e01d8b7684cf099c571501d8492040407b4ebd80d201ac75e48a38362323244cc8a30462226280dc4b50966264a44ac4b51a75224e4498894940f12d42598a069963085c1098cb091431bac26f4895912a22826f1c2fd1bc634ea80cc881046a2212801c3d511453f2e3f387cf1ef61ff27c4cf7b11213d36232897a87ef12941fb4e278dd61382449c2350476224a6f9c4710c5d225611788948baf0fec2eb45b787e612bc20585b694db2a3c6f98ef88d970c8c3658f529243029c2c28a6c91cf24844734e19841a01147a64921861e2732473c8e712e1086e2d483050435239e4738907857e0252473c8e706222732473c907139a0c344738920939b0c9c1a248e7939a386411e88e69c3328847c449cd8322239e4e688e71c4e3f2a483c3271c32241a512c4c51c7e19224a2c1ab0b7208a2490c94503ea2482483c943120e2892744ce530a8e3a225b3c3090d2e1d0c3408b670142400a80bc4c7150d095612a8630a02b0ad46c450139d2630040ba428185ea0a0411250118a6a182a54bc4c7152d042e05b810b02e9403e01d808aa01b07046b4500b8586362252bc4c7063202dc52b50098322272a803c19119193d3e17e863e9633131c6a945f38aaa17ca320c3030c81288658c8a21139a16145124b199e9e160458c4f4f9e9e272a701c3011c054016298859aa00715f410545f18be2182a772c4931dc940061958e069e870c8c7a14fff897a3fd27fec65f1e913fee17b8fea9fcf165c32c8fe69ff30ddc1e44ff786062ada7fac2a9181e2a527f9c03701753fc627c85ba9fdf0c341a24fed897a3f2a7f5c3231fc93fa6360874f1ea52cf62a5851494db3e0459e8a6c9fcf13147d04e039c061b0c7f2c2ab06653f8e2d3860d0c9d3f8612682f49fbf169c1b24fdd83b637ec7edc2091fb3010429581a0920f12f47e589069faf1a7c3a68e0a9fab37dc7028f529fa704b426b8eac9f973f2c6fb4fd189f2182a6a3c0491a8d3f3e293860a9f971d2c33b8a949f9308341048e8180823a027ddc03f04f93ede1ac8353085d3e663038f989f5b13147cc4fab808200fc13a4fa986521cc27ccc317163a19327cbc279008a09da7cac56306f20f127b2c66319b53d661858e6e9e9f161c50f4f43974e19527a0c18b0312089a79bc3cf1aa53a4674881fa9d6b18dc75a45b78b6e16e428a4f2b807e010413d4b4396861a02792c3d116153c7e2048437086611dc6f446f98df2111277cc2f906693bde1f983f1079e3d0a776ce051bb13b5e76b8f0904e93b5e13a853504f13b56306845e963b09dc2988b1c9da32cf40fc4ecb8646)))) (q (q (ReplayFast.packedGroup 6 0xe0453083b51dbd0ea600185c10afa2e1c1e98b4f0b4e006424c84a70bc6283c1da90790032283c2d382e7030e417c1e58b2f1c0e08544ee427980022b6a0c9c211042a1b5c51a40c783762b1a028cb6320f9000e0008b95167a2e940018001172a2cf45d283550c6e12ac17984a10932061c29a85f32022420a018c6370c6640f2001cbaf0c2e188c5d9908d1741000656f8ad5003218dc31a81871d0e000c2958547095a14540088d55034200c4729801105e20b7c24c85bd0bba08340c983d316be000454e8c4500a2031c52e4193802212645a98e81188a2ccc0dc8a51018f03747428de11ce500c631b86330bb2166a001cad500060f4c1ea8031177e053454140319d0e2b5400183d50a89000e7438ad506da00640018ed7018e2efc6998b4f018a31142e78b2f141e06dc1e083c516de01840aa900f01ba00c454140c780063b5c7438ad506da00646998c4507520a8436786d31c9a1bcc73384030b962cca001ce8704f2000c0a68a8303260ea452f400384f216f47438ad506da006430f8bbf169e2a0c0008a99188a2cbc0dc81b7149e2dbc03080dd201e2f2457140018a3a0164201826b0de21bbc00183f50da239343438001018e13d4117858a8c3f3a1c13c854586da12ac25083ef07530db462283a90082187c58d81d303a228d42a28b1e8c3f01041b681c1037606fc51c8b3f0a8b018406e8bd1201d0ea653781bb14d5064e1b684ab0942064a13cc27915aa16f45498e870032289c018c635177e2a6428e8031188a1b3c5978e4d0a8a10ec3078eab178d09e674385db0a623a1c5cb8b3b04f2070430f427996762d7c0dd8a4f003206ec0db8b6f068e09b45e2827915620ea45e34a9380b21a3a548ca99152606ec5484b9786da12ac2508b969daf18dc31990049d0f0db48134e8186da34ce2558e8697a3023c5e4c15507812e5e62283ee9723151c8134b838bba409a5bfce61204d00c601890868c4b1264253842e87532e1c12986cf1c9a0ea42ab8e67165d0ea631a861508760a3c2a28b2e84db011413643818c2e027c5dc42799792185c5e8409f84e634ca028cb3b03722d7a00cc38500321b54028809f07260e345bf409f948e0e1c520405180320e1436a8051148642245bd401980320184250805109560fba00cc03b00a20e14048801906a613fc28381a1070a0b7c17686251d0209e47508b9b170e0e1c5d24019870a00ec04882df05da00645c18b911a8d00661c2803b011e0e0400c809100a20b7c17681870c4a3b7c0aa809f1ec63b5c0cd409f80760e14048805109560bc404783810c4a055475382e7013e03341d49033172e2b541c38ada972f2d245b481b716510e0601d838505da129c0c3802307022e0e1c280510daa18963128b83172e0e1c5d04b8387320e245ca462596f62dfc1c78b8287530bc416f819b034214c410643819d4e3b7c07b4051870a0e041d48625211e00ec033809100a242140aa8edd21012e46211827887530e0459e83a9170e2e3659e81870a6e417c5b9cb2f0c3f06e45a743a987020e9c1d48b8d1722187c30b8b7320222eba5c8c4a106aa061c24c863709560bcc29b85f317652e3631a8b8316c6422c5c84b638c3e185c5b190111719407e2b985bf0b1518960c38381148214dc2508355093218dc25582f30be6296459e8a4f148e0e945258423073f185c52a438186aa18dc31a81870c4a14541c08625211e0e6c1cf83a3070a291c0c3835505e20bb4253803b203e067c5d08ea71dbe03dc0118f631ec109e676f815504f11896847839b07460d6c1c28535148e42145d7803b00ce02440aa862516d1423e5738b3d830e14ac59e505f8c6e18d41aa905e91271094449508d8c6a422e2aa844b0c29404631a863304de4042844c39d17292cf631b863506aa2cf283ec63709560bcc250849917222dec1aa85f296e7185c83e842316e5421e1ec8360a10b42145c1839b174142161cf83a516fd420e5d9861f16d142065c8861f16c53a06740839107362dea740cb9507162dfa5b5ce8116d541fe24c84a720f141f630f861d16d541ee31b8635030e0d4c29b8514a0f314d421750098be60a6a5bac6290c3a2dd2740c61f1779376e2998dda827b0ff42c0813c9ccb0c3c0ba4001870e0f4c28e837300020d8269dc323096a34ea6b7c5a908553506161829c8d43148c3504d2b84de3a0221cc063007210e22a2c5451cc929a61ec803114d21bf260bcc8f194e06cc5f04bf7965a138a4fbd00913ed230625f842e82f70c3c0bd48bb91760fe446041bd837a2fdc60b81b1180906f66a081c9037a34aa6a0cd41036635ba350c6a1034d41de1ff88b6a0eb01940d6507388e213826edc4bf08ea376a838c4bd09b6384c6ef506f8622196c1a2506d847e3be269dc2fd13d61bec38487130e8619e469d861b0665393e7278d3aa0d70c3436f506185fa08fc2c18f5d1df1389e1998e270d91413e270864b1fd5413615586ca9fcb0bdc7f246bd83b21af4551503b899a119426e502b860205ba7e2c06b164d2aa655483f095770c9437d48a5898e2aea33fc0590cfd149e29388a49f870c047e14fbb85de02a42be82dd0419048e7e281228dc73d04371426b870e09aa648c121192104ee1a5813a865f0c14197413d896a04f2075ca8501d50b8627f856c81d70b8483380ea981f0bec60740eb81d6) (q (ReplayFast.packedGroup 6 0x50e0a184bd208914660a183f586a6337a0a1c1430fc50ec627384e51bdd050e0a183b109021fc21d8c14308c212f41d884410e1227aa1d8c143097a0fd438483b087eb050c25e835507621c1c23b83f50e9e213c7ef8e78876311844f541438806050a1d4c3230665050e1a9835507820ea41d887350d22156c1e1807702861e84044877682870ae428c80f9183a050c0a4869f024211ac3a688571bbe3f1c2fb84931f6d14661aa835306b210d421885f7092618ac318860d08d6115442b44f586a60d541e084ad8a0e13fc2b4443d87ae33921d4c353099e10f41d484bd09ba0d541a983c308ca11c43ce80890ee9110618486970e8634fc34043a986a60ea43a9835706b23a6c7f18e5a887b1c241d4c6970e860ea2201c35306b212fc20184310bee03e45a6440386a60d6446043f586a60d6434b8743183a377c07c85f7086d0f2e5c48a2887631d0c34b83530753377c55e8c1c850f0a1c76043a589f2140c2cf439580ca1c921bcc04f0db10d861878f1a85e70c3c52d427984f2341467b839119d90a861508c7f088233ca150c43f087a320a13cc27919f20e546754279874a0e3c67741cb812a0cfc188865e8383070466181cb197107060e381c319a906fe57381c71595064e2ba8ff10b35027e2af8561142900660248003147e3c1a001c01900062e84000907b1a8e064c5b4826f175e188c30c809e83271884314809f976615245d24019803200046a382df05da224a00cc003000241ec6a3826f0032155c72b800120f600642a68ae68033000c000907b003207045d240198032000c0008bb31a8e09bc30b8bae8033000483d854900062d2459481bb1749000e000801900060eec36a4003800241ec0018555037d00c61848df51451000e001803116ea000c5b580318032000429b8499094e027a001c019000214dc24c84a700060eec018809f868e027a018c0190002000c1de8b4f211e14dc1a986370c6a2dbc0db8b7f165d00660008019032600c45c6800120f62e6c2a68b4503722c92018c193003200c40e98b44806300046a38193030e14dc82f855b0061064e0008d4704f209bc00c8a4314aa2cf40c98a4e84f30064000853706a618dc25582f309420b9c24c82ed030e09e4521905f201109e600c800104f22e345a281cf16c909e62ad8e6a80330db431b800106a618d429b8b7f0031014626c865e80330064000907b04f20a840288b53169e05342a38a6f16aa1cfc7348ef5155605041b08b4a80a3000483d827905420de42a3805086f3006400081b9165e2ccc59a814d039e29ac58f873f1dea2a9c0a08b2b06c30ee436a42a186da2e4452742798752156c00080311a8d0066000907b0a6e12ac2508187003209e41b08a4f14720de41f6855305410de651c8a4f20be0a821b0c00114fa15f417882df041a0de41b0800120f612ac25083ef0b72018406e8e8286f3409c1b0c00107621b5213cc00120f6070659e8b90837f153c8134019803201dc000907b037e2e345c883c9000506fe001855b003201dc000907b06f20f2204fc26d0865006604f800120f6351c00183b90032154c018409f800241ec00c855300060ee45b9403180ee0bc417982e71cd6074c5f940198002000c1d6902680071b54000c18704f2027c82f851700622cf40008003003206fc5c38b4f00560f4c1b085cf10e106fe0c38279013e417c29a8b3d000201dc0e98b591cd60a3c72c409f800209e459e8b730382074c58d405183722cba018c03104f22cf40008187169e2d4c0e0853120be2c6a018c279167a0d540008635030e074c0dc8bbf165e3b5c01885590b2900060018001030e01442958b3d16f6027c0df8b9d07a6409c31b86350a8e145442885dd173d06fe0008b3d1dae177c5cf409f8002014459e8b45000616f42e78ed7173901460008adb030e01440df809f14a214c482f83a994720a860dd8a34813f0a841aa8635030e027c1d486230c3a2f2c5e78ed7006215542ca43a986aa18dc25582f3094212640c38bb7177214c430b85f317790a8601d82e705da0e7a0dfc05106aa000c00c863705e218d41738499094e061c5df8b87149e05342988a8320be14545a783d5165e15445e18227042a27641da81b716de4044217405180a20a84573803b05ce0bb40df839f80ce0ed476e80911d4e055414e41bf830e06fc83f905e8703055404841bf95de2b1c0df81870c6a18dc1aa85510a2a14d4033803b0c4a0ed40488155159d0a8602883550c6e18d40c38a4f14a6154428a853514aa064e30b862314b24234525405180a228e4001805114820f4c52785c10b4e15f417882e70326178c4ee82271cd60a3c808839f14b1014600185c10b4e15f41aa801905be12640c3803b00ce0ea428c82a10bc60e041e98a69141e0ed41fa83cb00a229fc29a862315110fd62d382f105ce08ac36b89dd042e2a421c0c0670b82169c1aa82f105be0b9c24c8381079608ac36b81bb16450f2e06e80991ce6022c01180ff06710e062be82f105be083453a83d703de2712150c00300320a8429a85c10b4e15f424c84a71682178c1e98a0f076a10ba150c0030b82169c2be8355003218dc31a81870a2a2d042f183d306f2283a028c001030e014401d819f03ca12841aa8187093218dc25582f30be61464033800307a6407c38f86a30542314c54680330c3a) (ReplayFast.packedGroup 6 0x44430801d033e325200ec35506a6083c05d88610002004400e826d07ea36f46e584ad102a202c2d483d9100230f41f880d5017912b60f68d9487eb09b405d886100020fd46cc81ed0b9a20521fac26d06aa0d4c10783c50176218400085bf102a07c40f68c351d460fc2136c20f0a1a13fc05d859f10c237240e38d96841f12b405dc86110321fc4008801d041e030405d88390a3a19642ef885500220074060838507ea1d9c238877b0f321e1413687aa8ecf00041a98dbb1b86364c6e283891875147605d883910c2004440c87f1041e0074060885507ea004427f819f192a00740608c411b36371c0f584710f0902ee05d8659041e004443084ff033e3254008801d018231046cd81eb0ecd02ee107886101750e2628e8a68841f0074107830f00020d5473c8b0a841f218400884ff033e325400083550042005c00e8e7907e20354708820f1d460e22430c8190fe200041aa83571cb60fc43b280d50fa61fac3f388ab1dda3f2a3f3c7e707fa1fda42ac3bf01d11f3e3f387b1151e1f3a41cc0010a1a13fc2f385e30cb2168a1f5c2f107d520660008402878332541c4d0531639036e7028f7a81931974381400181b61fc400080c907120f0474b40c981b61cb43f8400181b61fc427880c90cae0e24000848110911f166938d3103722fd23b9cd61036a360a05dc75f003a004405d87790ee6143427f87670b4609b60538c3e81b71d9406d85a70f8a28d41368e7f0fbd09b63e28a3501b6133c2d38855103203243e280db099e13fc19483610bb609b451a8a5f09bd206650a87c590c2032445588190f1e20e423880db099e1f1426d481981b6169c26783230caa1d5c3759073103121864308a351ba6277241cca35115620e2430c0c90b6a036c26785a710ab228480186548f3b0afc77440db8fce036c1fc87e281b7036c06485a70b6a1f9c3e984b3064a38c423083f50f0311c43c0476b88c20fd43ce40db899e03242d38355002e0d5c00e8773096616d43b583250caa1d5c37580db07de135c81d87748f8b03242d387070e9e1f12428c30b0e55207e7918fee90331e642598e7e8c4b18947e141a1834208223e2c65506460c942da881e8f730f541e98c2a82871f140a1886087630ec443088190b0a2152136c319016a05d4105826d10811a2653b84271eed17562b487b889eb08dc2ea421199be309c67d40c98192084400087fc87d7000c10442118192141c28685bb09ea11842d383eb04220ca470e8a148947022407342118fe228d410843eb8192197a1b9c3ff07f22142064c50701920e1427f85670be60322108ca6b1c610326286850714de0fac26b85bb04220d5428884a318a233d402c86151a46150c1b986dd0d120322251c50d0a0e29bc26a87650b760fac251863314ea0c6c0738667071e087c7744a7594de13d4249876514ea0fac008801d0182039253ac50d09fe0c747a28f770b3e109c3264a6f8a0e14342dd835506ae0fbc06a876494d70c8c3ef4a61860a07bc0b84921860a248252fc7090e863f2a52ec00305e20b7c10444f589ea09e43f14841861e0cfa3dcc35506a60f12315c7b9108117ce2f9835506a6337c3158cea917722ec1fe907694b329dc52acf7714a7109c6844a5184763be2527c64b0665292e8128708942b28543d847b982861ee241cc4b31071290e7948708946b12d42598854944f35746d381af1af928560a187fc93bb12dc25987be8f3b11c4232879c93b3000c6a446478636165c32349c582de1a5c36183a89183064411d8d3091570c9c39848938ab618c242bc1150de1213e15585fb05fa382c7a5874d05962b123d0c6590b2e3e823bbc59715491a8e19186a28e7f0c740be472b85760d0238fc0b515991bc61a983590c0e131421b46d9871a2faa351c2f71fd23faa350cd371a5a06e45fc469381120582348c63302ca13246f74687848e0aec19382988c4b3854270461f90860ff4423461d8abe37ca2c5c3251c6114f65f881b3196d14666458c1689431a4c26d43f586aa0d4c28c43c18982130c42481430f790ec61d888510b0e20521d8c5810b06202a1c7c3291ca906fe01a86a08003050c31c850d09fe0d541a98389071e06fc1d880010782139c261859b0f7e0f0c3e2858119ca33ec1ea8c2b0ebe037476243c182860e241c781bf00021204061400187121ef4261850d0a0e0d541ab835306b2135425780011586409c1f785bb04462b1c0d78aca87630e241c7835706b22bdc27784810f7a130c1fa41bf897e3a5c250814307120e3c0df83b106aa0d4c1e085dd080512861c487e28807135445541bf86aa0d5c1a984a100022bdc56183ed0bba06fa1fac4d5095d0e3e0b287bd094616921c4c35506a60e3c1fa83890a7a2b641c3840287eb0d5456d838b0c3e2b9a1c4c38906ae0d6413c84e509ce12ba13cc3550c3e09e21c4c38f06aa33d42c58389080634221c7c3f506aa0d4c56a8ce919ba2b4c1c783b119c1050e1a9861d19be050c30e861f0c4a18ae1c58cf88c4b18741aa8cea8c3f0e14170c50705c118760a183850a0e13fc2b685f386aa0d4c2f98cdd0722338a2f9c387073633ba2c5c35506a633a41c38cf48a8b1cac5474535897a3c5c514440395ba2b7c1d88d0282871f8c0a184810805050e0a187f08a3302241e141438fce14640a187090d2e1d0c34083d91451))) (q (q (ReplayFast.packedGroup 6 0x59418c82f5049a093c17580af016e008a3c2c6071c811e06190823114d91dee2c3876a8ef30bdc826435b86b62eea3bac46709b91dce23388c48ee30c8c15b869d9ea61a74010476d896e27aa3b5c2fd1eba0cd23b3c37720c50bae0ed82ea8ecb076c71082eb844a37ec1758206885f0bec4e240ef886603bc217475f865a31621f5c4091d350f6617b8ffe86af000c56583eb15860d5c1ec475d8d2e1d0c60e8ded0c791c9e19186fa840717ec1558e4e810f07fc10182f48103021c04080228003026401f80008e33181c78f8bac8dff153c70b857506911bf62ba855106f100060008ddc8de3000457f457b800215ea371c001205d1a460008a24820b000408245b7800216da347c0011ded19ae0008aac8c8b000437f462b8002296a2eac0010dc5165600085948b6700042d941138002044a163c001058d07f600081fc8b8f0004711459d80023d8a29fc0011239048e00081228a2b0004738451180023982283c0011c7d0d26000834886f3000428a40238002008a015c02b071a0de2179c6570d123d52162c4b5099e1bec26e82c52061092e25a824a85cf0004179429d85ce000c56581c71585095e12b829c89ff0cb433042ed85da13fc4d48581135d13fe2c3858313e10bb64f989b10b0a27ea173c2ed05ce13fc0018b3f15fa072451c44ff800613fc51e81c3146113fe00181c5039e2c02173c2e715cd0d5e31b86330a4a166a173caf705da0b9c16f833f06ae18cc3318b831dd63bf2265c5250911129e0328ede8913177c2ce42ed85da2b2a1ecc1c715cd0bc60e381af165d0bb61768ae7038e000c56142ed80022bdc001863705e218d416f82ed0312153414785150ade22e475085170a52177410484890996129c56a8aeb00062b0c0f689b9038a0f4c1ec8a471d4629ea253c06b09fe129c0018b05038a290227fc0010c6a18dc0c485150a2e0a3c27f8ba9175e2ecc2f58bab000632540bf834b0ae614fc33587190dfa29ec0e28ea3148d13fe1ce806b145a129e24c84a70e4a10da265c00316922bf45aa8b5316822d645ad817f006a15cc1e9834b0a7e13fa244caf70ade177483442ed8996152c24c84a70912423417682e7147513fe2f58b0f09ed132e57b8b830add12b62ef859a89133aec750842e881713e430a4403881211d421743b182fa10c421980431eb50676000832b03b6091c1108b5102d23eec7d580231d7a06720b9c309014e05ca13ac2e905b609d21abc6330cc107de0c881f686a70004058872685d700042988a2e84f30004175802484d7003474e405f80be09ac61d83d3187109ae1eb83d91b75017e6e18c4307aa36fa029c40b00a62fac0dc8cac80a7074c0dd8bdc8003014c000401185ee413a000c00110321fc413580110fc61fac23686a31a761f6442b87fc80030d4c00083571cb609ac19188190fe2017c13c835988ca1bea1a9c00106ae396c3f5427990321fc4008835306b222944ee405f8c1e1faa00bc2f71ecd004602f878104d6004400b875f1a761de4348827909ae1dd213ccd3b0ef21a8c13c876c8023004400b87710eba0d5623882b7063f12dc4f5864b004109e608d86f084330bdc10c426b80221f7a10cc2a90665050e1ce838717c9017e40c87f0802f005c00888190fe2017c41a879308e20adc69d83231092210c25989eb0e2619e4199802105f21ef47a2880680bf005c40c82790912014e000835506ae391a010c2fb0751005e40c80110042199c00b87f100220084331805300be0efc2308e7d13ba00042f1857d0c8a165c0548def0996137438486970f9d017e008800106ae12b472d80d50ed61f4c66082350fbd014e00886631c1a037425640218fe2008400b800106ae396c3b585e7077e3422010c0110002141c27f85691a3a344401087a510760adc66d82c3150a02fc0a140218b8e333200bc819002e0d541a9805f004233a467a8bf1043200ac02985bd1a061a3c13581c9185e0f4c651814d1a31008600b881900be008400887f101d6199a02fc01106aa0d4c6678cd117c2336c01580530cce16f41e28cd30bbe335c1e9826a8043008400882b705622092010c0110f1e0aac3c54017802200041618219002e100c07587f0802f00041ab8e5b00220b0c10c835306aa16f412382a50002141c01080170a2204cc20184ad01aa1fc430a81ad150a02fc6748cf51a060a8c02f862b0f921a3c3d8831f181d086628384ff0ba90316062821880231d9c3b988190fe2133c26f87070e9e0ec43b2801100022a8c79887d28ee71d9400888190fe212c425b84b3150e1efa1d8c3b10fed1d9e40c87f107621f9a35ec4711575187e15d8e2c8be7133c55145bf88e2189229ec3251add14761948e0687630ec48358010895b00041aa83f0843332c410c43f5816a081a1d8c3b110321fc451a88190fe20fd4256874b0dd61d74286c4cf003912b61fa8c8507621de4705876c87eb004480b8a1507633f9c00843738a7a328a0d8ce3d0362070c0e381af1ad906c63b981b11ac90b8619286bc84db17ec838420f81aa08a20cfc3110dbd02ee12382bb1641007623884dc802320643f88011003a02ec170883881770dcc30f401d803a33ec28684ff0b3e22ac2d1401d81760044000857d033e083c2f9801c841f19642f0419f817620e41d840bb80220b8200ec80710861614423401189fe) (ReplayFast.packedGroup 6 0x3dc20d3c033034d1d860018efa8d1f000c6a5461f864e187a201c4bf0805129e1df84a68c17000c6ab428186560a0210dc233043517d626b868e834b0694648457b8cd615ea131c00304c5065e292819684cf000c133459b849e17d2289c40908ee1d9a224ca4f09b90bc63cf831b0f2507be3e581ef08920c3481f860b061a40fc0c58187040e144c05a8769064e143c28082f10b351cfe238824a8a27062c0c3830d040e028481f857d0a2620841e587b48a270c3439f903f064e0bc2224c1ef0f96062c0c38449207e082c6eb831b063202843ea8761107a144c3db47618faa028411a87ad1042144e25e8fd70d0111260f78449046a1f42224c57d0f961124050860b0a250bc62be80a91bfa06245638af7042a176c178460b8b2e1e7a289c83d07961edc05a876e88931f2c0c58187040e1f2c18d883d0626208c28085130c1617ec3fb41ef83de1f2c0c4818b030e1d843ed851d0f0e0c341c7863314ba081c39f85db0f5507be3e581ef0ec2062c0c383f50f5a1df417d818704821fcc3bb87f906462d9c224477d85661df23d8ca73086907be0f787ca8e730cac7b641ef8ec2062c0c383f503de0bec3d641ef830e062c1fa82410f5a1fcc3bb87f903de0c8c5b387ed0ea61b0c2678f6f06661834152873887eb0c641fa47ab831232dc0c38ca301ba06cc5f847a7899e04f239fc50f0a021f22062c0c50e7d1e9625d8c0e8f471e8c6b481b51b411e8e0d781c71af51e7e0c381890f8e392a3ccc189030e1f140d781c517fd009e013800e8f2b32dc65181af19991e4e2cb903e8eef0c6c3bb47878652009a39fcc47189a0854624469d85f62fda274c47b0185132e15a8a6682df0bec25d816e89130ad43654015a07e22e400a41ef83de10fe23e84e885e3062c0c68aed15de0bd213dc4831d1d07be3d685130a1218540c4818d03de0a94155829f05361f4c16b87d5031a061c59841ef864607bc34e885883df0c8c17d832d031a061c25e81ef017210bc2fb85fb01f220ac13d827d057a0c4c4068a6704761e520f7c3230d3907b65d38f52823f384c81d40c78f3230ac21f87b1183d02e66f38332803f12d426e401b89921cfa007c327001e18cc3fc800f190a140428986330c16006c00f85fb030e3c4c05c80c7162102e62fd80b9018f161c41340b983122d4c0d78b32803f18cc0c38b1516b207b47898bca8037061c64285010a26003c319860b0f4a2c545ac8189035e2ce200ac189030e00545a78afd036a2c6a00ac189030e031c1788b0c801f007c3d5800f003600540c5818d06220bd40608024803f140428984cb091202e408f81ef06160c3c19e87870c16007c3c987b30afa17a43d18c790f4e03ec3df87c28f27007c2be87930f3e160c3f385e90f671424280856d1d720efc21a4787891202e40f7830f0616007c28485010312144c0c381550c1610d475c8e4a83df047c265818b031a0bd40c38ac103da2b2208fcc85017212242808189001e062c00a8513031a047c17a80250fd6182c06e82251f9a1e945ab8b3704262a6a08fc5010a260cf430587a503dd007e007801f02a2047a0f7c189030e289a05cc4cb067e02e440b81ef1026160440446a18caa170426f41ef8616200c40b830f0f6607bc0c48187036107be0c4818b031a025438b85dd102237dc1138741099e1ffc3a783250d4102e6244833f061e0c2c26581890316144c0c381b1012a3f3c3ef87170bba089c05c88331042064411782af1a6102e605c881b045e1e3a05cc187031206c428485010ada003c00d8787011202e42fd81ee8f0f06440c382af0f0e1fc46a147df830e06240d887c78a1214042b4479f830e20cc3fe87c68f0f003c00f811f0f0e1f8c3cf82b101f631ca3c3c1870ffa133c0c4818d0f261e1c6ef83250e821d3c350cfaf0ca507be35081f103de34da350cc3103da30da244c4cb09121f7c18588010d411ff607d87fc8d4314040c48513030e182c35048018312061c3d28bfd03da2fec0dc8d2e8ffb318c0f68c608fbf0d14244c18b031a122417a8187031222ca244c33d030e062428c41bd8a1e14040c48187036212240de46a18d421f7c6b381b31821132e0548dfd0616132a2eccc0b03663582265c5090a0206240c581871c9615a43fe88030996326c64685d9045e089c40d44cb9006061c0c48e4b001e062c00f84cb035e07ac1178caf1842206c2ec85d48997061c0c48e4b0a1e33142658ccc8ffb061c0c48e4b0a1214040c585130c1615a43fb85fb0f4a064464d8c8d0bb208bc11388208fef06240c38cb3199206bc64f47f18bf61f1a3f5c00f002a006c0b280b90049009e0c5818d061a40fc01382f48fcf20c42fd885e8fc720bc2fd885c8fbf07140d78c068fb30c34007818b030e006c74c47d3802a007c09947cf8a1e140418c87c98b3640fa39cc189031a1ce23dfc7c70b061eca3dec3011fe91ec60f68c228f570594319831d1bf9186e30d8cda8f4f20cc2c188308f4b200c2fd88168f271e242fd87a68f1f1e3c3c947958f2a212c51b88368f471e8c2c187a68f3310fc64d81eb198910fe0f881ef1919016e0c48ca5030e32340c48e4b001e00540d98bdf1a5209fc047808b192e324c63e8cc1070a054465e8cbb00b610fc631852302751e4e0c48187191e329c0d78cb88f1f06240c388a319491e2e19581db0456)) (q (ReplayFast.packedGroup 6 0x10b465d40158afa2de2007c00f002a0532007c189030e06c40d285090a0215a42ee800f06563d02007c189030e06c40d285090a0215a42ef80270316003c02482b5055e0ae43c4805b0f19003e0f781c303ca003a024c0490312061c0d885090a0215b41de8385034a15a42ee85df1a6236146c08d87085a35fa02dcdd7001d009e02d8027036a1e3a013c189030e016c0d881a50a1e14040138087001e40fc17884ac810f073c013818700b606345984027810e06240c3805b03620694284850105ae0b7c01381d106260c5c402856d011204ec0de41d185ae0b7c01381cf9046021c0c4818700b606c428485010ada02241578048810f073c3b78189030e016c0d881a5001e0c3404385df207d073e0e787d90edd073e007876e838706d40e1881c839b06240c38e4a838708bc0f7405b802a053402d4015834a1424007830d002a069419d802680b7016c0d9c189030e323465281b317bd016e02d85090a0206240c380890ada392a0dac23b03dd06960d2800f03ca07bc66641a5999a05360f7823b0fb505063348da2827f356409f8d790366306a09fc1cd036a301209dc83d0b0e20da091c7b91849023e10887b9087901ee3d18ca280df0abc47a405d860e3dec2c38f2c80b3183c0024055890e030a027c4b50ed501260c481870f8a1e642ec403594fa225a017cccd17e206e465b40198bce15d42f44005800a343c00c8ce7005e0e6c680402f806a00bc5f74035800a343c0e98cca805f0014687804f006a345c0178cb5000a343c5788af300763924665867103fe07441438cd8806b0014687801919ce332c0e981bb038e07445f78cb51942336401a8c2d0e420e240478c4e806b0d1c68f8035000a343c5788af30402087c68d805519e60ed402440559a020014687801906ba339a01acccb006a2fbc0028140806b00146878035009f32840e38cca806b00bc65a8065000a343c00c803b199607441dc8cd9068e0e5421a4033849a3e8a017c0051a1e06ec6654005800a32d41dd8033005e2fbc00c8ce70a5600ec72e8cf3006a341c1df804f18da01540aa8347012215b468f80610a8e094c6278c5b1a3501560178bef006a341c74a8005053d013e0178bef006a341c74a80051dea0a7a01ac04f18da3bd401a404f9a0200bc5f78e5d19e600cc0028cb50032339c73386db0da205341af403599b209cc03740338032339c0198d0707323402019c005196a0eec00c8ce70a560ecc28d8cf2805f00142c4402980e61a3a002c00517de34040e7800517de0a34641804f0032339c1ce8029006a31b4019807b0cfa1b441298d1f005e30b46958363194100be00c8dd119cd00a60028bef006a31b409f813708023362002c01919ce00d4636803315e2182c6508029000a332c6278c2d1a02006467383d503d60ebc072868503861b4c66c802f04fe0e646834005805230b4578860b194201945938c451996346c68081eb0032339c2e4800519e63bf41db8fd31db500a600c8ce715e2182c650852300ca2c9c195803518da00dc0148c45043a03742ea8c971e1a022c6798385077e04946838c8300ba0162014cc4f006e0194593832b006a3404014805519e60edc780812280ab320c02a801919ce2bc43058ca10a46019401a8c6d06da0e1c02c8d07077e0e040d24059854204ea014caf10c1632841468028806b00d421d805917de129c77e8d0702960a820a6c3d307aa345c0a68c2c806b006467382691dea32842918035051a320c02c8bef072a0e141db8cf300ba32741b8405984d23bd402c8ca0885b0f4c54585c110e1073e0e78cd884d333640d28bef039f073c66541a595e2182c650802999b2070c665401984d22fbc0148d0f00323b1c65a4019999600640148d0f04d22fbc1de8439190606bc6508ef5034a33621ddcccb035e3282134c0190052343c212805919423bd46838cd9085a01be3138d1e80b307146654029803210b468f80290093188c6834029884a006666580291a1e0164650804904d20064627806100de0eec1dcc1d10ae501be0148d0f04d2341c02c8ca100de0d1c1dc406f80de343a1dcc6231a3d09a61dc8bee811f311468d40598052071c68740198052343c00c81c71941006629b80490052343c57883b917de023c032801913b233cc2a980591a361b541c28e9f04d21b746168ee1029a2a0468b408f8052023c68743b9805205060e98d0e811f06ec65a406f8c52341a014cccb005233cc3008bef0a7607146504029811e313c02c8ccb0a5231b42d585470ada0db45788385077a0ee45f78d07005206e40a08cb500f619ec7268371054201bc146876119b2070c65045ab9612023e047806100d62fbc2c4ccb50372332a2b9c38119b1023e0478cca8a770124761408f811e32845398bef15e21d840dc8cb4811f14ec65a8589199615cc0e28bef007a023a2b9cccb077a15ca2c4c0d51f8915ce0e28bee8a7706bc665451b870e3402200c28d19050d761e985c50a760e6c28d835d0ae61b3c3698e4d0e461c74379836f0b5616242008325096a0d62314c62919b11e7e18e90508f27059c2ce8fba8ecb0cac0ed8225035218cc18d87650b3a059c7f04765863618cc19581db1f7638bc3b2478785f638da3c2c2ab0891086e192821a810f0bc43e740038006021a3bec4790f091c66262871882e712ec0b94769899e) (ReplayFast.packedGroup 6 0x11dc5f4810d01020dec5cc8075051e05722cec477098e13643318db306323424542833901f211c4434886b109e21ca086c319021a2fa42ce45c78b8e01b418c818c8bb33d6c5b645c78bb211842e345b38e4e22d42d988a88bb30c642ea80690319175620490628b8f221469d88908b8b1c9c44245c1848e0a8a2dbc2470c261bc22d9c5fb058916ae831845f08c2183439343f787ee418a093c12b024d16760be80b7815e02da2cac5971bf5164623b82c88b1329dc3cf85970ccd15ee1f38ed484df1cc42cb86590c8e0b8c104809504de3f22093c127004515ce0ca8f751f2d154e32c89cc8a771a5c3618ffa84e70bec139452386aa24e205bc0b70045146e7bb866708e2294c53b450f975a2792284c5990b22009a283c4cf090d05c6180817082170c6408545018abe0abc31844f78c6a38ba12cc0f70045001e12c80068507096427b421186520c340ed82831dd1023e047821089e712f454a44e9860604f21edc3db09bd0bae6fd820705d6093c00144ad9eee000470642f183160bc2253c4c90f411246245848f0c0e2eb421a857d1d19121e19182391baa2a8a23dc5f7112511ce15b8448802b12d412580151c6110b611c83211c71100632385970c0a17fc0d981cf0ac617821edc64b04fd0ede26f87130cf23fea1d9c30b048e0aec823401f8d821c1c3a08333003e189c44a403583363c5401a43af897a1a543a08a6114510eae0c88389a02632321afc65d06c1087610e8eca86a3292c538434f85763d6212cc3af098a0eac1c48259076e12dc1a8834f02c6133c279846106be1a7c1d9877d0fae11b481587e101f20afc349876287670edc12c84b706a20d3c358870920761fa21d7c3b7099e096425b8351069e1ac438484df02c61acc3a5835f0d3e1fec18486811a7e1f921d5c77f076e133c12c84b706a20d3c0b1847109e50e263ee83b7099e096425b8351069e1ac40b184f30d861d4c17d832320b2188419943718622070a1afc259076e12dc0b18351069e133c248434d87121a6a154c6190c7909661d582590fdd097e07c801a84b3097c154825908c211b423287bb0f820d7c204812d20c50d2e1bf906284bf097c3fd8dd305530964238877e84bf096412f846508e21e6c154884c84bf097c25a8e251f660284216425f84b211c412f42d38ea60b2632986550c1a169c1b8425f8f2e097c16487830b0e1002164d0170eb5097e3cb875b099e12d41a8834d069e0fe43c8837715ae1aec3a08f7b059109663d783b704b2097a164d0170f05096625a84cf06960d441a6834f09e6137416487090e8618f45688ae115ae0eb454286d5157e109454f82590fad0b3e52184dc855312d47128fb301420ebc407425f87661fa423983b7099e1ebc15487fb0efe10f43eb82b1064e1f9412f83fd0e621fd212fcf7701f2097a154c473076e133c154883f0f52214c25982ce855311cc1db87af08f61f7419180f9099218cc0b282d30f2e102421e88290552086436086c50e9e1a2c82c81450c1a048426b8d5308be0f441bf813a87ab05946a98fb907a204ea169c4b30efe133c167c2b7059d097e259834b06a20d3c26d87070e121aec35a86e705920b4c1ed83d504bd11ee7bb87ae88e71ebc0878f770ff511a6309805a888b006c2648f1f0f3d10f608d8719003504a6092812903d50ebe1a5834f075d10b61a5834f0f9a0ebc3f242cf86a20d3c26e82cf0e0e0b2435d43b387660eda08fc4b5023e382a167c351069e112416784f287671f9425983b287bf17dc3078486876f0eac3f743b3887a0b3c1d943ab9dd61cb41a583b708e611144228f9f150a1e6c1ef882d056211a442d85fb06960d3403c8561075610b4318446997ae196c53c86891bd23702222c3b708e611ec3968f9f150a129c3f0846906a20d3430784450dea1dfc3eb873305623e6a253cbd70e5a0d2c3fd865b14f237a4674447388e61eba1dbc3b70fb9121e158862c88f73bac26887e888e71f940b18eeb09761fa4396843d08d21f8221ec351069a0d3c268860f0ded10e6376869f151d10b635f873a88030d2c1a784b91e2e3dea1dbc3b709e10f7e23484730f350ede2308475076e1fa21eac57d0bee1e7a1ddc47b09d213bc260866087730da47df43b786460ece1a8834d0c1e3d4c26886f8875f3dec2c3874907131ba41ef43818cba3fba1bcc2b700410dc61bb8ecf1cb50db625c85810ed50d8e044815886bf0ddc3e0435d8b0228a21a9c5f70c610d265d68607162d0cee1238f0904f90bc60ed82d9049a08246fd804100450b9e263813b086d0b1e036849e82471304326408f811e048a150c0ff03d509fe19182fd1a7612d419986210c4e3c7482c4273965a05c2134c31d14c5094e1208d88843b1b2437586c10e9e0c8c26784b50d42013a007c00f0ec9080600787928003003c0004081801e02020ffc00f0df907f600786fe83df003c3c5419d801e06720f5c00f06a5074600782e6839f003c2bd41cd801e1b8a0e1c00f0d2104160078104837b003c2db41b5801e17d20d9c00f0cd506960078644831b003c315418b801e16520c4c00f0b65044e0078112830f003c163414d801e07f209dc00f0b8d021e007859c80b7003c2834049801e0d22013c00f06f1008e011800f839a069400785091172061c280856d070a1f1c2ee8c8d036632fc6628cc7077a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe45d18e5b1f721a2c06784a50b5604840978145028e008c4848077016603a210bc5b100660ff40c384b308e2259410b89ea830f00cc1fc88d70b62061c19184cf11c20bf469d801f08c218ae3a782c8830f00cc1fe84b311be16c40c3862b11a1061e267832306ee135c23082c908121d6422a86790c22184c7f28187175a234a315c4cf0c361372311c4b50c4518a646c895f2036264c190862288930bf4224462785f211ca311c2fd08e711c423946218d7a256a1a9c3070b0e1cfa0c6c4d90cc611dc1a9405b863a13240b285d900b605f618e8fb9031a05f22d8c97900660fe42598977099e2354238847b0b5b0c944ad447b89ba1c1c3a7859084bf11c47184219862e053432440338066097c10c847a8b1316047a7447b91a216b44b343d5848222fa1a9c4711a11086612f803312be23442598323099e137c3898679043225641bc843d1215097e4ad80338c4200cc12f901b096612dc4898471087a00444b6425f8066188426784df042f1c4c33c859a8387165c2c4847b0bc500ce01984b312f1016e2d881c300b6176c3cf417d82ca13242ec863307e20f541be817c836b06cc0da40338c421364192853d085625fc2d380330cc6366c2f38217042a317c7e28d76806710ac2d38979099e137c384869706a6252c547890f110a13240b286330856169c23884df0e161a2c7dc843d12d20ac40a283f707aa0f4400d80330162008a0a2c121025e05140f5825e86a711c426784df0e1619cc384869709b2165c2f1855b209225a430c82b106a61622310c8d511b212cc26784df0c371c4c33c8b928be30c842f8404f8b02013a30cc90f152a25a22d6c3230b590dee26486671efa29dc296837a8be308c42c3804e8b5b0bf423882b71c4d166e11a88be8427084c6b8454981ca03a406980908a33021c072450ba02e252a22dc6550b4e0f521bdc5d90b3d068e082801a808b068c02280410035084618e81ff89923f0473a8e3507ed035e74581fe8117059458c407580ea022c7a480750422022c1a080d6842301d404580510c660d0426b8210868302a43418fba811701d483580750682022c4284117842a35da045c3410812022c26b80eb012611dc1bb8e9b08b202742ed85b10b5a045c2cd4341811601d47f38db3068211dc2048e9b0c1a220435e88648683022c03a8cab1fce133c26e87090e860a42149c8a71f4e227a148c8831f4e22420ddc03b037509d67188325110106ee01c82751489022e045807508f20a442ab81ba85230c341938290837715bc45d81ba852304b436b82931c3e116a045c409011601d4186837b08ee144c74d82910681022e03a84d901161b5c26b83270be2072a0ddccf9195206ec65f408b89b2197c20484c50116142c289847705223a6a045c40909ae186423b8e9b0a32116404545199a4a14642a48f0e8c3315bc0498d248a1715bc04980528117142c045460b896606da302c5a90b15176631b8f368b3b223c29e888089570ddc638837709ae2e8c2ec873d0955074e0e981b91af50fae2f385e507e214941bb837d0ad90f1e09383c685e310a410581990c010a1619384f6849f0c3440f41ef871e06a40f740d983b60c342ce40d78b6a036406b8e7a84233ba40ed830d050a084414082871d660fa428e40d98652076c18685b51cf614741f580d905ea093c0d582f08aaf04b4289416182260582133c267040d0fde31986048527135c22d845707ee0a4c2ab84a916f918162628d528c030ba407b851487930f241e185291ca517fe2a48ece8beb11dc67b45f1851a0a3c759445980c6019c7a341cf89ae418c22c837d0c22073a2f0c9671f4e25622cdc611004d103e207859a8bb30ddc76245c7825e00ca2cdc6110b351676707859d041116de7ed820c8b6713e4353457981360fba078c16701e112ae2bc85ba88530834298820687d712ac72d829c878f11fc3b342959c12190203ac075110906de1fe853c810313143be4075810201d414a8af715f501d60db846100ea0f1c26784dd0e2619e415a9019066d0a5626c8081209606dc63d847706f506de04081b7022a2f020dbc08109b231bc0db84291a1232ac1f58af508121d9c3098611052a16dc0c5811687d710a468483eb195510a60409067036f102426c8667036e0dea038c40908aa01c4214429792b203ec4684081910a136414b808108ee01d420487670b66198c26b837708aa04b414886cd19b516ce2cb84c50636193430185fd0b6502064428075078e171c04045b3839e0df40d984d7036a16cc034809c8b8f11b444345b38636165c2da87771bf60fc42cec0411ce50a5e63d8296886700f43a8429788120dec23b81b79d361d9c148829719b632dc0db8ccc879f13141e783d100b6044c219444587c2111a1bdc8bb1a050a2e145837b07161b621bdccef07462f92145ccdd19c60e5c5f1417d80b6111205bc319067101d603a84c90c66059426c840914ae162405b84611aa60f3c1e8805b06fa418c093815d88e22192086c47110dd02de03a843d110a02042598888810327ac38986791ff6220a03ac07514ae0204057c5d9152d0206263807509b2198c6d983191956342454283390b66109c69082c30c3501d62e38319098e295c23b859d152e043c5b6853302fa02bc0938075051617c45cc8fa3016d01d652b8319098e043c0be80af024e) (q (ReplayFast.packedGroup 6 0x3c6c18586390b4234642c0858705da3fb449142e1802a0b4e13a8329052f03542da82839f7a09de07280e7006e030213ac32904d3076c799425589661bac37286ac842b131c583905d161507fe26784a10c9d074654780a71da100ce18780b507ea38647324015802a00cc44440bb9f4e02ec4b6410d821a230c43e84cf14ca3afc456410d821a21f42678fed09ba0ecc45641878dc20a0a019c0150066257a024c609086900ce0198049002a133c0c384b1091a12dc4c8901b11b2244c23885f3087a0c445438e750ea61d543ab896d129e028435486730dd60ac40ec82ff04660b847c0907303e6172c12a4187864a012400a8991030e2362024c04900660054267899311b2196419388511c3a045e4b68a6512250126019801511b212d4267847109ba1c243a18fa7190a25b200ac01503fe012408b88a706a6219a08bc01503fe01241928891099e0c1c7bd85870e82092c3a78461059232aa00ac015042a00ca00ac03303fe00541fc8049064a12cc13a82691316045c71885a71f7207445d14275899e0c1c7bd85870e82092c3a78461059201420ffc1ff00ea21fa0ffc03303fe085602484b3099e0ee410a84dc83ff00540248033096607fc134901712ad09a608b84cf09ba1c2434b891b11c23f0c642897483ff07fc2598e1b099e137438487431f4e32144a441ffa02e07fc2308325099e11c402888c708820b4a0ffc4cf0966137438484410966133c26e87090e863e9c0fecc851219045e23888e0802b00540ae801500ea0124267887f1c76224204ec09d03fe2adc4b985bf123100560248033002a0ee41344015802a12cc08b8461099e0c9426f862b0e0d045e2fa80159a060054028c46d08e2235a00ac033064e12cc13a801510822aec1928e310c1a169c26b81fd052d005613a803300a2012464284e10e121d0c25981171ef609dc0ff830d15760c94718860d0b4e135c7dc829703fa00542ef85b7164e3b9a0ffc30903fd07f614681fc852f3acc36b81fc84ef24244a485bf119d09d6019804904d3138410ac7090e8632142f04051806601441938e1d0966116a028c04900a107fe181890c83fb32fc67e82151951045e470809d92ea189448d40718b0216144ab4049806601c432c83110c66012423084c51c2e19242be858d0b2617f41b880a91aa606cc1be85ff0bcd012601980710cb2012404e83f9022e19640fe86590966133c19284dd1c621c242d386970bca165c4a68a8f1221045e47784cf064e214470e89d114ca249204ec071006619640fe803300e2027408b80752072138208bc65909660c9471885a70bce3ee46cd8b27022d027601980710cb202740fec4c914ee294c22e409d8066027403841df921618944ac409d8cb20c446e384c51d7e19242138c77052e242a038c049096601c404e83f907fa11c447f409d877214f44c4846f11bd01c60248071117612cc2ce4071809201c41fc83fd131101c625984cf09ba1c2437384d7009200cc31984c50812027422e808b020e38341e681eb01420dfc1ee857d0f3e109c301807108b240b42b88052813b00cc0ef84b3099e137438486970622237c1a489190c4a02744b941df896614f40ccc3110762242c468862512b202761938bad0c0e0aec12382770afa02a40014069810e1424106820b03be14540cc8026809300cc18881ff0cb201a423084c50812385c74d858d03fa01242b185e680d307fc1bb84d70c6612cc0198fe704d2133c26e87090d2e09d42d3888118522e8c72d8e79013a2aec0b284a500d215ea134c033096607fc7f3805b099e1374384869707fe0c9413443ff899e11ea134c947151e242a0ffc26903fe0ff444741ff84d201d40198311076205940ff426984d20ffc681445b88b6234448585bf10a2256222dc53d11be24642df885112e509a613483ff87fa0ffc215c47111bd0ffe1fe84cf09661374383874f12ca0c942c84269899e12cc26f87070e9e09a423082c9064a0ee623888d084d312cc019863304d20ec4264845d197e0ee44a3823d12c90ee626784df0e0e1d3c192845a876312cc26784df0e121a5c1a4853d128e0d44485434992aa2a3c48c42699e8a00cc13488d1121616fc642895884d30c44192853d157610ac46f89190c1a169c2df8e5b1f7225cc19382bb1da604bc1e882470046021c2b94267864a2342090c4c5077100ce01985b10242133c314425f862e0d220c6c4a50319035e75780d6842f0c6c2ca41c380ea222a014ca3f0051069e29081a6833b3ba40ed83291f760c3413340b985f602e20c6c49707610516189819c806700cc31981210b6205140a3816509920c7402d8b1900ea3c92077c31b0b2e1932019c033024203bc0bec99107fe260a077c5b1024205141bb84d7028e132418e80ef00ea09a47068579161503be2d88121028a03bc02d814786aa244a077c12109b2051c31980ef02ca102423b817d16323a6c2a783e50955061e2d4825e81df1364204851308ee131474d866715ea02fc2ec846901dd051e03a8667113233320a2c8d9024300cc1fc85b1030e085c0908471028a34ec4c5414586460adc23884b309b20d5448884cf04be27ac23985a70e160be433981c3129904860c3818d0b620c8c0c384b3024201d4267847305f221fa090c1870b620adc23883770966135c1aa84cf04be27ac23985a70e16) (ReplayFast.packedGroup 6 0x119c0288964839b0c9c246409d802a133c00e84b303be119c04e890f12fe13741a883fd0a7a1c244a5895b01aa003c28a409d8966119c26e87090d2e09241fe853d013a073406a8c85001e0ee4234424992322a54642897283bf133c0ef84b3132e24541fe853d06a2258421e895083bf11c426784b309ba1c243a18997122a0d744cc41cd990a077a04ec4670966136c3848743190a02720c4c05701cd01fe069807f01c5007600e81cd0692133c0c484b308e21374384874312963dec1bd8980839b12cc00a81cd099e11c426e87070e9e25ec6ec895a839b007400a81cd0966133c23384dd0e121d0c383874f064e32143988dd90bc107362679017039a12cc26e88fd08de084606983f4839b22ac3848743190a26647bd8fa71355007600e8015039a243c26784b304ea245423384dd12121c243a18f7b07fd073600e84b3099e073423884dd0e121a5c54a869709b231bc259896904920cac0ed8145076614520e6c1cd0ee61c2434b8a8f096609d41dc824706160aec4288a4d0cb2255a0e6c015099e12cc13a847109ba1c2434b8210803b12cc00a81cd003a005426784b308e213743848697151e133c23884dd0e0e1d3c53282550c1e37643108ebf12b1095612a89ab1d7e26d212ac5971fce143a00ec4b3002a00740e684cf096611c426e87070e121d3c34b8a8f042237644a34211951e254200ec4b3002a00740e6c915121611ac028c60f1575007600a84cf0966007438387090e9e1a5c3a18a95039a37644ad896700a217820e6c97b133225bc028c2bb16e1005600a805111b1043636083af1df1007e17e8323099e34ec13f801f0d861d3c3a182a920b100561ca801500ea09540b28051042211c469d88c2802b0954086801509b20ec40e6801507620dec12a43b1872a014426783230c46264a1cac10d00a225e21bdcf771c1a02ac1bd42d3952a278a12ac10d00a2051e0a38978805303542da83f11dc600a4114410d80a2236408680511111043600a810d00a2035412a847105a61384073847702f90b4e26c810d002a0ca412a8e1d0cbe3ddc07c847110820a9406a870b0d16052403b80e684ab01442678c85022d085611e9006821b014446c8521042a0954086801484ab005412a8370859b244c54a896c821b3ea449d80510219085603a8015061e16d410a425580a2196412a893b021902ee2fb80ba84ab00542da8fb908de0b4a0e8c4cf06a104c62c2823f0261016e267832308e5014602d805110c904c617c8a6d059a0742028c05b002a014412a88df07fa04c446a8323099e12cc26f87130cf20354836800f119d09561d88131099e235425984df0e2619e4191839514a2233a098c8e111aa0bf42678131027a237a098c4b30762235426783da80a3016c43280150a4213dc21e805b11be04c400a805b119e161405488c7014e035412a805107ee0f4407280e7010a030212ac58507fa0954397845889ef016c29084f70b42238446f83fd0b02136432f8dcc89ef005426c8ffc87630fe41d888d688ef01fc237442b874a22e2214c23d032234d21fac07f01cd0dee09d856301a229dc3cf85db0ae10d4e4aa8587133d0bae3218cfe80b70bac215870d0cea0bac02d80750677223c43f83fd08b50bae02d82eb00b601d4259833b110a133c43f83230c4d0cee00a87090e86016c7d480751f110bd61958e6285d7133c259815d09b907fe1fe84e080b7016c17581ff08e212cc290897f07fa062e26784da83130cac0b2831903b602d46fd842909ee062c0c48b8e85d70bac02dc35303fe005426c82f500b6073217ac4b3019a133c19186270c46255a066c32b02ca0c640ed80b507ea37ec0f08003019a03441268a5700450bae384835303fe0bac2de8743002a136417a81cd13010bd67bd850a85d707fc00a847712fd046608c810704330334068802283c30cac0b2831903b602d41758e20839b059406a800f06f5068e2648f7d074a0862082c63302ca0c74195824705ea078475a84c9035606a40e6814d034604142c9833a8ae30cac1148fbd035204ea2b1c13b0c0617f406881a9031208a228ac6971302243c5c2861886a70d4c29081ff08561c2434b8249056e1452215c4cf096610aa1a9c01503fe136463785210cce2bd41108352885729c421584dc8a4311dc00a451588e2133c25984dd0e121c4c34b867904920c8c199831f0a270be4484447781aa16d407380e508ee3ee4255c03701210e56319832b03b60c6c10b800f016602b4068802301e2171a1a9c2c319b60b8615688f483ff0b841ca8131802a0ca4259846f035204c40688229044a169c17482a30c1a144c028835307fa07fa1a9c4b306a62622250c67508b1123670e8f450cbd00ce64281db00650e5600a832905c2210406a85b51dca2e8c0738229072a117223dc5a708ef03545d1446f861e05ec73b81ea86a70fe40ff4349861e05ec73b81eb035203446f242e186a6005417083491232246c234c47107fa12cc26784db0e1a19d406a800f1212116e2c284588693133c259845b08d211c426e87090e161a5c339834907720aec12384710572157c31885f71f5911a64cf835112ad116e1a7843d14ca25d222cc23d1ed110f606a800e87ff3ea448d43b9952a2a3c4a443b38b2e2be21d8c0d50b6a2e8a1b8c0d50b6a0faa1a9c639002a1364170865f1e92))) (q (ReplayFast.packedGroup 6 0x249a0eec07d00450446044847f06ee3b3c0e241018202044401141b783ba3d820c2c55f036d060e0c181850d7107de0fb89d7026227820fbc9210f0228220b7c4c10cb613b206dc0db1ea5045e0438d4d01d103f611a84888043161c0108f7a819308ec15a833080432ae43a4400380062374064802081730b1c1f940a58c1e2412039c1db06563cca010c8d900422352018c3090eb9008643288dd000601cc79a88e11ea2231c15a8323004200c43d286c30afa02841eb8b67014a0b0c6a38b8a814b0c4c701816305fa00c405c87a5066615f42fc80a50d86083434b81d702de0b5407682450cde03f2039c8dd0006045c43288d911aa233c03983230996231a039c4c30b6a0354061822901ca0fc4073807301620ed4048411791ba07dc08b88f911c623c419182311c561b043a78f531dd6240208bc1f711a2233c08b88d483ef237400188d911c20bcc46a88cf118e1e0446841178972045a0f7cba71edd000e00188dc81e3091c13e400380063e4407888df11aa23640f7823f119d07be19188cf0b0a41b436086c70e9e19d47a985d711b60eec46b41e1998e3a2466141c58792396a0dbc5d307ae13d2078c8df11b2000c39680f0833b1724686414784ca3f22078c14711ae0fec0788cbe828f10f40a3886d0aba063e2b78cf8828f0fec43640f1846e0904476400391ba236407888df11c2000c2d08581028e2f5c050818f119e0c1c7bd87490d563e04468418f828e1604662830f1cde2f5c5758ae90abe342c5898c9b035e071467d8caf17da172410f8d12828f231c2a288ce8007219446c88df1ea2238400188c706ba1d043a788d11a8a3bac46d40038b0202a47a8830d0652076c77482a5118e0c241ae83cb0e8e028435b8e0f033a081c469818f000617ec121411784620c843bd40f191be238446a88d9064602ee25c858104821daa02dc11700b603c405d84d90a3503c60a381170176016c00e801509b2199c05f80f1096e095449740f1836e03c470a8248828f045c00e80150a46280a09dc4c51f31045e05d805b022e051c00e813b003a222209dc9910992117470680ab027607843aa86730572096a0f0c5f312be04640d48fdf0451051e08b80bb0622016c00e80151436222c7a289c1047a2a141d589ec822f016c00e81ef1322051c0db87070e121d3c34b85f3059a0d3c4af40bba036007402d81f703de119c0db899113261c243a180bb12f20c8c10e8f4f0b8638c205dc01d036e1c243a184670175016e08b81e100b6005400e898d08ce12c413a897903461a8c4b64275863a196452a864883c3016c25a801d1325016e08b827504fe078413a8117050209fc00e801500b60be482489c0850309fc00e801501e3078407889ec84ff068c00e8015063a132413f8467036e25e44b6870b0cb219cc1ef864884ff0c742a98a0284eb09d454281168177264c30780bb058909d600e896d003a005413a811f132509d62678a1d13da097e23882ce84ab1a8c494424985a624ba0a3c4b71225045e0fb84cf003a045c75f814683ef07bc00e8147003a133c49d81170616244c3958247036e1c2426c866306160aec526899283df005400e898c836f13343ba41a584762552082c3fd020a0d420d1c2470236097c56641058b0a3c8206cc2b11151007600e84b303c2069406c801d002a092408281f701b2007400a8471048e0c5419181b704aa0cac0b28eb5065a136413f86670345041625981ef049209d4238832309661c9c718860d0b4e09fc1408105065608a425685c08503268c17c805a84ff12cc1918a510646133c4e482b3089109d681b895084ab268c83689de836f12cc81b81b7138d092625981ef06460de4528891e834b069406c801d096600540f0888b1e8a41240fb847107aa0acc18f893e83ef133c25986c90dd627ac5388902834b007400a81a5096607820d2c1a5111507be36486eb0a19069619184cf06aa188c80b894081b30074259801501b207840d2888b09660d5402d892b05f23d144d540d9803a12cc00a80d903c3119c307872681b30c8c26780d9034b12cc078c2f700b5036631189f4803b0074442801d01b20054259888b08ce078407884cf09ba069438686750675069632c8a5881e318cc2538fc11eee0c3c26784b3111e0ff426d87070e9e17cc440832703b607bc07881a483c3005444584b3099e119c26e87090e863e244458467111612cc26784dd0e121d0c383874f064e2104642860f06ca376400285a705260a3c28e41cd8322325206cc01d01b1066600a888a81b3133c25980151116119c26e87090d2e30a400a888b039a0c34259846703c218cc44783fd0a7a066477481db06820a14140828701b214742dc850883c312cc26c888f07fa14f47fe8880839b119c25984cf09ba1c243a18327190a1cc4148409d89421c3200ec1cd013a007400a84cf096625fc1fe897b08ce136c383870d0e9e19d42f9895b01aa07844a5858501aa078422c894a83bf08f40fb41cd813a007418784cf002a13640e681df07fa29c4386870b0cea19cc1248e6f054a095412dc60f0c39095622d89508493133c538870d0cea0ff4259853d09b2073422d894683bf13640e6830f099e12cc00a81df1e3639bc64282a51206197c26e8f770e0e1c2407c874f0d6a265c4aa897303220bfc12d82cb1ea5077e2598015132e) (q (ReplayFast.packedGroup 6 0x16c148c4650279016e542805a845b0ff411f9056827b005409e405b80b608b426784dd00b61c2434b828791b2231c54788ce845b12dc25988ca842f00ec81041d39812074c8068da083bb0efc2b741a3990a09f400e805b03460c8412d84b7150a231a0d1c05b11a90076642801c814b020c0ee40018002057a00ec217006209f41438291003a12cc052801f1331029611689150f0241244a8401d896600740d188cd0f02239482480a48347222c0d189050be21c7c4724291842e25ea143c21713190a160758400850311b4027894c842f09f410b82850502406c00f42858502406c00a889108f20a14236804f13150a1619081110df5085e4bc80150502221423c84d9009e198c4bb846d07f2371a0e2c115179905f671b82170a2504f602d88da817b04d402d404f8812135c1bb808907860da41e383d1019e0fba018c27d150a00c448a899712f60bec11c83210d3a03e405e8999009e263205ec32104720cd436486eb0d861b9c05e8461131a0ff42488a70817b0c8411c83350d921bac27083fd131900c613e80bd150a0a0409e80311232267c25b801e80630c8426c8669047205f4230828508da102480d82fb066a1b0c00a8287009e00c44c1849706ee02240e2428793260ff4681417d84720c8426c8669002a0a1417d83350d921bac27083fd02fa11fc68442859226013c48d413d92fe243c4c08309002a0a14230846d12ee02244bc83fd0b0204f4247835b0a690a164bf84b70c090a06040801483330bec28340bd8332222c03a889d09b202045c0408b817a026c045427d92b2095e6428257096a007c4ad425784ae3c0c13e895b04ff2584191825b0966257a13ec2570102259a12bc25700b6099c54288c9096e096c00a88f284eb016c46842738966096a138c5051fa106c60d88c991a4909be23289fe84cb12dc12dc60f06b10966307893e84af016c475405188ca0142052c015003e24140528465157509562598249a0761c1c3a787688467016c431421d896a007a10bc4b70f0d058623c8160841f161c0538e911ef5081e23c851e83f7020c0a8825883f3197c47341e3897a41820f0ccfb1a160e6c67241df92a606444b8404584ae0a62014c029190a01120ebc633001e08840688200827704ec120823513c1011602280bf005104ee4eb823714110116333802920920112085c617000900a6014843d008900a60228029064e042c32c8fee8217266c4b185a90abe08dc0f040ff8a960fc2014c97d021625c41918029131e087448b4029808a03fc18d826f008a03fc2cb813b0eee085c020802881df13142fe80ee827704ec4be40ff808a0c6c07f86df0005064e04480e882770cb407f8045131e064c103410b9e8a0116022810b1d7e04ea085c97d02162924022410b8006042c15b81d68217068c02240c98b6a083a022c045033e042c4f38045026a03244f7410b808a067c0ef810b13ae0114195813b1ba60a5a0efc045026a03244c7410b83be042c4be4103849a040c6a8410b8216263a0efc0451ba6245a022c13b1156077c0fd81df136e279c0c888fb055a01140fc41df92a6077c00182c31d62078a0efc0451d620b0c0ef41fb926226dc4f388fb055a0b0c12a41f98586323a0f1c91704aa25c20efc8c112e1075e1918953122e299c4c7414d857e323a09dc13b1335037e7498c9901bd04ee4a981df027609240fc8917060a263c2c28a8f014e035434d86ab01520c4431982f5048e0aec4a281d703c605320fcc32906c221040fd827083bf07e448b8971131e161454780a70d361aac0ef41f9849204ec188825b06c104ee0fc8249048e0aec09d41f992e2258c4c782ff0b52076411985851242245c70680a103f21aa4394855f0ba507ee1d2823d0abe22e4661414d83f605345d8425b847a0e240c889ef0b0a157c662842b198509264be825b0492287a12dc24904b6270a12ac0fb03220954632425b847e1d7a12acc01191d09264a9899b065a03fc15b823f0b0a04c419b86c70cea175c48b823f065a199c07f8f7d14ee14b42cf85750aee261c51b8e5b1329091676682a2808b0c742648f830089087625d87bc840f41244b841f381122d1a0c9c00301fe03240c9812d098a102423c80ef0c06073a0c9c2f712c603f44ca41118c1a3f4a064c0030192044410e895282eb0aac0ba4111922e132418e83391c1a0a8403e80d101cd032606489a5000604444e9822d043a249a0bac32314cd044619189a50556374c5338926819303243c089528217254c190823105560cba064c00312a6032448b822d12e1032648b81d904620bdc1908e0d014206440f986a90d86032207fc98f12fa044433280ff13360c8c085899d05fa12e42c085890e9a19e412080171ebe2d7c4b882a50289042e2d08a211b4608fc4a940ff93360444332899d0b02258c11c82070326368a05ac0b5063205d407f810b0a7e037c0db81f781a6008a088c97d0006266c0fb843d0221090e06a84a282230ad40fb8f4504820c8c4b189170b520bec19886cb0d821b1c4ca874f0cea194427a860d07f604444c341f783ee272c6e98943043b0c8c26541f783ee374c62b82b504820c8c19886c70cea254c2c2855f0d96175c2e9899508f6261a106c4bb04e507de6e981f6840f16a411c8da483ef081c10689cb03ee250a106c9531242245a103c9a503ee) (ReplayFast.packedGroup 6 0x83a055c2e9028d022e128801c806b094412b401b815a06da009c2df06ad000600d887f0026000400d80131f3e043c4a68081129224244ab894f07f2133c0f3401b8252022c08882ff00263e7c49d801b006a17ec70587470d6e0abc0c8825d05a2083c44440358252022c448401b8102006c2428035011604440098f9f0aae02aa088c0131f3e02040ba408b8252004c7cf811116ee002c32c808b098a0c440408f85032230ca094c013003600060448485094603a415f80008037043c0098f9f0102006c4b58911131617ec08f8b4d130a03e415f82068037004c7cf810f0102006c23680131f3e043c49d8081099e137438486970e862a3c13681748037243448d82ff08da006c48941118222223c0888129099e0d44444412980263e7c08888748157245423282bf015504460888179011212140408973002604a40c882af029905e60888989010225cc009856f0ac20abc15f8cd482430c9c0e5411180263e7c04084d90222022424281210cbe05d40948191194504a60cd8e9318020b2a090c0131f3e020418884c51f0a085448681d112d9044626c856f021e197c55a410f833e004a057c0d501bd02ae0c882af1a79005e00b8e6e8117020444140018112000434940219306182c4ae401785b6005a00dc5870495005e06a8f188027005c4a58013002e2212009c0170026006c08781770162022c010826e8037004c08781770162006c045c0ab015d006e04080170026374c4bc8a07021e05dc00d84dd0e121d0c7bd89e9020604a40f5807d02b212145008e9307f20732010c089021e05dc242812902b1006e266897a802f00844a784b3052e00844a780170966004c3198111111605e4236810f129a006c090808a82f302041668948822302043518948802f00844a784b3010225240888951002e255c0c5884f129a03e4044847f1bf102ae0878a9702f205dc1b480ab024d062e01080811292255c7d3874b0dd6253c25983f908da062a088c021129e12cc0408949002611946e989570c1e080a010c1a30222068c01080130102220c18e863302ca3fec360874f09ae133c087847916da2a5c20c8323059206320bcc10f08f210240bc817702b6056416c80ab00fa07ea0e2c1eb1f65068e0108013021e11e454b8177008602ac057812706c5036e26680da80430084445825511110086009810f1ba605e40bb82d705b6008206dc4650f0900860508081203600840d180da8043406c01041a3a036136433180810b4234640d185870461036e4c6822d132d008610e80db131a00840e240db84620c8c06d423192da183c2328202843b26644ba877904623ccc4b341c59e6625820d1c2a11325044610e8890802f374c009c017110a004c06a80170389013e242815e802f005c027801301aa09fc0d18ffb0d821a8c3a78951022241620d1c04f0026035413f83231fca1b04361874f0d2e2a3c0d184cf0d4616444c6427f810225244b6878104f909b6705899282070494081423f92e617cc13e404f90ea244c1678081121a004c166846101aa1a8c11f804f1229004e00988850026005e04088830a7630a2009c01700260716267894b12b60b3c4bc81c509be13741fc846112ee013c7a640178026005c242804f010209b4140827f0f022524351895085030204484890b121a0aa448a426d8102257c4b6894f0552263200bc01301020b3c0d1823f002e1e044a4894d099e0fe41db401784fa251c4ae84cf07f2005a11fc2cf1222242448583f9038a41120d1c2cf12be260c4a781c5099e068a0f3c46d04d905d60ba890c802f137c38487130cf2005a0bac94912da15144ba40178d2e4104271816303cd004e00b84a3019216d413b83f100260f442ac8aa881af032c06b873c814f127425481bc802f005c487894b096e25e421c80a6820b18144ad40e3941e151450c40178102005c4b98955123205d44c84017802e0b3c082823f129e1184071828112a1038e266846314e2253438480890d2e410c071423f82621184232898d009e11b44c1410581020a8c2308913047e29c4266891508da013c4884017859e041400b895505322642167c4b702fb12cc489401781020a8c0be894f07fa138438986790646005a0bec105026205f20ffc479009d041604081ff0545029e4a5897f12f2029c08242a392e625244b68131121907fe48c891303fe08fe484823f05450b3617b84cf06461e12165c369086a3c5402542c5881211e41e783f683cf0bfc191905703ce0ea2160c8770d4621e2154c2310ef10a8e15590548543267c4c08585047e368a04ec58507fa027426d41c58e121c4c34b8679206e40a2040c1c504a20204151893b003a014412b41c59136016a040c05b0102226c0e282a30541071602d81c505520a8c25b8081058a1514160898c858b2664160d03b04760ad482a42a98546020425b82968547292402d42a19276007c48d4297803e255a040c05b1bfe226c4a5890f01020a5a0d1c46d09b9020602d8dff1136243c25b84d9010225ec23281a31bfe2ed20d1c05b0346133c26e87090d2e2a3c4bc4299951e1a5c384876c82fb264411f817c83470c5c16081a282fb133c0be4297852e26020bec32302f90a5e2a28978834719641a1405b80b609440d1829309b2075c1a78663069e31bc57d429384a2068c02d84d9069e31bc1a0822080b7)))) (q (q (ReplayFast.packedGroup 6 0x28ac09b8ab280c30b74194833f06820aec093800900d601840cd88b283f716d42b7809f15c904ae15f812a82af197478d412b86520b7419f4127804a09e417782dd015215f41048934824b000c15b8020820300a433440b58a5214bc2f44087a0d6049c05a8075025607ec00d80e701d2034c0438101024a055a101c6690405058639e8ef1019504ae00d81030149049e0fd801b003a07ec00d812b024e020c0b041fba0d602d40fd82bd00e9081e0ed8738806300a401841fb825a07ea101c56f013e34420fdc1fb003611e40ac820306fe044a101c4790ba907ee00d808900fa029439285c6803b11e400e41ed85b2390a09dc32303d90006000813a8053000401440038002000a04fc001013d07e600089f683ef000451041e7800219fa0efc00111b9075e000896283a3000420341cf800226520e6c001130d070e0008916836f00044c741a38002266a0ccc0011119064e00088fa831b0004505418b800228120bec001135905e600089ee82eb000447b41718002279a0aec00113f1056e0008952828f00044db413d8002272a094c0011261047e000892c8223000420241058002250a07ec001133903be0008a1681d7000450640db800226f205ec66109d6197a056c09901ba3fca04ec5bd0cc1022e31a8637004d0206033838280ff0f8c22340758002016c4be4073811215ba034c6611ed5016e02d8f3d00c6000419186a3127a380c5114063800225c202fc08701d1016e0008f3b0051014600081de806b000415a82af13cd00c600081f8804300044be40158002239a008c0d500610006000808100b600d46ff84d918de0512000c02100fe0004835805f096e004400a824911510056010805102ba0052028c01508ca004200ac021099e014400a84b709ba1c2434b8fc310c9005602880150465014601a80010f3a0144008405f806a00043ce80110582005605e8021002a017c02d806300e9017e00a8f9f002236cc232860f0b890056010801500be18cc0b28001006a08844414015804200547cf8864802b005444580518d462212008c0010022070a01ac021006a01444b3827d00d202744684069806a01444b3827d00d20002028c03500a2000413a4051806a09f403981c30d463f9c4ad403580fe00040e1808b00e6014425b893b1fce412401a890c813b12d4267825e8117022c19280bd027a09cc46c408b80e600040e18f9f0116406c028408b83860c94824808b04e625b2045c05109661a8c4bc407f817a219203ac015111501ce44788810c16222200ac01500ea0002034c11f0385018e434811f10e5017e149886880af049c7d28022806b1a8c487403180ae3ada010c011017a236400a88db099a00d446f8a710e121a5c02d88d309d22384018805f096610f41438291004100d600880bd00b6234c00a88db006a00c47d4805f802202f446c84b3002a236c133825a806b047c4704031802202f402d88d311aa005435188da80430044019809d119d007e03180e6803b056c0af807d0225004600e8243000241ac00f8011004209f402f8031064a00d202fc973033225a2010c021064616b2010c011003e0c0400e80350042133c02f84870c1625e202fc1ff132d00d61328010803f00048358035002212dc039827d00d2017c00f897480e700d400e801103fe12dc039895b00a225ea039c301096e0c8c70180db133100d60008fe7000200740448011096e00d40348323050a096c0ff896e80d309f44b4805f864a04a201ac01d002212dc01a895b064a07fc12d897a806b00040088251096e0aac1918c0f0142165c105807f0636022407781031a8e3e54034402183fe258200ec00120d600740108001002212dc21e808a804300d400e802113110076056801d006a017c2ae803509b2199c2b78d1080bf11b400884b700be25fc00f899e80bf004425b84cf00021374389867912fe3fec0eb8972803b02b401a8011096e11b426784dd0e2619e4383874f00be3fec3b4801d047d017e082897e806b0004039800120d600d402f8011096e022e4bb801f1315017e01a80110002165c18d89d5096e096c045800112ee25ac4c189850556017c3d2842f08c204b420480a101f20d2c17881ce806b00040398035015b41ac0004035806a13640758663002211b413e84b7099e0c942c584dd04b6169c384808b0bca1d0c2be8a2912e900d6075801108da02b42be8301096e133c12584dd0e2619e401a40eb81d611b413e8011096e0c9412d808b002212dc26784dd0e2619e45c9896881d700042cb80ad802211b402fc4b70002133c26e87070e121c4c3a786970cf205c47fd80a104161b544ad89791bb2017c23c897a806b3fec4c04011800202d401a80110112000403980e9016602b4088814702f200040ba80fd121a0bf40758401123505d617b80fd921603f448a40119222244c000803500e600440bc800080230fe400884cf07f212cc23684db0e0e1c4c3a786791bb2022c0ba890c82f341ac4874145857a0512008c27d206a00420bac2f7046a394201ac00120d600d20a6c01b03ed051e20883c6806b0004712890f123205f401a814705ee244c1fe84cf085a242a0a3c00105ee10f40a3891a8253096c045403592322434094803501161334489861b14e104a6094891b05fa051e3d389128253075c000411183260844043410f860e) (q (ReplayFast.packedGroup 6 0x2a14087809d09d602ec05785bd110e25ac7a88f930bf616842138d14821f02ec4c5409d9efe027405dc00f1efe196c4bb40af815e3dfc32d800f13fa16144d98f51115d02be0348f51117a160445b4069848616042c189b88067120c001400f910e00cc17d80690646260c007895d047216a410683350d8e19d40c2400f815e01a44a689830646035405d800f131502be03480330262260a019c1cd021e073448880af1eee00cc23a8f93039900ce0e68f51065a046c08c82f900662612057c0af00d216f427f40af839a3dfc488406980d2073477580ae80d301a431d81cc80d307340348a19025223fc7c68771034904a60e684c11e7e284c3518a4912e501a60e6832d0c7201a417e8639039a0cb447f86610066134c50941199366269c35189ba81bf3e4401440c985b20b5c6a040af930a0ad4268860f015e03bc17e81ee815f183c26882b503de0bf449b8df11ea222f204ac2b3055a05c2005c00b0b4221ec615403389a2183c15b81ee8063376c1b5402580c605e40e14015990a005200fc18d0252062c2a28146802f13f420540118652009400f87171dd202bc018906f002e32140bd8eeb012a00cc2fd8011139d02561388ed880670abc04a8d42803f005c1478207057e0a9401280af006600c4194906f002e1834064890901be007c4e740df8bf637dc7c7874b08c219dc277865d09e623a2064c03101be17ec15f80af0066000c00f89910192246206fc025015e0ca4837801f133d02be1948025015e037c018906f021e0ac42de8ee90b42255c038823d1b0902be06f855f0b7a0ca4012906f190a04642d08957015e01c411e8bd91b3d046608c801681bf005c06f8ee902330a3c10340df8062009406f82b1021f3cf400140df804a005c306832920de00c406f85bd0b4217ec0388db901aa25147758ed881bf17ec15280711c8a1d1c3398f38819303ec0b9403380620ca4012906f002e18344208033054a032406f85fb00e239147c9874708c21cda06fc0c9006600941878c8520260ca483780ae8193009427580f9065221041528033061e3214809835f006241bc4c880c9139e064408c8eeb0311032618185fb097218f43a386b7012a0982018cc85019225cc018855f190a0324194802520de00cc17685a112e6252411e8f931d6e07746cf4031806207f2064c025003e1c5a018cc85004a00c415f88d3054a0ca48378975002e1834147801f12e6032410389488193157c6f587470ce618bc775846b12dd007e00b828f004a321419483810cba007c0bd8eeb02fa13bc2a7807b0c2a0efc27e871080630094194906f190a3ba419f871705b625cc4ba89491bd6160c3a4867501aa08ac2d3855f047a174a012cc8500c606dc018832904d2056c06880c9004a32142fd85870606070c028812b05a2043a068c3490063321401840c9990a0abc0314025805203f200bc0170052009407e401183220042057c5bd0b4225d409e8956812b25cc0c88954803f0ca404a40178e5a005c15f80d501ca039c25580d1003e032204ac1570cba179416d84ef0bce14941138481035615b2045c4c10051009606a8017012a02bc1958269002e0254057814b048a032415f8c85065600941a282db1e3216bc0458a291bbe15f42fb81810a22039c2f485650bdd00966428017012a02bc0a58245035603240b582bf06560094141408b800612f40b586390e9619dc54a811e804b0cf406f816b0bb6177407280e7004a028401b821f0122022c1b385390bee2d0a0a5cc8506560a34112838f04520b6c06f8f1b0bba392a057cc85057e18e432f80af0296000a0bec1d317b20dca0a5c639199a052c65181f91fda08f40be414b9f0e07ea057c6391ff900960b4802504ed02566428017057e052c48688c7012a3bac25f8c85002e0a94057865d0296246419e85fb0336157c0d4863108c2030a0d4c7350e863fdc49c419b88d617ec2af81f50a02242439a81db0e8639142be8fc91fba183c6e7414b812a02bc32e8639017a11bc77581190192052c073413d80e210a2057c095190a0d847a48909027a02bc48684d3032207d412c8d5e82f7066c7498167807603a2082c2711d41025604a8105027b0cac7d88344820b02541b08c8502ce3d2448440958c7202542de865e812b005c31c82a5190a02540828973006617ec18181f9027a07dc4c88e4509721d2414a86ab02f60b447c54095802e0254064846f038503260d480d10489025614680c8802f025400b417981fa3fb40ef4095812a39bc16c830d06560a6c11181790656210426a80e701ca09dc01b809b07de0e7c74741798656072c737830d190a0cac16c829b0446037c2ee81c11ab505761958f56823f05740be811f0a8a05e2122c32b0489090e5088585137d08fe0928f64828300a40a04233800233320bac2a702e908c630380f0845b0b0c078c31301e101ae4d0806a8443120436a421d8a66048a10cc933127e06940018f3d034506960d1888f12323d4415b895505f2069436541ef864607ba10ac65b017d0846120820f847a051a0fdc1f71a31059e08281f5023d04e600281338c1e222a095c4bd0529049e6448db1027231d2038c071129e160c4c9406186a62642012c12b05de059c16e832900c20864068858f004a0cfc01f8043000601ac099828d044e126c2548fbf086211d40fd406b9542) (ReplayFast.packedGroup 6 0x27c26380a1004e21442f383e906fe001c28c801e804f1b5c2a5856d0a561e5200cc0ed01f2027c2f48019014604343098611051e009c298807a821b124c24a8455083a035207cc0f9014604342b6852b02220a3c3ca41118146124c24a845f051a1e52086c0f90146027c05d849b0932125c24984950c26151c22a845f0bca107c21082890e02098c07840f98176198c07c86130a9a187a07cc2470cc615b418582bb116103b605d871481ab046406a8ce3021233ba06ac12b023a3372051c851017608fa04fc0bb0932197c42880a3034615bc04f8db71b420494000814502e2083a051c2bb040500b619185bd017e09440b580d502b608ec0e182fb02c604342a284bd066a378c3b586c30d2e307434081e90d7203b42f686af0dde044465f4007833203f41918251038600b417d81e3021a068c00386c314a100b606a815a800f058c0c18545097a1a5c3a18c1d0d02377c31f80f9005a028c0f881e90bee29842e38c8d0d72103c07685ed0d5e19b436786ef000e069c088804d1b1638a429b80cf036903560b9832303ae004c04e80628027076c195819901aa3ccc0ae8945044a004c1008f0482e7070c0db80fd0332021c0ef859b046a1b0c2208cbe82e3068c3348241202905b62d0816783ee368a0b0cd8d1b22046c609411999d6337c08c8cf8811701b4045415785ae3b220aaccd119a6048c5f0413199f204c466f4029805219a469c4151a02e0662070c55107d20e0c6b180e0829b3e7c001414b81b6223a075c0eb02aa13c2075c0eb01120662075c0eb0331041600b871081d700a415f82bd02aa054433180eb0052344408287b0829307ac0bb4147870a07420a1c38506e904f61c2836e80170e8400541318746002a097c39d001504ae1cd800a82530e5c00541238726002a08ec3910015046e1c6800a82330e2c0054109870e002a077c3a7001503ae2b0800a81b7157400540d9817e19a206bc13505c103462a68f0e816702ec82d40718732002a031c06301fa077c1ec81c280c301c403040a1825e0422045c54b010b01fc1c14055856e0362025c03d01a1011e1de856e80730154059804b007200a47b980031f220b840ca8046809700e41528055005202cc7b980031f2206ec170403980aa02cc025803901d1012e02a80b3009600f4074404b80520c6c02a80b31e6a3e447b980d7041607b4045804b010a028416182170c863a5a06bc0b302cd0286005856f0141011e06b80470461035e08e804a8143333c669839b19a902561fd800a80ab0154072802900aa022c04a80e90186034c26a85a51dbd02560148f9d012a190c2cc808b01b6135479a86330141025601480550116030c06d8f35012a02ae2b78076812b03a41df8077811e264403b8cc519f617446854077823203ba02ac02909aa1694014808b00aa030c069820101ba0c6c03b812301b618cc04a80a7882a0f9a04ac00b00520c6c0918f3500ba3bbc2a68095197e2f9c0dc8ca880ab035c014831b00ee048c00d808b0186039c07580551e7e029c052814f0156058407b40eb8052035c03b80db09aa3e447a88f3501d61694001800b0ade046c07781e08237156c0f08119023631a41cd8c66823725cc07d8eeb043104662e585cd197d03be6718cc319f2173c1e9899081d700a418d80770c0e048a071ccd11896334c0f38cb881af00a4045831b00ee3ed4091407780523d442be8599015201dc07580d701de02b40148f350e5a038c319802909aa022c061872d0d4a002c06d811907c215746718cef070e33e208cc00b0aba330c0ce8cf881df00a4075857d0152036c79a808b0c661cb4077410f87ce039a07fc56f00b902560a1809481d700a40458e970c66022c0148f3509aa036c2cc86430141038e6a780ff0acd02862be80a9086e038c252814d0141029e03e8e6c80ef00a40458e9701d6053403b80291e6a166406d808b0c66190c21b84a5014d03ae03b80db0116035c32180e3881a10da06bcf9d005102860de80d680ef18cc014808b1e6a036c2be80a9021e000c07580f9132202847c88f510186118410c84bb02da1a6434580e300ee0ae40a440e381f212ec0b6869b0dd202a426a80e7029a03cc25783e7079a038c1ee81430b4a002a087c0550186054c077c0e70ade0534811805c81d7036c01484030c86134a071c4bb069a05b2053c0a701ad036e18d80290e5a03463a8821d06d502fe01481988177022c2608198813b021c0cc409597c60e4c66e407980f2002a034c09502ea064a02ec3c50516002a028c43705ce28ca007ca85001e075c0688198801f056c0ec8051115608bc07e805d036d002e00789770016235c034809d122202ec4c584f312d6073405f89890cba214205fc0bf12ba004444340bf8016235c034809d122202ec4c584f312d60c9c15d8e010436253205dc1cd0cb602ec05f896a8177002c46b8069013a244454a84bb130501a6034896b039a085434f874d039a036c4c5809d12220c2432e80ba81b701a4428896a80d307340348f91131502ee4c48983156e262a034c69f0e9a02746fb89108017241c05d865d0cb6260c005906b1299002e0f280db00d2027448885450016248400889da81b7027407189108177027448880eb20d6036c0cf854501dd027604e800f12ed027604e89891e5e073204ec09d039902be1758cfa813b))) (q (q (ReplayFast.packedGroup 6 0xbc01280870052177c0158031026a01642be80a901aa1a3402f808100ce3b74380801b00fe0f9c07282051c9501fe20a840d082e008c01d822d053d017e2be80a901ce034c1f38085081a017c38040598062021c2ed85df005e035402c800b0d1a0314114888080b30a740178025010e177c2be80a90062035403f80870bbe00c401780d500da0a74012857d0152222c1f3844f00b100c62be8087015200ac2ef8029005e011c012829d084a01cc2978de90866020c0bb80450016108c2098003111612bc2bb85a3006203c416080fb1105021e0178087013a10cc0418007012a320204ec08700fa035204ac09f17ce337c2128c69026e00ca043c087003a001c2d9854b0aaa15f40474087805e00942be829d010e0222047c0af021633e2044c0070ade052c67c408580da0212043c0a90112021c073408981a60212043c00b0101020e038875080fb177c2b7404d9dfa0b1c073402f805a0132010c20b011e031c4a7401f805e0082000c01f000100ce01980008097012c00040759cbe0002039c221000101a60b7800080c71c0c000405b8c760002027ceeb000101360618000808f139400040458906000201ac47d000100be26a8000805b12fc000402b8cae0002014c65d000100962738000804309ec000401d874a00e42d94015858606c2009c07100b9003e2408000801711d40004007808a2222000c0250042001c04181a3064600040eb823906da06da000c323001600540008135017e0664066806280173214003819902023214003823300260052000c0030332021c05f80070b4207dc00081990282001c0768001829a000c00082bf001d00060cc8087000200740054001857a001c0cc81010042000400381a3033203b41298da101b607540448c12801701d40cc4001800e02fc32f800b0a9a001c3a280d10002093c003800b0a9a1d1405f81670002001c0d18237033200440eb40018052001c0cc8001005601a40808cda80570004014800b0a9a001c0cc81250ad204046c4819701d90006000802b04a2001c005802d017e03f42a680d10ad21d14294802f155e03b2017c007034632346d18d8d0b02160c0df40018016153414680070a4e00b405f80fd034641d40d686d700020a3c02680351b22369c6438da901a215a43a285430bd6110c64685171b46050c0bf857f030d00ae16180298016153400381990ade00a40088745010e001c0cc8101017e03b40b34029805e002c2a68029057e2c0c0274029800e0664080800b01a200bc09a854d0dae2c0c2b48001190e14a40148c131b2236340e4802b1b120a3c6d440358016153400380010ad614a40b0400b801600d402d80070ade003c02383bf068e3bd421a405b800e00d429580d9002a394c8008232806b009400380bf0cca1e52012c025002b001c05f865f002a001c075402f800e01cc0cc4015800e0052016c00701b1003e00381208017001c05f865f005d001e0038c85017e001c0cc801103ae0c9400781c3005a03f47f68003057e002c7ea81ce8017002c0cc402d817e00d4007811e801700b4005400f800e00d40074007800e008201ac00700420096642809d017e0544012402d825a07ca003c32d017e020c33180070bce17a42d3857d005a049417e832306663d0c361848b16c100b6016807d006900b604a81990106070c016805a812b0664003800b08fe02247fc407d833201f408181c4806b066407480e70206034c0f54007800e020c17e81cf056a04ea003c32d01060bf405f8663064616f40868b5d16be366c04a80f9024a0cc4360874f0226001c08a8d9106fa3aec2b680350a4a367422285e4822b04240918d8d14e6304a089c43b06ee051c6c886ef1c9a04f42a085430ca103e60cc800b025a0af40f940958332025419680f8821b0cb405f81990cc60dc411a81d681f302fc07c40eb81da3332052c49f00123bca04ac1ff0015020e05f80fc80e300f408a40578dae3f141f8401d8aae0072022c095111d00d66cd80711b19007621f800b817e04340cc80870016198c1b881128017002c05f810d014a03ac0cc807d025a0114171801d006a3d8200ec0eb025a007201ac00b017e04340cc80870226198c052808300fa03741f58705006a026c02b80c0806b04b400580eb053e02fc08680a5033201f402282e5053a135c1f78451000e00d2052c0eb0332021c26b8247049a02941e880cf07de044c7bc86d70069044e33280ed02d9043600580eb025a0c9c0868198801711e408c812d053a10241a584d702b2044c0b483d10836002a08cc12d08123f4c1a5861302be0afc33182c502b205a4089410d80fa004408686de822b010c074411180f22f6c5f581c717bd00d601a866303ae36241098c5c821b0b6402240f98cc600d480540ed8422068a051c0a3180502860508d8a816b36ac6d6811b1829028e6b9811b1ae90286606811b1b1d027e5f3811b19d501ee5f1812319b901260978bec806331a463580ef17a9009e0978ce2803f0eb42128031070500660988be6801733a4684800b17e1001e25f8199003202ec0038f030cc6027c1be801f0bce1794292856c803f006404f80bb000e3c0c331812d09263ab4308844b036602d408a80488033001c0968493092a11e422b4007813e125c2498f7900321b5c00f80bb0cc6001a00fc68708a6187a003c0bb0032) (ReplayFast.packedGroup 5 0x60078063000e0a740128045001600b401f80130846104c21286d500e23bcc1b58023095e026c000804b006a012400ec0dd07ca007400d4035805200d2025ca851e4e030201ac0030586035c01a4049808a003c03180070026039c038809100ca0dac01f86d50046000427d83f109f2004433085bb02ae012a008c4fb09f200442dd40018826003c14e802d0002043a009c03f001e018c0228013009203740488067009e41942b7404f8122019c06a4049801e018c003800b01ce013c02683e9003a0122027c00f009d004e01f800f001602c401b8013009a013e03d8109025e2f92009c00f00c6001c004800d0016004c00e80e10093178c00d403f801e01142a4807101d200ec0318007004100f616180d7016900d60388ef306d6005c0028cd5023a185c6d7403381ba01d2018c2c300de3602015c02b17da048c67d402b99e200ac0188049183100c6015812f19f500ae67286d5009e1a34052813e8003019c01e8000804b011c031402382ca0b7417780970412358a00ec039017603a40738099003a109420b842700ba01b4028401d8016011407480e7013200e405d86331eee03046b18013070600c427c85030aaa016c05380df04d6167c05980c918a9000677f80008037006c1f880e700ce011c1f980e5013600dc01180cb000e00740608025000600d40a9814f070603dc80e860109f20b640d0402581ce039401b83f100ce04d4048401d80360fc40738067008e0fcc072809b006e008c08380bc8037006c00e856f000e01846858cfb023a33c200ec01d01a6011c012829d07c600ac1f3858f04f200c401a868d0172392a018c06b000500ae00e8025053a12a40158025053a12a404580d3019e008c0228149000600c40568041022100c6038800700ed007600d80d31dbe033c06980e9007e008c08380c08037033c0698025000e0a74100800d0046007400d80f307ce109407f401b800e034c006801b019e008c1008047004a0a7401583ed094a3c2a015c40d07cd007606e820b00e602aa006c00d022d006e0698201019e0094003829d004603d41f3801b0ade017403980450222000a00dc0dd04163a5403980d4800f007c00d802f000e020c00e807d1e560352003c01f003600bc2be800700563cac38d8453011e16ca015c02f003e001c022809319d62f9c094818e803f177c01880d5005e007c01880030afa02a401585df0052006c0238025053a1094039852f0866020c2118413095e15dc2d180f100aa014c1468154806300bc012801b0056007c226829d006209ac752805e806300bc00d801f0bbe1134795855904d60234029401b805e00cc017800b053a)) (q (ReplayFast.packedGroup 4 0x24c0058be3000e00140828beb02560062003c00b000204ca001c00f008a000c03c8045001e00040498a2b0002104c2128063008e003c14e8011000e003c0318001111201140498009003e00ac00683d717a50046016816502ee02dc25780431c69001e0218006801b0114007800101262f9a004c00f00020222003c413005a3c442574001804a0114005800f00c6001c000804d0d1a00241f485e3003601a45d680390029002607380e500ce12aa000c00f000215bc00880d4800300440078063000e011400080e90a9200ec010400180220004004803300b900260078063004a000438783ec8003018c01480110002003c02280030026002401e8fd90586035c01880371d5232540d78d6a8013003c016801300c6026c25280110002001c00b8009001a00dc02080511d4215341e04017950a018c387809b000e030400b8aaf20ca015c06e83c0802f018c295856d0a9a419406e80a1014606e45f340138022003c06a40118002003c0318007053a01140018025001600b42118413084a1b540388ef306d6152401184af0136012c00880290586035c00b8db502163352008c00f00c6001c02280710a92108c21286d5053a00b4012841306d6008c257809b00963bcc00080030026039c1f88e3300220b0c06b80e3024d004e031800f0039) (ReplayFast.packedGroup 1 0xbc000800b027200140018045001e0004049800b020a00640778026800b000c022800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24179 : (runProg 6 (evenMask 217) (s24179,get4 s24179 0) p24179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z5715,Z1138,Z1138⟩,⟨(R Z2051 u39 39),Z6809,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u106 Z2982 106)⟩,⟨⟨Z176,(R (R (R Z4770 u8 8) u15 15) u79 79),Z176,Z176⟩,⟨(R u91 Z1388 91),Z6078,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2279 106),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3359⟩,⟨⟨Z488,(R Z5023 u102 102),Z488,Z488⟩,⟨(R u29 Z1506 29),Z6360,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5266 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1810 103),Z6542,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2748,(R (R Z7635 u88 88) u104 104),Z2748,Z2748⟩,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R Z5809 u102 102),Z1192,Z1192⟩,⟨(R u106 Z2175 106),(R (R Z6933 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3062 60)⟩,⟨⟨Z247,(R Z4815 u8 8),Z247,Z247⟩,⟨(R u91 Z1411 91),(R (R Z6174 u16 16) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2320 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨Z512,Z5097,Z512,Z512⟩,⟨(R u29 Z1555 29),Z6410,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3817⟩,⟨⟨(R Z933 u84 84),(R Z5422 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1833,(R Z6604 u104 104),Z1833,Z1833⟩,⟨(R Z2784 u102 102),(R (R Z7677 u64 64) u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1219 20),Z5992,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2199,(R (R Z7015 u64 64) u104 104),Z2199,Z2199⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z298 u102 102),(R (R Z4872 u8 8) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1451,(R (R Z6294 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2358 109),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3614⟩,⟨⟨Z580,Z5181,Z580,Z580⟩,⟨(R Z1654 u88 88),(R Z6456 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2587 49),Z7517,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3873⟩,⟨⟨(R u20 Z999 20),(R Z5475 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1865 u104 104),Z6658,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2843,(R Z7753 u64 64),Z2843,Z2843⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1333,Z6036,Z1333,Z1333⟩,⟨Z2242,(R (R Z7188 u16 16) u80 80),Z2242,Z2242⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4935 u15 15) u79 79),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1489 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7446 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3649⟩,⟨⟨(R Z617 u80 80),(R (R Z5229 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1735,Z6494,Z1735,Z1735⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7567 u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,(R (R (R Z3982 u8 8) u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z5577,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2015 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2887 u104 104),(R (R Z4215 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4334 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),Z5743,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6817 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2992 106)⟩,⟨⟨Z185,(R (R (R (R Z4775 u8 8) u15 15) u79 79) u102 102),Z185,Z185⟩,⟨(R u91 Z1392 91),Z6092,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2293 u124 124),(R Z7371 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3385⟩,⟨⟨(R u106 Z495 106),(R (R Z5058 u15 15) u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1510 29),Z6368,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5273 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6550,Z1820,Z1820⟩,⟨Z2755,(R (R Z7642 u64 64) u88 88),Z2755,Z2755⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4435 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1197 u88 88),Z5966,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2179 106),(R (R Z6939 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z270 u8 8),(R Z4827 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1425,(R Z6186 u88 88),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3528⟩,⟨⟨(R u91 Z546 91),(R Z5118 u102 102),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1581 93),(R Z6420 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z7491,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3827⟩,⟨⟨(R u91 Z979 91),(R Z5434 u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1838,(R Z6612 u104 104),Z1838,Z1838⟩,⟨(R u63 Z2796 63),(R (R Z7687 u64 64) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z6002,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2220,Z2220⟩,Z3207⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z4907,(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1471 29),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3618⟩,⟨⟨(R Z591 u16 16),(R (R Z5209 u15 15) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6464 u88 88) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z7524,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3877⟩,⟨⟨(R u20 Z1003 20),Z5497,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1869 u104 104),(R Z6672 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2850,(R Z7803 u104 104),Z2850,Z2850⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4738 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z6050,Z1345,Z1345⟩,⟨(R u60 Z2250 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3316 u124 124)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4962,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1493 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5236 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u106 Z1753 106),(R Z6504 u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7577 u64 64) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R Z3994 u8 8)⟩,⟨⟨Z1105,Z5606,Z1105,Z1105⟩,⟨(R u103 Z2022 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4231 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,(R Z5759 u102 102),Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R Z6826 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u91 Z3041 91)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4782 u8 8) u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u91 Z1396 91),Z6120,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7401 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3433⟩,⟨⟨Z499,(R (R Z5063 u15 15) u79 79),Z499,Z499⟩,⟨(R u93 Z1530 93),Z6384,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5281 u15 15) u79 79) u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1824,Z6564,Z1824,Z1824⟩,⟨Z2769,(R (R Z7659 u64 64) u88 88),Z2769,Z2769⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z5976,Z1203,Z1203⟩,⟨(R u106 Z2184 106),Z6956,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z284,(R (R Z4850 u8 8) u102 102),Z284,Z284⟩,⟨(R u60 Z1429 60),Z6212,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,(R (R Z7419 u16 16) u80 80),Z2329,Z2329⟩,Z3559⟩,⟨⟨(R u91 Z558 91),Z5143,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1628 u64 64),Z6430,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2555 113),(R Z7501 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩,⟨⟨(R u20 Z991 20),Z5441,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1848,(R Z6622 u104 104),Z1848,Z1848⟩,⟨(R u103 Z2819 103),(R Z7706 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4608 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z6012,Z1307,Z1307⟩,⟨Z2232,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2232,Z2232⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z332,(R (R Z4923 u15 15) u79 79),Z332,Z332⟩,⟨(R u29 Z1477 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3633⟩,⟨⟨Z605,(R (R Z5216 u15 15) u79 79),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6474 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),Z7537,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3881⟩,⟨⟨(R u20 Z1007 20),Z5511,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2859,(R (R Z4198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4745 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z6058,Z1349,Z1349⟩,⟨(R u60 Z2261 60),Z7208,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3328⟩,⟨⟨(R u65 Z440 65),(R Z4970 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7456 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3690⟩,⟨⟨(R Z695 u16 16),(R (R Z5242 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u39 39),Z6518,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7587 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(R Z4008 u8 8)⟩,⟨⟨Z1114,(R Z5621 u102 102),Z1114,Z1114⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2928 113),(R (R Z4236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5784,Z1167,Z1167⟩,⟨(R u106 Z2170 106),(R Z6858 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4804 u8 8) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1407 91),Z6148,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2316 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩,⟨⟨(R u106 Z503 106),(R (R Z5069 u15 15) u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1534 93),(R Z6402 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3810⟩,⟨⟨Z928,(R (R Z5301 u15 15) u79 79),Z928,Z928⟩,⟨Z1829,Z6578,Z1829,Z1829⟩,⟨Z2778,(R (R Z7663 u88 88) u104 104),Z2778,Z2778⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4520 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,(R Z5984 u88 88),Z1210,Z1210⟩,⟨(R u106 Z2188 106),Z6994,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3158⟩,⟨⟨Z294,(R Z4862 u8 8),Z294,Z294⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6254,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2337 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3589⟩,⟨⟨Z568,(R Z5159 u102 102),Z568,Z568⟩,⟨(R (R Z1632 u16 16) u64 64),Z6440,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2574,(R (R Z7511 u64 64) u88 88),Z2574,Z2574⟩,Z3861⟩,⟨⟨(R u20 Z995 20),(R Z5464 u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1858,Z6644,Z1858,Z1858⟩,⟨(R u103 Z2832 103),Z7724,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4686,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z6024,Z1327,Z1327⟩,⟨Z2238,Z7092,Z2238,Z2238⟩,Z3305⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4928 u15 15) u79 79) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1485 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z7442 u16 16) u80 80),Z2435,Z2435⟩,Z3642⟩,⟨⟨(R Z613 u80 80),(R (R Z5222 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6484 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z7552,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩,⟨⟨(R u29 Z1044 29),(R Z5542 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6770,Z1943,Z1943⟩,Z2867,(R (R Z4204 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4757 u8 8),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1356,(R Z6070 u104 104),Z1356,Z1356⟩,⟨(R u106 Z2272 106),(R Z7291 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3339⟩,⟨⟨Z459,(R Z5003 u102 102),Z459,Z459⟩,⟨(R u29 Z1502 29),Z6350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5259 u15 15) u79 79) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1797 103),Z6534,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2719 113),Z7618,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4044 u8 8)⟩,⟨⟨Z1119,Z5645,Z1119,Z1119⟩,⟨Z2041,Z6803,Z2041,Z2041⟩,(R u60 Z2947 60),(R (R Z4246 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,(R Z5719 u102 102),Z1139,Z1139⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6810 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u106 Z2989 106)⟩,⟨⟨Z178,(R (R (R Z4771 u8 8) u15 15) u79 79),Z178,Z178⟩,⟨(R u91 Z1389 91),Z6080,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2281 106),(R (R Z7305 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3373⟩,⟨⟨(R u106 Z489 106),Z5043,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1507 29),Z6362,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5268 u15 15) u79 79) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,Z6544,Z1815,Z1815⟩,⟨Z2749,(R Z7637 u88 88),Z2749,Z2749⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4426,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z5855,Z1193,Z1193⟩,⟨(R u106 Z2176 106),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3066 60)⟩,⟨⟨Z255,(R (R Z4817 u8 8) u102 102),Z255,Z255⟩,⟨(R u91 Z1412 91),Z6178,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2321 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩,⟨⟨(R Z536 u27 27),Z5098,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6412,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2532 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3818⟩,⟨⟨Z934,Z5425,Z934,Z934⟩,⟨Z1834,(R Z6606 u104 104),Z1834,Z1834⟩,⟨(R Z2785 u102 102),(R (R Z7681 u64 64) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,Z5996,Z1254,Z1254⟩,⟨Z2209,Z7017,Z2209,Z2209⟩,Z3195⟩,⟨⟨(R Z299 u102 102),(R (R Z4874 u8 8) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6296 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3615⟩,⟨⟨(R Z586 u16 16),Z5183,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1655 u80 80),(R Z6458 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z7519,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3874⟩,⟨⟨(R u20 Z1000 20),(R Z5476 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1866 u104 104),Z6660,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2844,(R Z7798 u104 104),Z2844,Z2844⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4733 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,Z6038,Z1335,Z1335⟩,⟨Z2247,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2247,Z2247⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4957 u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1490 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7447 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5230 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1736 u42 42),Z6496,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,(R (R Z7570 u88 88) u104 104),Z2660,Z2660⟩,(R (R (R Z3983 u8 8) u15 15) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z5599 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2016 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4216 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4336 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),Z5745,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6818 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4778 u8 8) u15 15) u79 79),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u91 Z1393 91),Z6094,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2297 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3418⟩,⟨⟨Z496,(R (R Z5059 u15 15) u79 79),Z496,Z496⟩,⟨(R u93 Z1527 93),Z6378,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5275 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z6554,Z1821,Z1821⟩,⟨Z2757,(R (R Z7644 u88 88) u104 104),Z2757,Z2757⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),(R (R Z5970 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2180 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z275,(R Z4828 u8 8),Z275,Z275⟩,⟨(R u60 Z1426 60),(R Z6188 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩,⟨⟨Z547,Z5121,Z547,Z547⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6424,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2552 113),Z7496,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3829⟩,⟨⟨(R u91 Z980 91),Z5437,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1842,(R Z6616 u104 104),Z1842,Z1842⟩,⟨(R Z2810 u39 39),(R Z7689 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4116⟩⟩,⟨⟨⟨Z87,(R Z4598 u102 102),Z87,Z87⟩,⟨(R u93 Z1287 93),Z6004,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R Z7071 u16 16) u80 80),Z2223,Z2223⟩,Z3208⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z4912 u102 102),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1473 29),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2382,Z2382⟩,Z3619⟩,⟨⟨Z593,(R (R Z5211 u15 15) u79 79),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6468 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),Z7532,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3878⟩,⟨⟨(R u20 Z1004 20),Z5499,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1870 u104 104),Z6680,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2852,(R Z7804 u104 104),Z2852,Z2852⟩,(R (R Z4194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4740 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1346,Z6052,Z1346,Z1346⟩,⟨(R u60 Z2252 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3318⟩,⟨⟨(R u1 Z408 1),Z4966,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3677⟩,⟨⟨Z671,(R (R Z5237 u15 15) u79 79),Z671,Z671⟩,⟨(R Z1761 u102 102),Z6508,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2677 u84 84),(R Z7580 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z3996 u8 8)⟩,⟨⟨Z1107,(R Z5608 u102 102),Z1107,Z1107⟩,⟨(R u103 Z2023 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u49 Z2895 49),(R (R Z4232 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4354,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z5775,Z1154,Z1154⟩,⟨(R u106 Z2164 106),(R (R Z6828 u64 64) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u91 Z3045 91)⟩,⟨⟨(R Z192 u84 84),(R Z4799 u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u91 Z1401 91),(R Z6124 u88 88),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2313 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3434⟩,⟨⟨(R u106 Z500 106),(R (R (R Z5064 u15 15) u79 79) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1531 93),Z6386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩,⟨⟨Z908,(R (R (R Z5283 u15 15) u79 79) u102 102),Z908,Z908⟩,⟨Z1825,(R Z6566 u64 64),Z1825,Z1825⟩,⟨Z2771,(R (R Z7660 u88 88) u104 104),Z2771,Z2771⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,Z5978,Z1205,Z1205⟩,⟨(R u106 Z2185 106),(R Z6958 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z285,(R Z4855 u8 8),Z285,Z285⟩,⟨(R u20 Z1430 20),(R (R Z6234 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2331 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3560⟩,⟨⟨(R Z560 u79 79),Z5144,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6432,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7506 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩,⟨⟨(R u20 Z992 20),Z5454,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1852,(R Z6624 u104 104),Z1852,Z1852⟩,⟨Z2820,(R Z7707 u104 104),Z2820,Z2820⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4615 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1310,Z6016,Z1310,Z1310⟩,⟨Z2235,Z7085,Z2235,Z2235⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z333 103),(R (R Z4924 u15 15) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1478 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3635⟩,⟨⟨Z606,(R (R Z5217 u15 15) u79 79),Z606,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6476 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7538 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3882⟩,⟨⟨(R u20 Z1008 20),Z5516,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1936,(R (R Z6716 u16 16) u80 80),Z1936,Z1936⟩,(R Z2862 u64 64),(R (R Z4200 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4749 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z6062,Z1353,Z1353⟩,⟨(R u60 Z2262 60),Z7245,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3333⟩,⟨⟨(R u65 Z441 65),Z4973,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3691⟩,⟨⟨Z696,(R (R Z5243 u15 15) u79 79),Z696,Z696⟩,⟨(R Z1788 u39 39),Z6524,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R Z7589 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4016 u8 8) u102 102)⟩,⟨⟨Z1116,(R Z5623 u102 102),Z1116,Z1116⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6794 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2933 113),(R (R Z4238 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,(R Z5803 u102 102),Z1170,Z1170⟩,⟨(R u106 Z2171 106),Z6869,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z227 65),(R Z4807 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1408 91),Z6158,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2317 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3455⟩,⟨⟨(R u106 Z504 106),(R (R Z5071 u15 15) u79 79),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1535 93),(R Z6404 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3811⟩,⟨⟨(R Z930 u84 84),(R (R Z5303 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1830,Z6580,Z1830,Z1830⟩,⟨(R Z2781 u102 102),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1212 20),Z5986,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2189,(R Z7009 u104 104),Z2189,Z2189⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z295 u102 102),(R Z4864 u8 8),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1440 91),Z6270,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2338 45),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3591⟩,⟨⟨Z569,(R Z5163 u102 102),Z569,Z569⟩,⟨Z1639,(R Z6448 u64 64),Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z7513,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3863⟩,⟨⟨(R u20 Z996 20),Z5467,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1859,Z6646,Z1859,Z1859⟩,⟨(R Z2835 u127 127),(R Z7741 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4687,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,(R Z6026 u64 64),Z1328,Z1328⟩,⟨Z2239,Z7093,Z2239,Z2239⟩,Z3306⟩,⟨⟨(R Z347 u79 79),(R (R Z4931 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1486 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3644⟩,⟨⟨(R Z614 u80 80),(R (R Z5224 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1712,(R Z6488 u88 88),Z1712,Z1712⟩,⟨Z2628,Z7553,Z2628,Z2628⟩,(R Z3975 u8 8)⟩,⟨⟨(R u93 Z1070 93),Z5549,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,(R (R Z6779 u16 16) u80 80),Z1945,Z1945⟩,Z2868,(R (R Z4210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4758 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1357,(R Z6072 u104 104),Z1357,Z1357⟩,⟨Z2273,(R (R Z7293 u16 16) u80 80),Z2273,Z2273⟩,Z3351⟩,⟨⟨Z471,Z5007,Z471,Z471⟩,⟨(R u29 Z1503 29),(R Z6354 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3733⟩,⟨⟨(R Z721 u80 80),(R (R Z5262 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1800,Z6536,Z1800,Z1800⟩,⟨Z2731,(R Z7622 u64 64),Z2731,Z2731⟩,Z4052⟩,⟨⟨Z1120,Z5648,Z1120,Z1120⟩,⟨Z2042,(R Z6805 u64 64),Z2042,Z2042⟩,(R u60 Z2959 60),(R (R Z4247 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4326,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,(R Z5720 u102 102),Z1140,Z1140⟩,⟨(R (R Z2054 u8 8) u39 39),Z6813,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z2990⟩,⟨⟨Z180,(R (R (R Z4773 u8 8) u15 15) u79 79),Z180,Z180⟩,⟨(R u91 Z1390 91),Z6082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2283 106),Z7323,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3375⟩,⟨⟨Z491,Z5045,Z491,Z491⟩,⟨(R u29 Z1508 29),Z6364,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5271 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z6546,Z1818,Z1818⟩,⟨Z2750,(R Z7638 u88 88),Z2750,Z2750⟩,Z4064⟩⟩,⟨⟨⟨Z35,Z4428,Z35,Z35⟩,⟨(R Z1195 u88 88),Z5864,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2177 106),(R (R Z6936 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3067 60)⟩,⟨⟨Z265,(R Z4822 u8 8),Z265,Z265⟩,⟨Z1413,Z6182,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3501⟩,⟨⟨(R u91 Z541 91),Z5105,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6416,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),(R Z7489 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3821⟩,⟨⟨Z936,Z5426,Z936,Z936⟩,⟨Z1835,(R Z6608 u104 104),Z1835,Z1835⟩,⟨(R Z2786 u102 102),(R (R Z7684 u64 64) u88 88),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1278 u27 27),(R Z5998 u104 104),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2210,(R (R Z7068 u16 16) u80 80),Z2210,Z2210⟩,Z3198⟩,⟨⟨Z300,(R Z4890 u8 8),Z300,Z300⟩,⟨(R u29 Z1468 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3616⟩,⟨⟨(R Z588 u16 16),Z5185,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6460 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z7520,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3875⟩,⟨⟨(R u20 Z1001 20),(R Z5477 u102 102),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1867 u104 104),Z6664,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2846,(R Z7799 u104 104),Z2846,Z2846⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4734 u8 8) u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R (R Z6042 u16 16) u80 80),Z1342,Z1342⟩,⟨(R u60 Z2248 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3314 u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4960,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,(R (R Z7448 u16 16) u80 80),Z2467,Z2467⟩,Z3658⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5231 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1737 u42 42),Z6500,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2666,(R Z7572 u88 88),Z2666,Z2666⟩,(R (R (R Z3984 u8 8) u15 15) u79 79)⟩,⟨⟨Z1095,Z5602,Z1095,Z1095⟩,⟨(R u103 Z2019 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2890 u88 88) u104 104),(R (R (R Z4219 u15 15) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4346,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),(R Z5756 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6821 u88 88) u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2999⟩,⟨⟨Z189,(R (R (R Z4779 u8 8) u15 15) u79 79),Z189,Z189⟩,⟨(R u91 Z1394 91),Z6096,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2301 45),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3422⟩,⟨⟨Z497,(R (R Z5060 u15 15) u79 79),Z497,Z497⟩,⟨(R u93 Z1528 93),Z6380,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨Z2762,(R (R Z7651 u64 64) u88 88),Z2762,Z2762⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4447,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),(R (R Z5972 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2182 106),(R (R Z6944 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z276,(R (R Z4829 u8 8) u102 102),Z276,Z276⟩,⟨(R u20 Z1427 20),(R Z6202 u104 104),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2326 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩,⟨⟨(R u91 Z548 91),Z5122,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1606,Z6426,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z7498,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3830⟩,⟨⟨(R Z985 u84 84),Z5438,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1846,(R Z6618 u104 104),Z1846,Z1846⟩,⟨(R u103 Z2816 103),(R Z7697 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4599 u102 102),Z88,Z88⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6006,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2224,(R (R Z7078 u16 16) u80 80),Z2224,Z2224⟩,Z3209⟩,⟨⟨Z329,Z4915,Z329,Z329⟩,⟨(R u29 Z1474 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3620⟩,⟨⟨Z599,(R (R Z5212 u15 15) u79 79),Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6470 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),Z7533,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3879⟩,⟨⟨(R u20 Z1005 20),Z5501,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1871,Z6694,Z1871,Z1871⟩,⟨Z2853,(R (R Z7811 u64 64) u104 104),Z2853,Z2853⟩,(R (R Z4195 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4741 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,(R Z6054 u88 88),Z1347,Z1347⟩,⟨(R u60 Z2259 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3323⟩,⟨⟨(R u1 Z414 1),Z4968,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7454 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3679⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5238 u15 15) u79 79) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1765,Z6510,Z1765,Z1765⟩,⟨(R (R Z2678 u84 84) u124 124),Z7582,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4000 u8 8)⟩,⟨⟨Z1108,(R Z5619 u102 102),Z1108,Z1108⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6788 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u49 Z2902 49),(R (R Z4234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4356,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,Z5779,Z1155,Z1155⟩,⟨(R u106 Z2165 106),(R Z6831 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z193 u84 84),(R Z4802 u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u91 Z1405 91),Z6126,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2314 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨(R u106 Z501 106),(R (R Z5067 u15 15) u79 79),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1532 93),Z6392,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩,⟨⟨Z926,(R (R Z5298 u15 15) u79 79),Z926,Z926⟩,⟨Z1826,(R Z6572 u104 104),Z1826,Z1826⟩,⟨Z2773,(R (R Z7661 u88 88) u104 104),Z2773,Z2773⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4516,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1206 20),Z5980,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u106 Z2186 106),(R (R Z6974 u88 88) u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z287,(R Z4857 u8 8),Z287,Z287⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6238,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2332 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3564⟩,⟨⟨Z565,(R Z5148 u102 102),Z565,Z565⟩,⟨(R (R Z1630 u16 16) u64 64),Z6436,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7507 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩,⟨⟨(R u20 Z993 20),Z5458,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1853,(R (R Z6626 u64 64) u104 104),Z1853,Z1853⟩,⟨(R u103 Z2823 103),(R Z7709 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4616 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1316,Z6020,Z1316,Z1316⟩,⟨Z2236,Z7086,Z2236,Z2236⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z336 103),(R (R Z4926 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6312 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7438 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3639⟩,⟨⟨Z611,(R (R Z5218 u15 15) u79 79),Z611,Z611⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6480 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),Z7546,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3883⟩,⟨⟨(R u20 Z1009 20),Z5532,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1937,(R (R Z6749 u16 16) u80 80),Z1937,Z1937⟩,(R Z2865 u64 64),(R (R Z4202 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4751 u8 8) u15 15) u79 79),Z139,Z139⟩,⟨Z1354,Z6064,Z1354,Z1354⟩,⟨(R u106 Z2269 106),(R Z7266 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3335⟩,⟨⟨(R u65 Z447 65),Z4980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3716⟩,⟨⟨(R Z718 u80 80),(R (R Z5245 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,Z6528,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R Z7597 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4028 u8 8)⟩,⟨⟨Z1117,Z5641,Z1117,Z1117⟩,⟨(R (R u103 Z2028 103) u104 104),Z6795,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2942,(R (R Z4239 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R Z5805 u102 102),Z1186,Z1186⟩,⟨(R u106 Z2173 106),(R Z6873 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z233 65),(R Z4809 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 Z1409 91),(R Z6168 u64 64),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2318 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨(R u106 Z505 106),(R Z5093 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1536 93),Z6406,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3813⟩,⟨⟨(R Z931 u84 84),(R (R Z5305 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1831,Z6584,Z1831,Z1831⟩,⟨Z2782,(R (R Z7672 u64 64) u88 88),Z2782,Z2782⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1214 20),Z5988,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2197,(R Z7010 u104 104),Z2197,Z2197⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z296 u102 102),(R Z4866 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u91 Z1442 91),Z6286,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2339 45),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3596⟩,⟨⟨Z574,Z5178,Z574,Z574⟩,⟨Z1645,(R Z6450 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2578 49),Z7515,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3866⟩,⟨⟨(R u20 Z997 20),Z5468,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1860,Z6648,Z1860,Z1860⟩,⟨Z2840,(R Z7742 u104 104),Z2840,Z2840⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4702,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,(R Z6028 u64 64),Z1329,Z1329⟩,⟨Z2240,(R Z7127 u64 64),Z2240,Z2240⟩,Z3310⟩,⟨⟨Z380,(R (R Z4932 u15 15) u79 79),Z380,Z380⟩,⟨(R u93 Z1487 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3645⟩,⟨⟨Z615,(R (R Z5225 u15 15) u79 79),Z615,Z615⟩,⟨(R Z1733 u42 42),(R (R Z6490 u64 64) u88 88),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u60 Z2645 60),(R Z7565 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z3976 u8 8)⟩,⟨⟨(R u93 Z1076 93),(R Z5555 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R (R Z6780 u16 16) u80 80),Z1948,Z1948⟩,Z2871,(R (R Z4211 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,(R (R Z4759 u8 8) u102 102),Z172,Z172⟩,⟨Z1358,Z6074,Z1358,Z1358⟩,⟨Z2275,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2275,Z2275⟩,Z3352⟩,⟨⟨(R Z483 u42 42),Z5015,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1504 29),(R Z6356 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3735⟩,⟨⟨Z722,(R (R Z5263 u15 15) u79 79),Z722,Z722⟩,⟨(R u103 Z1808 103),(R Z6538 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R Z7631 u64 64),Z2734,Z2734⟩,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z1121,(R Z5708 u102 102),Z1121,Z1121⟩,⟨Z2044,(R Z6806 u88 88),Z2044,Z2044⟩,(R u106 Z2978 106),(R (R Z4248 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4332,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R Z5723 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6815,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u106 Z2991 106)⟩,⟨⟨Z182,(R (R (R Z4774 u8 8) u15 15) u79 79),Z182,Z182⟩,⟨(R u91 Z1391 91),Z6086,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2286,(R (R Z7342 u64 64) u88 88),Z2286,Z2286⟩,Z3382⟩,⟨⟨(R u106 Z492 106),Z5047,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1509 29),Z6366,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5272 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z6548,Z1819,Z1819⟩,⟨Z2754,(R Z7639 u88 88),Z2754,Z2754⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4434 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),Z5954,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2178 106),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3068 60)⟩,⟨⟨Z267,(R Z4824 u8 8),Z267,Z267⟩,⟨(R u20 Z1424 20),Z6184,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2323 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3506⟩,⟨⟨Z542,Z5110,Z542,Z542⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6418 u104 104),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2550 113),Z7490,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩,⟨⟨(R Z962 u27 27),Z5433,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1837,(R Z6610 u104 104),Z1837,Z1837⟩,⟨Z2787,(R (R Z7686 u64 64) u88 88),Z2787,Z2787⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4576,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z6000 u104 104),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2217,(R (R Z7069 u16 16) u80 80),Z2217,Z2217⟩,Z3206⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4904 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1470 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3617⟩,⟨⟨(R Z590 u16 16),(R (R Z5208 u15 15) u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6462 u88 88) u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z7522,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3876⟩,⟨⟨(R u20 Z1002 20),Z5495,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1868,Z6668,Z1868,Z1868⟩,⟨Z2847,(R (R Z7802 u64 64) u104 104),Z2847,Z2847⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4737 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z6046,Z1344,Z1344⟩,⟨Z2249,(R (R Z7192 u16 16) u80 80),Z2249,Z2249⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4961,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1492 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,(R (R Z7451 u16 16) u80 80),Z2473,Z2473⟩,Z3672⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5233 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u106 Z1752 106),(R Z6502 u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2675 u124 124),(R Z7575 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R Z3992 u8 8)⟩,⟨⟨Z1098,Z5603,Z1098,Z1098⟩,⟨(R u103 Z2021 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2891 u88 88) u104 104),(R (R (R Z4220 u15 15) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4347,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),(R Z5757 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6823 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4780 u8 8) u15 15) u79 79),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z1395 91),(R Z6098 u64 64),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2303 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3427⟩,⟨⟨(R u106 Z498 106),(R (R Z5062 u15 15) u79 79),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1529 93),Z6382,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩,⟨⟨Z883,(R (R (R Z5280 u15 15) u79 79) u102 102),Z883,Z883⟩,⟨Z1823,Z6562,Z1823,Z1823⟩,⟨Z2764,(R (R Z7652 u88 88) u104 104),Z2764,Z2764⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1202 20),Z5974,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u106 Z2183 106),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z281,(R Z4849 u8 8),Z281,Z281⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6210,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2328 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3553⟩,⟨⟨(R u91 Z554 91),(R Z5139 u102 102),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1627 u16 16),Z6428,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2554 113),(R Z7500 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3831⟩,⟨⟨(R u20 Z990 20),Z5439,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1847,(R Z6620 u104 104),Z1847,Z1847⟩,⟨Z2817,Z7702,Z2817,Z2817⟩,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4600 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6008,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2229,(R (R Z7080 u16 16) u80 80),Z2229,Z2229⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z330 103),(R (R Z4922 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1475 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7434 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3632⟩,⟨⟨Z600,(R (R (R Z5213 u15 15) u79 79) u102 102),Z600,Z600⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6472 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),Z7536,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3880⟩,⟨⟨(R u20 Z1006 20),Z5504,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6704,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2856,Z7840,Z2856,Z2856⟩,(R (R Z4196 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4742 u8 8) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,(R Z6056 u88 88),Z1348,Z1348⟩,⟨Z2260,(R Z7203 u88 88),Z2260,Z2260⟩,Z3326⟩,⟨⟨(R u65 Z434 65),Z4969,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7455 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3689⟩,⟨⟨(R Z694 u16 16),(R (R Z5241 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1786 u39 39),Z6512,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7583,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,(R Z4006 u8 8)⟩,⟨⟨Z1111,(R Z5620 u102 102),Z1111,Z1111⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6791 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2921 113),(R (R Z4235 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,Z5781,Z1158,Z1158⟩,⟨(R u106 Z2166 106),Z6834,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z195 1),(R Z4803 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1406 91),Z6130,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2315 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨Z502,(R (R Z5068 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1533 93),(R Z6398 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z7481 u16 16) u80 80),Z2522,Z2522⟩,Z3773⟩,⟨⟨Z927,(R (R Z5299 u15 15) u79 79),Z927,Z927⟩,⟨Z1828,Z6576,Z1828,Z1828⟩,⟨Z2775,(R (R Z7662 u88 88) u104 104),Z2775,Z2775⟩,(R Z4087 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4518 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1208 20),(R Z5982 u88 88),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u106 Z2187 106),(R Z6979 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z290,(R (R Z4859 u8 8) u102 102),Z290,Z290⟩,⟨(R u60 Z1432 60),(R Z6246 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2333 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3566⟩,⟨⟨Z567,Z5155,Z567,Z567⟩,⟨(R (R Z1631 u16 16) u64 64),Z6438,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7509 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩,⟨⟨(R u20 Z994 20),Z5459,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1854,Z6636,Z1854,Z1854⟩,⟨(R u103 Z2829 103),(R Z7722 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4676,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,Z6022,Z1323,Z1323⟩,⟨Z2237,Z7089,Z2237,Z2237⟩,Z3304⟩,⟨⟨(R u103 Z342 103),(R (R Z4927 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1484 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7439 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3641⟩,⟨⟨(R Z612 u80 80),(R (R Z5220 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6482 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),Z7550,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3885⟩,⟨⟨Z1042,Z5537,Z1042,Z1042⟩,⟨Z1940,Z6766,Z1940,Z1940⟩,(R Z2866 u64 64),(R (R Z4203 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4755 u8 8),Z141,Z141⟩,⟨Z1355,Z6066,Z1355,Z1355⟩,⟨(R u106 Z2270 106),(R (R Z7271 u64 64) u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3337⟩,⟨⟨Z455,Z4986,Z455,Z455⟩,⟨(R u29 Z1501 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨(R Z719 u80 80),(R (R Z5258 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z1796 103),(R Z6530 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2713 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4032 u8 8)⟩,⟨⟨Z1118,Z5643,Z1118,Z1118⟩,⟨(R u103 Z2029 103),Z6801,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2946,(R (R Z4240 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,(R Z5807 u102 102),Z1187,Z1187⟩,⟨(R u106 Z2174 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3061 60)⟩,⟨⟨Z244,(R Z4813 u8 8),Z244,Z244⟩,⟨(R u91 Z1410 91),(R (R Z6173 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2319 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨Z506,Z5096,Z506,Z506⟩,⟨Z1553,Z6408,Z1553,Z1553⟩,⟨(R u49 Z2529 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3816⟩,⟨⟨(R Z932 u84 84),(R (R Z5308 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1832,(R Z6600 u64 64),Z1832,Z1832⟩,⟨(R Z2783 u102 102),(R Z7673 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1216,Z5990,Z1216,Z1216⟩,⟨Z2198,(R Z7011 u104 104),Z2198,Z2198⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z297 u102 102),(R (R Z4870 u8 8) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u91 Z1445 91),(R (R Z6293 u16 16) u80 80),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3613⟩,⟨⟨Z579,Z5179,Z579,Z579⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6452 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z7516,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3868⟩,⟨⟨(R u20 Z998 20),Z5471,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1864,Z6656,Z1864,Z1864⟩,⟨Z2841,Z7749,Z2841,Z2841⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4714,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z6032,Z1330,Z1330⟩,⟨Z2241,(R (R Z7151 u64 64) u104 104),Z2241,Z2241⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4933 u15 15) u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1488 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3647⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5226 u15 15) u79 79) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1734 u42 42),(R (R Z6492 u64 64) u88 88),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7566 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,(R Z3980 u8 8)⟩,⟨⟨(R u93 Z1077 93),Z5573,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1949,Z1949⟩,Z2877,(R (R Z4212 u15 15) u79 79)⟩⟩,⟨⟨⟨Z174,(R (R (R Z4769 u8 8) u15 15) u79 79),Z174,Z174⟩,⟨Z1359,Z6076,Z1359,Z1359⟩,⟨Z2277,(R (R Z7298 u16 16) u80 80),Z2277,Z2277⟩,Z3353⟩,⟨⟨Z486,Z5017,Z486,Z486⟩,⟨(R u29 Z1505 29),Z6358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5264 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),(R Z6540 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2736,(R Z7633 u88 88),Z2736,Z2736⟩,(R (R Z4055 u15 15) u79 79)⟩,⟨⟨Z1128,Z5711,Z1128,Z1128⟩,⟨Z2047,Z6807,Z2047,Z2047⟩,Z2979,Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24179 ok24179)
