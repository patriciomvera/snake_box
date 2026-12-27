import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547936280) (lf 1153040265016705092) (lf 57349)) (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 698139315229851656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 666607514862911496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1188963496369373188) (lf 900805692213452828) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 8264852999531353325596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040681671) (lf 1044920335231418382) (lf 16040681671) (lf 16040681671)) (node (lf 16577880275) (lf 140753864065036) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 1008901984982138926) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579237) (lf 810734799445983262) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106505241) (lf 90170355744804) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 108862791794726) (lf 3178765) (lf 3178765))) (node (node (lf 87421443301511) (lf 1080949682140479516) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 864785691555921964) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1071957876786708536) (lf 1892581) (lf 1892581)) (node (lf 3211601) (lf 134151424835620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 109964250185800) (lf 8781713156148537688168) (lf 1597579)) (node (lf 1351843) (lf 900812294651969560) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 1130531058946473992) (lf 14430036103) (lf 14430036103)) (node (lf 7584194605) (lf 882780298319101960) (lf 7584194605) (lf 7584194605))) (node (node (lf 110512261111941) (lf 878297595452440606) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 8264916049926136627228) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890715720) (lf 972862741596012564) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7986815065) (lf 101165002326036) (lf 7986815065) (lf 7986815065))) (node (node (lf 79724190736521) (lf 963875879145463872) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 8265105202209998159902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 134151425712164) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522845) (lf 16509747248) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301653) (lf 11275468876) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 7896017207143898185774) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 1130534361507938372) (lf 7315726437) (lf 7315726437)) (node (lf 3490139) (lf 134152767078448) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 774702701744513048) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 783709903146827800) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166948361) (lf 1130493675819008012) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143666995246) (lf 1153029265873731592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11476770955) (lf 107213927809068) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 900805692481929244) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1071941933532561430) (lf 1761367) (lf 1761367)) (node (lf 7986864191) (lf 1098986071150592020) (lf 7986864191) (lf 7986864191))) (node (node (lf 1220629) (lf 1080973874818842696) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 963869287578779700) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728667) (lf 1062940781927301158) (lf 1728667) (lf 1728667)) (node (lf 3375405) (lf 16376168516) (lf 3375405) (lf 3375405))) (node (node (lf 101715094462601) (lf 963865987433283630) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 7379562419573154644020) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 138005085470790) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195245) (lf 1071984262045827120) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764852231) (lf 1080947480969109528) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 8265042148516679974936) (lf 11745419399) (lf 11745419399)) (node (lf 1044953874296258756) (lf 1130534357749841932) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194665) (lf 107761535320076) (lf 7584194665) (lf 7584194665))) (node (node (lf 95118293049483) (lf 900814494413422636) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 1008898686111711262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 14496784472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3219847) (lf 135249997512726) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 864774701003046936) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703145) (lf 1080981569588297814) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 127553751547952) (lf 1827031) (lf 1827031)) (node (lf 3506497) (lf 129757942218856) (lf 3506497) (lf 3506497))) (node (node (lf 221195) (lf 1008916277358231624) (lf 221195) (lf 221195)) (node (lf 106115624304824) (lf 8855337980866691924032) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 1098997068682952760) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212853870620) (lf 1153049061109858372) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 6420178589958019465240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026930679425286276) (lf 738675560167014408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110232232) (lf 82472499068936) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1188989885655097350) (lf 963859940924637212) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745468587) (lf 864783497901375516) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 134150821625870) (lf 16040648847) (lf 16040648847)) (node (lf 134706416615604) (lf 108861181181966) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956871) (lf 864790095440904244) (lf 9731956871) (lf 9731956871)) (node (lf 11363464596172608782356) (lf 7379562407478526738462) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 729161) (lf 882795697320525860) (lf 729161) (lf 729161)) (node (lf 3211535) (lf 130853024677926) (lf 3211535) (lf 3211535))) (node (node (lf 118207768879239) (lf 810734804009386014) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 900814488574951468) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1130538758749208632) (lf 1876131) (lf 1876131)) (node (lf 3391829) (lf 1098986072224333860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 123154966773795) (lf 140753864818792) (lf 1089541)) (node (lf 1351717) (lf 1080956279747117080) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057873069) (lf 140746615554056) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110512261243017) (lf 864777994370547742) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271053890715720) (lf 138005085061140) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 206716105719896) (lf 129752305074196) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 9731948680) (lf 1080969471201927232) (lf 9731948680) (lf 9731948680)) (node (lf 12416606359) (lf 810742502201393196) (lf 12416606359) (lf 12416606359)) (node (lf 1558297153620230170) (lf 140748495478820) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3490079) (lf 118759604551736) (lf 3490079) (lf 3490079))) (node (node (lf 48932092846103) (lf 783720902826508332) (lf 48932092846103) (lf 48932092846103)) (node (lf 499741) (lf 7896071250339426730030) (lf 499741) (lf 499741)) (node (lf 7315693605) (lf 1130538759554515012) (lf 7315693605) (lf 7315693605)) (node (lf 3408225) (lf 1062957271447273520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 810737553325326360) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 7084360455804573614104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028745) (lf 137998104920076) (lf 7047028745) (lf 7047028745)) (node (lf 132507192058031) (lf 1098987169856929800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 11274911779) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 963856087936237596) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426781003799) (lf 11007123492) (lf 65426781003799) (lf 65426781003799)) (node (lf 210014103650366) (lf 8707908119275567382548) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1946361877) (lf 131954482479180) (lf 1946361877) (lf 1946361877)) (node (lf 1107989973884518550) (lf 105564391178304) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101304989) (lf 138005085208614) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 127556637229126) (lf 3211569) (lf 3211569))) (node (node (lf 119307280490633) (lf 900818891184865332) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 8855301945472603127860) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 140754334302278) (lf 7047274567) (lf 7047274567)) (node (lf 3244399) (lf 140753326932016) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9597689991) (lf 711654507528044572) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 1080947480969445400) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296242312) (lf 1130538755796418572) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13577312605488510992432) (lf 129751768203276) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95118293049477) (lf 107213927055404) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 7379472335485979164702) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 15838961772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 11006246948) (lf 3350935) (lf 3350935))) (node (node (lf 810731505810817156) (lf 1008889889079164952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864792845361676440) (lf 7379481350381815316524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556818520) (lf 138004682096688) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195205) (lf 17181769832) (lf 3195205) (lf 3195205))) (node (node (lf 1269899) (lf 131951059927116) (lf 1269899) (lf 1269899)) (node (lf 140750441922744) (lf 8265105220901695832128) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927)) (node (lf 3416479) (lf 1099008063799394360) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 94568939913260) (lf 8707908146763358076998) (lf 1335429)) (node (lf 999886538786652302) (lf 711652309108768792) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027664485213765386246) (lf 85221278351368) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040960235) (lf 108860778528776) (lf 16040960235) (lf 16040960235))) (node (node (lf 110510650499207) (lf 1008913529384468508) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 1008898685977493532) (lf 15772016811) (lf 15772016811)) (node (lf 130855441318030) (lf 10403086356) (lf 130855441318030) (lf 130855441318030)) (node (lf 2023543) (lf 135249460641806) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911371) (lf 963869287243235380) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 8855301933377975222302) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287234073) (lf 972867689868099620) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 12348489776) (lf 3277079) (lf 3277079))) (node (node (lf 14429642899) (lf 963857191340261406) (lf 14429642899) (lf 14429642899)) (node (lf 2056347) (lf 1008900880974053420) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 1130512371275055172) (lf 1892515) (lf 1892515)) (node (lf 3539285) (lf 140753864261668) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 131951059927107) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 7379472332187444281368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047028807) (lf 140747891343368) (lf 7047028807) (lf 7047028807)) (node (lf 1080994218402152620) (lf 1098979473275420680) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454317793297612932) (lf 86866519416862) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 7896017197248293535772) (lf 130303739076749) (lf 130303739076749)) (node (lf 1089988771729391762) (lf 738675561106538518) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 206715166064696) (lf 17181081620) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 3422740499) (lf 109964249628744) (lf 3422740499) (lf 3422740499)) (node (lf 16577405095) (lf 1080958479844114476) (lf 16577405095) (lf 16577405095)) (node (lf 2056413) (lf 882796796832153638) (lf 2056413) (lf 2056413)) (node (lf 3227941) (lf 16376070200) (lf 3227941) (lf 3227941))) (node (node (lf 48932092846089) (lf 94567664287788) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 8265042160611307880494) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 1130522267014070342) (lf 15638241477) (lf 15638241477)) (node (lf 3539297) (lf 1044943972181000240) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 900803493190197272) (lf 13221798021) (lf 13221798021)) (node (lf 1324083581831888902) (lf 8264952076524132401176) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 1153040260990173192) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 24740957888517) (lf 123156577386563) (lf 24740957888517) (lf 24740957888517)) (node (lf 91277957943850287122169894) (lf 8855401011470265925660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151126) (lf 1269808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248944320) (lf 10066722838) (lf 17248944320) (lf 17248944320))) (node (node (lf 3557007381) (lf 1080987066810892384) (lf 3557007381) (lf 3557007381)) (node (lf 3825639449) (lf 109962437689416) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 140754334040102) (lf 794719) (lf 794719)) (node (lf 3424565) (lf 135253218738246) (lf 3424565) (lf 3424565))) (node (node (lf 972861642219094152) (lf 1080962876280012852) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 1008905279020564532) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1071975468972752984) (lf 7449927719) (lf 7449927719)) (node (lf 3457393) (lf 140753998102576) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134610055) (lf 783715955829489692) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 756691609286066204) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 16845488142) (lf 1663115) (lf 1663115)) (node (lf 141303419347177) (lf 7969732107153134878732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 774704907479523466) (lf 1080958479508570156) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3557187603) (lf 8855211861385427648542) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 1999003) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 127554355527716) (lf 3514795) (lf 3514795))) (node (node (lf 17044108140563) (lf 774704907478728732) (lf 17044108140563) (lf 17044108140563)) (node (lf 516123) (lf 8855220876281263800364) (lf 516123) (lf 516123)) (node (lf 123709958095064) (lf 17181138992) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 135255903092846) (lf 3162439) (lf 3162439))) (node (node (lf 1279055281468424204) (lf 5829873772398985314328) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 614467) (lf 1008916274136842312) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 1108016360619688046) (lf 7584161865) (lf 7584161865)) (node (lf 3539325) (lf 7969885260326791331908) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 98966986424372) (lf 1099005866923589720) (lf 1335431)) (node (lf 303139) (lf 774711505085366296) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 1130512367248523272) (lf 15503794375) (lf 15503794375)) (node (lf 9224444023324234301610) (lf 130851011411976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84122371432581) (lf 92369916772382) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 7084324429206577840156) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510190665) (lf 828747553519894548) (lf 6510190665) (lf 6510190665)) (node (lf 7986798679) (lf 1153022669206519822) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671480967) (lf 1080962877555081268) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 8855337962174994251806) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 1062939682415673380) (lf 119311441666201) (lf 119311441666201)) (node (lf 3375389) (lf 15570108464) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 95668787085358) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 8855446056262632734764) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 1130531062973005892) (lf 1990851) (lf 1990851)) (node (lf 3490135) (lf 7969876236634862157862) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 711652308504789016) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 8855211858086892765208) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 698140415009931276) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1008893184392585246) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 864776895462899740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257321074708) (lf 1130511268676403222) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 25502253116) (lf 134150351093780) (lf 25502253116) (lf 25502253116))) (node (node (lf 14161191059) (lf 1008916280780783688) (lf 14161191059) (lf 14161191059)) (node (lf 12819161239) (lf 1008901985317683246) (lf 12819161239) (lf 12819161239)) (node (lf 2056415) (lf 972868789379727398) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559))) (node (node (lf 10330573028832560988168) (lf 810743600102408238) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 1080959575597350958) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901)) (node (lf 3211625) (lf 140750776483888) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 963877532842246168) (lf 2617319431) (lf 2617319431)) (node (lf 11745435815) (lf 7896071238244798824472) (lf 11745435815) (lf 11745435815)) (node (lf 128107668906181) (lf 1130531059214909452) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946225) (lf 1153049057083326472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887652997285959254020) (lf 878297596391964716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 864783498035593246) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 13154607172) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303352131776) (lf 127553416003606) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99516339626131) (lf 92369178460184) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 117659019165772) (lf 12416622745) (lf 12416622745)) (node (lf 778271) (lf 108862053597232) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850651272) (lf 1008911879311720512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047669808) (lf 8855446060660679245876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 1130538760896692312) (lf 16040927463) (lf 16040927463)) (node (lf 3408249) (lf 1153029269094957112) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355901063) (lf 810733699330375708) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 7084261378811794538524) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167947789) (lf 882790748645785614) (lf 5167947789) (lf 5167947789)) (node (lf 140753663525096) (lf 1098979473543856140) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 25840603750411) (lf 900815593925050414) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466515) (lf 8264925058224903012382) (lf 1466515) (lf 1466515)) (node (lf 5973401625) (lf 2097307) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 17181212708) (lf 3227913) (lf 3227913))) (node (node (lf 10256777027746147745798) (lf 900805697045331996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548459) (lf 7896017206044386557996) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 891813891691561016) (lf 843877) (lf 843877)) (node (lf 3342663) (lf 17181884534) (lf 3342663) (lf 3342663))) (node (node (lf 846763051944411276) (lf 6641530511643681980440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 1080981565829988428) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 17181925620) (lf 128108608430249) (lf 128108608430249)) (node (lf 3441023) (lf 8560262135479863541828) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90119) (lf 107212585435160) (lf 8707908145663846449220) (lf 90119)) (node (lf 34636696838159) (lf 8855139800492854706200) (lf 34636696838159) (lf 34636696838159)) (node (lf 125357748953282) (lf 698140414741495816) (lf 125357748953282) (lf 125357748953282)) (node (lf 1080992019110461608) (lf 7231790284410349322248) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9740205143286557491204) (lf 900827138327379996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279962468488) (lf 8855148809891132719132) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13624729743) (lf 1130531059349127182) (lf 13624729743) (lf 13624729743)) (node (lf 16577880243) (lf 91268994875406) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 1008901980485607470) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 7896017198347805163550) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401625) (lf 137999715532836) (lf 5973401625) (lf 5973401625)) (node (lf 3195149) (lf 118758396592166) (lf 3195149) (lf 3195149))) (node (node (lf 10671562903) (lf 92369581113374) (lf 10671562903) (lf 10671562903)) (node (lf 1564827) (lf 7896071249239915102252) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 1130534360702631992) (lf 1925349) (lf 1925349)) (node (lf 3244369) (lf 140748494602276) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 13087408204) (lf 1099008067020619880) (lf 1335443)) (node (lf 1368227) (lf 92369177903128) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1062934733338279944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 972852292208689160) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 92919001391241) (lf 810737553727979550) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651620) (lf 8855211860285916020764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 184724396539976) (lf 1044920335634071572) (lf 184724396539976) (lf 184724396539976)) (node (lf 7986815033) (lf 108861583835156) (lf 7986815033) (lf 7986815033))) (node (node (lf 79724123619464) (lf 1008911876090257472) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8855401012569777553438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866572952) (lf 138005085192228) (lf 123159866572952) (lf 123159866572952)) (node (lf 3359007) (lf 2097200) (lf 3359007) (lf 3359007))) (node (node (lf 48929945346069) (lf 117659019640918) (lf 48929945346069) (lf 48929945346069)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 134153573195844) (lf 7047258181) (lf 7047258181)) (node (lf 3539291) (lf 140749836845104) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 774708756306296856) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7895990173451506008088) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 747682759690207244) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 7969885227341442498568) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 95668787241006) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 7896107269240841109532) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426915254343) (lf 134150821691414) (lf 65426915254343) (lf 65426915254343)) (node (lf 210014640652382) (lf 8560181044298291658772) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 29139004465171) (lf 117660831105100) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287270038) (lf 1008905283852566580) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2056395) (lf 1130533259983028262) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 135253084520516) (lf 3457325) (lf 3457325))) (node (node (lf 119307280507017) (lf 1008901983707070510) (lf 119307280507017) (lf 119307280507017)) (node (lf 516127) (lf 864790089602433076) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 1107994370387132486) (lf 1892455) (lf 1892455)) (node (lf 3244397) (lf 134155988697136) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617434119) (lf 1080953530968047640) (lf 2617434119) (lf 2617434119)) (node (lf 15503581351) (lf 8855337958876459368472) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 134150821609484) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722695729) (lf 108861046964236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321394720901) (lf 900814488306475052) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622125) (lf 1080956280149770270) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116066455) (lf 16846094424) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 17181098006) (lf 3227907) (lf 3227907))) (node (node (lf 6641530511650192507012) (lf 900803498022076440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 1080987067146436704) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 138004279394352) (lf 14967038111) (lf 14967038111)) (node (lf 3522881) (lf 130857453863016) (lf 3522881) (lf 3522881))) (node (node (lf 1286299) (lf 1080973871396290632) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 963875879145537600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 1153040264211398712) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 86871082819614) (lf 8560262136579375169606) (lf 1106053)) (node (lf 10551960982613777399822) (lf 6641539518842936737816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125357547602052) (lf 1130493675550572552) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080992018976014504) (lf 9127198728) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1188989885655097348) (lf 963856087936163868) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11611234443) (lf 900812294920405020) (lf 11611234443) (lf 11611234443)) (node (lf 16040845455) (lf 138005085011982) (lf 16040845455) (lf 16040845455)) (node (lf 16443654324) (lf 127552879132686) (lf 16443654324) (lf 16443654324))) (node (node (lf 96217938927759) (lf 864790088998453300) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363464596172608667668) (lf 864777994974527518) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973286937) (lf 1130511269615927332) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 16375922726) (lf 3244303) (lf 3244303))) (node (node (lf 14429659287) (lf 864777999537930270) (lf 14429659287) (lf 14429659287)) (node (lf 2056371) (lf 8265042159511796252716) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 140749837656120) (lf 1925351) (lf 1925351)) (node (lf 3424597) (lf 8707836070477622345764) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 123154966773827) (lf 1099009166800699500) (lf 872488965)) (node (lf 29140078338053) (lf 6420241640352802766872) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 134150821576712) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 7231952413996934955016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6198790635083801870468) (lf 878307491057238046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 8264925057125391384604) (lf 130303739125901) (lf 130303739125901)) (node (lf 712787) (lf 140747891441684) (lf 712787) (lf 712787)) (node (lf 206716105719864) (lf 130851816718356) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 9731932296) (lf 109956263641123) (lf 9731932296) (lf 9731932296)) (node (lf 12819308711) (lf 900814494748966956) (lf 12819308711) (lf 12819308711)) (node (lf 1827037) (lf 91269867372582) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847))) (node (node (lf 31337759285257) (lf 810742500590780460) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 140750642962500) (lf 6778560549) (lf 6778560549)) (node (lf 3440993) (lf 1071964470836232240) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 864774695634100248) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 7379508360984463310872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 828747552983023628) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194287) (lf 8560262102494514708488) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 11275624524) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1008892084881031196) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426780905495) (lf 16845668388) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720439936224313406) (lf 1153049057888632852) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3556974613) (lf 1008923970718318659) (lf 3556974613) (lf 3556974613)) (node (lf 1515577) (lf 963875884648546368) (lf 1515577) (lf 1515577)) (node (lf 15034196124) (lf 1107976778201088038) (lf 15034196124) (lf 15034196124)) (node (lf 3244337) (lf 129755660517446) (lf 3244337) (lf 3244337))) (node (node (lf 119309428007061) (lf 98965710798900) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564847) (lf 900818886621462580) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1044953871208480856) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 134156391399472) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 878288799225069596) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 8265105198911463276568) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 140747891376140) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 16375709708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6346382602072256233604) (lf 963864889196724268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862660497452) (lf 774706002426953758) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076770979996205891734) (lf 16846258284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 107763145932836) (lf 3416479) (lf 3416479))) (node (node (lf 810733704834072708) (lf 1080947483117223960) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 783720898263105580) (lf 516157) (lf 516157)) (node (lf 141302345490649) (lf 16375832624) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227973) (lf 16376496236) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 1008923973939626070) (lf 1286173) (lf 1286173)) (node (lf 140750441906360) (lf 8855401031261475225664) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 138005085782124) (lf 15503777959) (lf 15503777959)) (node (lf 3441021) (lf 1153052358839484472) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 107213927612460) (lf 1099005865715630150) (lf 1597573)) (node (lf 999903581552459926) (lf 7895918115857467949080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736542807803314182) (lf 828747552714588168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 118756383326216) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325703) (lf 1080953531236483100) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633859947400709554314) (lf 1080956280015552540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 738675560972320788) (lf 130856783528078) (lf 130856783528078)) (node (lf 974963) (lf 17181032462) (lf 974963) (lf 974963))) (node (node (lf 10671480971) (lf 1008905283517022260) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 900806791993557022) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 1130522264732368932) (lf 6510288921) (lf 6510288921)) (node (lf 3408153) (lf 13153894448) (lf 3408153) (lf 3408153))) (node (node (lf 10671546503) (lf 1008893187614048286) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 1080958476085723180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 972885282054144068) (lf 1990891) (lf 1990891)) (node (lf 3359063) (lf 7231952430489609371686) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 131954482741360) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 774702703892070424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528713) (lf 698136016963354636) (lf 4899528713) (lf 4899528713)) (node (lf 131957302050988) (lf 1153022668803866632) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 7379454317793767399558) (lf 107212987531294) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884109) (lf 8264952078723155656732) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973368901) (lf 747682760361295894) (lf 5973368901) (lf 5973368901)) (node (lf 2056435) (lf 882786895388868628) (lf 2056435) (lf 2056435))) (node (node (lf 5570224147) (lf 963880277192015939) (lf 5570224147) (lf 5570224147)) (node (lf 16577405079) (lf 900815594260594734) (lf 16577405079) (lf 16577405079)) (node (lf 1810587) (lf 1130511269750145062) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 135252279214136) (lf 3309861) (lf 3309861))) (node (node (lf 10330573011789929414664) (lf 963864887921655852) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058205) (lf 8855337970971087274030) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445)) (node (lf 3162467) (lf 1062958370958917680) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269666) (lf 8855247886883911794712) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128107668906183) (lf 1130512367516958732) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974385) (lf 8707908112678497615880) (lf 1974385) (lf 1974385))) (node (node (lf 42333143932933) (lf 123158389915744) (lf 42333143932933) (lf 42333143932933)) (node (lf 96218744414351) (lf 8855446047466539712540) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 2056240) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248813248) (lf 101165136543766) (lf 17248813248) (lf 17248813248))) (node (node (lf 3556941829) (lf 1080987068958376032) (lf 3556941829) (lf 3556941829)) (node (lf 4362543129) (lf 963880282695057480) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 138001057775664) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 17181491270) (lf 3359035) (lf 3359035))) (node (node (lf 972878684850667668) (lf 900825488254632000) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806208975238779568176) (lf 1080962874132234292) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 1130534362850115672) (lf 7986798663) (lf 7986798663)) (node (lf 3482023) (lf 8560172056890246201400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 783712101566103580) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 6346391615862070296604) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996997) (lf 738675560569667598) (lf 5167996997) (lf 5167996997)) (node (lf 132507124990184) (lf 1098968478427414540) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 774704907278172292) (lf 1080958476085649452) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482931) (lf 6641611579735509680158) (lf 1482931) (lf 1482931)) (node (lf 6510288983) (lf 2056436) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567))) (node (node (lf 17044108140551) (lf 783712106733486108) (lf 17044108140551) (lf 17044108140551)) (node (lf 11584834534455200006170) (lf 7084360466799689891884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668572) (lf 17181925424) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211591) (lf 17181818990) (lf 3211591) (lf 3211591))) (node (node (lf 10478020865789331144716) (lf 756690509505986584) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 680003) (lf 1080973869248512072) (lf 680003) (lf 680003)) (node (lf 13282160193960349040712) (lf 1130538762373087342) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359103) (lf 8707755023276515573828) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 107214464483380) (lf 1153049062452035672) (lf 1597575)) (node (lf 319523) (lf 783718704340123672) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 972862740790706184) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 16375676936) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454789) (lf 774708756708950046) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 7379472334386467536924) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583932489) (lf 882790749048438804) (lf 7583932489) (lf 7583932489)) (node (lf 16577880279) (lf 82473304375316) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 900825483422728227) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 963857187447865374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622395033) (lf 1130533259848810532) (lf 123709622395033) (lf 123709622395033)) (node (lf 3391773) (lf 15838576688) (lf 3391773) (lf 3391773))) (node (node (lf 7895918115861830975622) (lf 98967321968692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 7084360467899201519662) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 1062957274601717828) (lf 1990819) (lf 1990819)) (node (lf 3359067) (lf 8560172046994641551398) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 878288798956634136) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 6641611576436974796824) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973286981) (lf 10403020812) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 8707745983091911983112) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033287691) (lf 1008913529518686238) (lf 5033287691) (lf 5033287691)) (node (lf 1062952877763674252) (lf 7896071240443822080028) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 186922882973716) (lf 891797948437413910) (lf 186922882973716) (lf 186922882973716)) (node (lf 3113020) (lf 1098979474080727060) (lf 3113020) (lf 3113020))) (node (node (lf 14161207443) (lf 1080973869248479267) (lf 14161207443) (lf 14161207443)) (node (lf 16577454247) (lf 864790095776448564) (lf 16577454247) (lf 16577454247)) (node (lf 1826971) (lf 1130522264866586662) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 127556503011396) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832560971784) (lf 864786795630952494) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 8265105211006091182126) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845)) (node (lf 3228009) (lf 1062968266563715120) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764803079) (lf 1008895936929988632) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 8265006119719660945432) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502109321) (lf 1062934733606715404) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211049) (lf 1153051256106614792) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887797121270128132100) (lf 810742501865848876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071952929991475342) (lf 900812295054622750) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 16845930564) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 129752439291926) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657349) (lf 774702708455473176) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526441) (lf 123156577386572) (lf 12953526441) (lf 12953526441)) (node (lf 15101321431) (lf 138001997414448) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 16376332376) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 1080969473349779520) (lf 1269787) (lf 1269787)) (node (lf 1441187618913452080) (lf 900825483691229248) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 140751985139800) (lf 16577798375) (lf 16577798375)) (node (lf 3424633) (lf 1098987173078155320) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 7379409283991684235292) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315496973) (lf 1130511268139532302) (lf 7315496973) (lf 7315496973)) (node (lf 1990771) (lf 7969876222341210996748) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750407) (lf 900827139535339566) (lf 25840603750407) (lf 25840603750407)) (node (lf 1990835) (lf 8855220868584682405918) (lf 1990835) (lf 1990835)) (node (lf 6510288983) (lf 2097403) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 11140464678) (lf 3293449) (lf 3293449))) (node (node (lf 87421443301523) (lf 85771571265564) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 8264952087519248678956) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 1130512370469748792) (lf 876645) (lf 876645)) (node (lf 3293515) (lf 8781397866791225835556) (lf 3293515) (lf 3293515))) (node (node (lf 990878240020267148) (lf 7084252369413516525592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 1080987063388209228) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 140753998405750) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473791) (lf 8707836088069808390212) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155655) (lf 89620667826204) (lf 8781695121958818873412) (lf 155655)) (node (lf 52228882882575) (lf 756691609017630744) (lf 52228882882575) (lf 52228882882575)) (node (lf 109964384813188) (lf 10402988040) (lf 109964384813188) (lf 109964384813188)) (node (lf 8855486620552901755048) (lf 7305577260705321746440) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1188989884648439812) (lf 85767007789084) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936279962452104) (lf 783718704608559132) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040681615) (lf 1071941932995690510) (lf 16040681615) (lf 16040681615)) (node (lf 9224480056519836713138) (lf 9529851918) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87420906365063) (lf 1080959579020197934) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 794713) (lf 828752501791981604) (lf 794713) (lf 794713)) (node (lf 3244301) (lf 127554489745446) (lf 3244301) (lf 3244301))) (node (node (lf 118208171548823) (lf 774706006990356510) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 134152767889464) (lf 1990885) (lf 1990885)) (node (lf 3293521) (lf 1098979475154468900) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597587) (lf 117657408553027) (lf 1153051262549065832) (lf 1597587)) (node (lf 1400995) (lf 963862689435271192) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1130533257969762312) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1071931485487235080) (lf 7315497005) (lf 7315497005))) (node (node (lf 110511187435657) (lf 810734798842003486) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 7084333436405832597532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 184725470281800) (lf 1071941933398343700) (lf 184725470281800) (lf 184725470281800)) (node (lf 7986683961) (lf 118757188632596) (lf 7986683961) (lf 7986683961))) (node (node (lf 79724123619464) (lf 1008913531800387648) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 8855446048566051340318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 1107975678689460260) (lf 778323) (lf 778323)) (node (lf 3408159) (lf 107764488110136) (lf 3408159) (lf 3408159))) (node (node (lf 31337759301641) (lf 123156577779808) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 7379562416274619760686) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 138005085454404) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 972885277557686320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 783709901133471768) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8264925054926368129048) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 1130494775330652172) (lf 7047159881) (lf 7047159881)) (node (lf 132507192090799) (lf 8560181037701221892104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476787339) (lf 98967322124340) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060971) (lf 8265042150715703230492) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106488855) (lf 138005085077526) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652350) (lf 1098987170662236180) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1946329107) (lf 123158389325900) (lf 1946329107) (lf 1946329107)) (node (lf 1107986675349635222) (lf 1080962877890625588) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1663131) (lf 1071947981182058534) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 17181474884) (lf 3457327) (lf 3457327))) (node (node (lf 119309428007063) (lf 1080959577745129518) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581247) (lf 7896071253637961613364) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 1130538759688732742) (lf 7449944167) (lf 7449944167)) (node (lf 3309933) (lf 140753058463792) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764917767) (lf 1080971123154092056) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 963853888912982040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044945627757707400) (lf 138005084995596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194609) (lf 118756651761676) (lf 7584194609) (lf 7584194609))) (node (node (lf 95117487743109) (lf 900827139401121836) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688749) (lf 6641602572536254922782) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 15570526312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 8707908120375079010326) (lf 3260675) (lf 3260675))) (node (node (lf 702645114753925252) (lf 83572548010008) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973658265) (lf 6641611587432091074604) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826975) (lf 129752774836272) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 16376463464) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 117657408553036) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 1008911876090331200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 138005085749352) (lf 16040911015) (lf 16040911015)) (node (lf 3375485) (lf 1099005864776106040) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 107212988088350) (lf 1098997069622476870) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 7084261376612771282968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 747682759421771784) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 101164197019656) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432583) (lf 1008895937198424092) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 92369446338588) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528134) (lf 1107970730014720014) (lf 130856783528134) (lf 130856783528134)) (node (lf 134706416615604) (lf 129751902421006) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10671497359) (lf 900818892459933748) (lf 10671497359) (lf 10671497359)) (node (lf 101716973740197) (lf 7896071241543333707806) (lf 101716973740197) (lf 101716973740197)) (node (lf 729113) (lf 891802896575283236) (lf 729113) (lf 729113)) (node (lf 3162391) (lf 135251071254566) (lf 3162391) (lf 3162391))) (node (node (lf 10671546515) (lf 900806796556959774) (lf 10671546515) (lf 10671546515)) (node (lf 1400987) (lf 8855337969871575646252) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 140754334187576) (lf 1990887) (lf 1990887)) (node (lf 3473749) (lf 8707908128071660404772) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 123158389719136) (lf 140753999134838) (lf 1409359877)) (node (lf 55528894341157) (lf 6641602569237720039448) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 138005084962824) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302051044) (lf 7969822176946659196936) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379382255801213173892) (lf 900806791725080606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 7379508363183486566428) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 10403102742) (lf 14430134419) (lf 14430134419)) (node (lf 206716105588792) (lf 16375775252) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 1204243) (lf 109962102145096) (lf 1204243) (lf 1204243)) (node (lf 16577454265) (lf 94569274900524) (lf 16577454265) (lf 16577454265)) (node (lf 1810643) (lf 137999849750566) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 129754720993336) (lf 3178789) (lf 3178789))) (node (node (lf 48929945329673) (lf 864785696119324716) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 8855301942174068244526) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 140754334285892) (lf 15906709733) (lf 15906709733)) (node (lf 3490145) (lf 134153572483120) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 864780748853870616) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 810731500911099928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 1130504670935449612) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 8707836055084459556872) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 13087604812) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810447) (lf 1080949679992700956) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038939215151174) (lf 11141341222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419248833) (lf 1099008061383475220) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 29139004465157) (lf 1008923977362178134) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 1008911880922333248) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1130538757541249062) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 130855172161606) (lf 3309873) (lf 3309873))) (node (node (lf 119309428007049) (lf 963869285968166964) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564831) (lf 8265042163909842763828) (lf 1564831) (lf 1564831)) (node (lf 7986864231) (lf 1130531064315183192) (lf 7986864231) (lf 7986864231)) (node (lf 3309935) (lf 1108016358136594480) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208302727) (lf 92369916755996) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 8855401009271242670104) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328511995280900106) (lf 698140415144149006) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 141303419363565) (lf 135249326424076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 702640716170477700) (lf 1008900885470511148) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369155863667154990) (lf 7895981169550786134046) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076798002144061472918) (lf 15973179502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))) (node (node (lf 810733705035423876) (lf 711654512695427100) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 141302345474265) (lf 16846323760) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293509) (lf 135255768875116) (lf 3293509) (lf 3293509))) (node (node (lf 1279038238836817932) (lf 1080981567977685078) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 134156391768174) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473789) (lf 1108019661100728376) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138823) (lf 95668451541038) (lf 1153049061244076102) (lf 1138823)) (node (lf 999903581552459918) (lf 8264852997332330070040) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821732469624815622) (lf 882790748243132424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370119) (lf 1080949679992627228) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 130856783495310) (lf 1130493676355878932) (lf 130856783495310) (lf 130856783495310)) (node (lf 974951) (lf 7231952417295469838350) (lf 974951) (lf 974951))) (node (node (lf 11745222795) (lf 1008905279020490804) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 1044925283906158628) (lf 123709622509769) (lf 123709622509769)) (node (lf 3424537) (lf 13288128560) (lf 3424537) (lf 3424537))) (node (node (lf 118208171532423) (lf 1080950781652107294) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1130522266879852612) (lf 1925315) (lf 1925315)) (node (lf 3408215) (lf 1098979475288686630) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 734172511369134104) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 7895981166252251250712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 698139315498287116) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233580) (lf 7305793433487435923464) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7379454317793767399556) (lf 963857187447791646) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846771849111306380) (lf 8855247889082935050268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5973254165) (lf 85222217875478) (lf 5973254165) (lf 5973254165)) (node (lf 2056427) (lf 891794094777827348) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 963880284506996808) (lf 10134659219) (lf 10134659219)) (node (lf 12013854871) (lf 95668786528302) (lf 12013854871) (lf 12013854871)) (node (lf 1827027) (lf 891803996086911014) (lf 1827027) (lf 1827027)) (node (lf 3326245) (lf 17181376568) (lf 3326245) (lf 3326245))) (node (node (lf 10330573028832560988180) (lf 1008900884195442732) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 963865983540887598) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413)) (node (lf 3309923) (lf 1071965570347876400) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006706695) (lf 83567984271384) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 7379562404179991855128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 972862741059141644) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856946281) (lf 1099005861554880520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217674757) (lf 131952670957680) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403384938639) (lf 774711505488019486) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 12349300792) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303352131776) (lf 108861718052886) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86321931657363) (lf 702645114417414168) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 1008916278968844360) (lf 12953526453) (lf 12953526453)) (node (lf 778327) (lf 107762541953072) (lf 778327) (lf 778327)) (node (lf 3391803) (lf 127557845188696) (lf 3391803) (lf 3391803))) (node (node (lf 7969822186296669536392) (lf 105562780565568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 138005085618264) (lf 7986798631) (lf 7986798631)) (node (lf 3252619) (lf 8781532985775163473976) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 6420178592157042720796) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167996941) (lf 747682759824424974) (lf 5167996941) (lf 5167996941)) (node (lf 140753663541484) (lf 972854491231944716) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 774704907479523460) (lf 864786796906020910) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 5973401673) (lf 16510050422) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 16375906340) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 810733704497758236) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 140752589668568) (lf 882806692436803640) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227975) (lf 16510779510) (lf 3227975) (lf 3227975))) (node (node (lf 103914386137229) (lf 6346382606463792283672) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 138005220065398) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 1098987173883461700) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 105564056191040) (lf 1099008065946878040) (lf 1204363)) (node (lf 352291) (lf 810740302104395800) (lf 352291) (lf 352291)) (node (lf 127008023060679) (lf 1130522262853320712) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194667) (lf 135249057988616) (lf 7584194667) (lf 7584194667))) (node (node (lf 110510650499205) (lf 774706001822973982) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 774704902915325980) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096333) (lf 1130511268542185492) (lf 7584096333) (lf 7584096333)) (node (lf 16577781975) (lf 90169885884436) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745353871) (lf 900825483422752832) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 1008893184392658974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 1071946881670430756) (lf 123159866687688) (lf 123159866687688)) (node (lf 3440925) (lf 15972810800) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 105564391735360) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 7379508373079091216430) (lf 532541) (lf 532541)) (node (lf 8929278100447367282850) (lf 1130533261996294212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391835) (lf 8781541983078813581350) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 92369916723224) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 7084333434206809341976) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 16845471756) (lf 7047028805) (lf 7047028805)) (node (lf 7449960495) (lf 1098986070345285640) (lf 7449960495) (lf 7449960495))) (node (node (lf 80396297311661228071944203) (lf 1080950779504255006) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 8265006121918684200988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 186922480205844) (lf 972862741730230294) (lf 186922480205844) (lf 186922480205844)) (node (lf 25502253116) (lf 7305793440084505690132) (lf 25502253116) (lf 25502253116))) (node (node (lf 14161436819) (lf 1080973872671359048) (lf 14161436819) (lf 14161436819)) (node (lf 16577257623) (lf 900818892795478068) (lf 16577257623) (lf 16577257623)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 3309863) (lf 129755526299716) (lf 3309863) (lf 3309863))) (node (node (lf 84122774184073) (lf 900815592649981998) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3309929) (lf 134154914824240) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543626759) (lf 1008889885857701912) (lf 1543626759) (lf 1543626759)) (node (lf 127005338443943) (lf 8855301930079440338968) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595131529) (lf 1130533258238197772) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913457) (lf 90169349013516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321394720907) (lf 810742495423397932) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 92369580556318) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 13288824902) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 130851950936086) (lf 3187075) (lf 3187075))) (node (node (lf 99516339658901) (lf 783709907710230552) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 131952670539852) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 118757658394672) (lf 1843423) (lf 1843423)) (node (lf 3408193) (lf 135254426697816) (lf 3408193) (lf 3408193))) (node (node (lf 237595) (lf 109960827076680) (lf 237595) (lf 237595)) (node (lf 141300197744825) (lf 7896107289032050409536) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863)) (node (lf 3449251) (lf 1153030368606601272) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 864776894858919964) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 711654508132024348) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 891797947900542990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 8707836057283482812428) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215997189164187654) (lf 95668450983982) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308920467) (lf 7084360459103108497438) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 747687708499165220) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217))) (node (node (lf 10268893331) (lf 963856091828633628) (lf 10268893331) (lf 10268893331)) (node (lf 2056381) (lf 8855247897879028072492) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 972878684984377400) (lf 876647) (lf 876647)) (node (lf 3457357) (lf 1153012775078117412) (lf 3457357) (lf 3457357))) (node (node (lf 990895282651873428) (lf 7379400274593406222360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 698134917183275016) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 76974940848136) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506559) (lf 8781623064364780814404) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548871) (lf 85771571191836) (lf 9076843027138708570180) (lf 548871)) (node (lf 10551960965571011592206) (lf 6346391613663047041048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 16845438984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 8559955857719852957704) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9740205143286557491204) (lf 107212853313564) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 810740302372831260) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 1130534357884059662) (lf 14966907023) (lf 14966907023)) (node (lf 16443654372) (lf 107761669537806) (lf 16443654372) (lf 16443654372))) (node (node (lf 96216999387271) (lf 1080971124630487086) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363464596172608782372) (lf 8855247890182446678046) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6510288921) (lf 1130504672546062372) (lf 6510288921) (lf 6510288921)) (node (lf 3162383) (lf 129753513033766) (lf 3162383) (lf 3162383))) (node (node (lf 10268893319) (lf 783713206245113886) (lf 10268893319) (lf 10268893319)) (node (lf 1466539) (lf 8855301941074556616748) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 138005085356088) (lf 1876163) (lf 1876163)) (node (lf 3375445) (lf 7969876235535350530084) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 117660831580246) (lf 1108019664321953896) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1008898685709058072) (lf 1466531) (lf 1466531)) (node (lf 4899528773) (lf 1071941932593037320) (lf 4899528773) (lf 4899528773)) (node (lf 110016382146554406048989228) (lf 134149545787400) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110512261177481) (lf 864780749256523806) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 7379481341585722294300) (lf 95119232770189) (lf 95119232770189)) (node (lf 184725470445640) (lf 134150821675028) (lf 184725470445640) (lf 184725470445640)) (node (lf 7047159865) (lf 127553281785876) (lf 7047159865) (lf 7047159865))) (node (node (lf 9731948684) (lf 1080969474624847936) (lf 9731948684) (lf 9731948684)) (node (lf 12416606375) (lf 783720904437121068) (lf 12416606375) (lf 12416606375)) (node (lf 680011) (lf 1130538757407031332) (lf 680011) (lf 680011)) (node (lf 3440927) (lf 108863999754296) (lf 3440927) (lf 3440927))) (node (node (lf 48929945346057) (lf 131952670802032) (lf 48929945346057) (lf 48929945346057)) (node (lf 499757) (lf 864786791067549742) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 1107993270875504708) (lf 7315693637) (lf 7315693637)) (node (lf 3375457) (lf 1044942872669356080) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 783715955561054232) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 8855220865286147522584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286921) (lf 85221546786828) (lf 5973286921) (lf 5973286921)) (node (lf 16175194343) (lf 8707754990291166740488) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 105564391891008) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 8855337961075482624028) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254295) (lf 1107970730551590934) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640521278) (lf 1098997066267033620) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 29139004497941) (lf 131948912148547) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287171734) (lf 900825489865244736) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956932425629850) (lf 134151559929894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178801) (lf 118760544075846) (lf 3178801) (lf 3178801))) (node (node (lf 101715094446217) (lf 864790094165835828) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 140750777180230) (lf 7986815079) (lf 7986815079)) (node (lf 3162479) (lf 134156257165360) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4765048839) (lf 734173611149213724) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 1008889885857775640) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874296258696) (lf 1107970729880502284) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584161841) (lf 127552744914956) (lf 7584161841) (lf 7584161841))) (node (node (lf 95118293082253) (lf 94568939356204) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 7084324430306089467934) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191327264458147414166) (lf 16846225512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 1153049058022850582) (lf 3293443) (lf 3293443))) (node (node (lf 810733705035423890) (lf 963853892805378072) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 106115288604825) (lf 7084333445201925619756) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 138004547862576) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 135255500439656) (lf 3178821) (lf 3178821))) (node (node (lf 1269907) (lf 123154966773836) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 1080969471202000960) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959)) (node (lf 3391869) (lf 1153049060304551992) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 11275624592) (lf 1153040265150922822) (lf 1204357)) (node (lf 855771350710796430) (lf 7379409281792660979736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504451858498) (lf 1130494775062216712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449960523) (lf 107761266884616) (lf 7449960523) (lf 7449960523))) (node (node (lf 92918464454791) (lf 1008892084880957468) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452171) (lf 963862689703706652) (lf 11745452171) (lf 11745452171)) (node (lf 122059348295822) (lf 698140415546802196) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443539636) (lf 130851414065166) (lf 16443539636) (lf 16443539636))) (node (node (lf 11745239183) (lf 107214463926324) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 8265006123018195828766) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 1130512369127571492) (lf 6510288969) (lf 6510288969)) (node (lf 3211543) (lf 17181229094) (lf 3211543) (lf 3211543))) (node (node (lf 118208171532435) (lf 86871082893342) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 963864884029259820) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 891820488761327684) (lf 1892547) (lf 1892547)) (node (lf 3490133) (lf 8781695104366632828964) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 131952335257712) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 7084324427007554584600) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286983) (lf 1107970729612066824) (lf 5973286983) (lf 5973286983)) (node (lf 1080994218402152620) (lf 8560117987306438590472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454313395251101828) (lf 900827138461597726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 810733699934355484) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 16845553686) (lf 16309182611) (lf 16309182611)) (node (lf 1693418338057388088) (lf 135249863294996) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1543675923) (lf 109956263641155) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 1008900885806055468) (lf 12416508055) (lf 12416508055)) (node (lf 1810635) (lf 1130504672680280102) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 130854232637496) (lf 3195173) (lf 3195173))) (node (node (lf 48932092846101) (lf 900814493138354220) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 900815588086579246) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 972886381565771846) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 140750642249776) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 864774695835664408) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7896017195049270280216) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 882790748511567884) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 1098997065461727240) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143932939) (lf 123156577386531) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 8265105201110486532124) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 16845684774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248944352) (lf 140753864130580) (lf 17248944352) (lf 17248944352))) (node (node (lf 1946329093) (lf 1080981571400237142) (lf 1946329093) (lf 1946329093)) (node (lf 4362543157) (lf 1080969474960392256) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 140748629696550) (lf 6510338135) (lf 6510338135)) (node (lf 3391797) (lf 16376184902) (lf 3391797) (lf 3391797))) (node (node (lf 828746454143238280) (lf 1008905282241953844) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 963869282075770932) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1130533263338471512) (lf 7449927751) (lf 7449927751)) (node (lf 3342703) (lf 17181868080) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13355786375) (lf 774708756574732316) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 8855446045267516456984) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 10403037198) (lf 1925323) (lf 1925323)) (node (lf 141303419363561) (lf 17181016076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 774698310208405636) (lf 1008913530458210348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 16846274670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 118758262374436) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 92369446895644) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 8264925065921484406828) (lf 516147) (lf 516147)) (node (lf 1153045214564942040) (lf 138005219033136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342661) (lf 17181802604) (lf 3342661) (lf 3342661))) (node (node (lf 1279055281468424212) (lf 1080987065535823968) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 581699) (lf 963880277192048712) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 138005085798510) (lf 1908841) (lf 1908841)) (node (lf 3506557) (lf 140753864425528) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 107214061830190) (lf 8707908156658962727000) (lf 1204359)) (node (lf 8191210140077751713934) (lf 8855148807692109463576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430052551) (lf 1130511267736879112) (lf 14430052551) (lf 14430052551)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111943) (lf 1080971123422527516) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131685) (lf 6641602571436743295004) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770662473870) (lf 747682760227078164) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974935) (lf 1098979473678073870) (lf 974935) (lf 974935))) (node (node (lf 96217938911367) (lf 1008913530995081268) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 8265042151815214858270) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 1130531060825522212) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490073) (lf 14496235568) (lf 3490073) (lf 3490073))) (node (node (lf 14429708439) (lf 94569275457580) (lf 14429708439) (lf 14429708439)) (node (lf 4362575925) (lf 8855401020266358947884) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 1044942876092203076) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 1153022670817132582) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 702645109250031640) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 8264916047727113371672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 1130484879725854732) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302001836) (lf 7969876220142187741192) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1138699) (lf 963877533244899358) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 7379562406379015110684) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 186922882973764) (lf 882790749182656534) (lf 186922882973764) (lf 186922882973764)) (node (lf 3113068) (lf 1044916484390125588) (lf 3113068) (lf 3113068))) (node (node (lf 12013707411) (lf 1008916274136809539) (lf 12013707411) (lf 12013707411)) (node (lf 16577355943) (lf 963865989043896366) (lf 16577355943) (lf 16577355943)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407))) (node (node (lf 84628054252196339615170568) (lf 1080958478233501740) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 1008901980485681198) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933)) (node (lf 3178857) (lf 134153706717232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543577607) (lf 107212584878104) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368157466630) (lf 864774696439644184) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147913) (lf 1044920335097200652) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211053) (lf 9076842994153359736840) (lf 7584211053) (lf 7584211053))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 810740302507048990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 16845832248) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303352131776) (lf 118757322850326) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99516071190675) (lf 711652313672171544) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 1080973873006903368) (lf 12416622761) (lf 12416622761)) (node (lf 6376054815) (lf 138001863180336) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 129756868477016) (lf 3506491) (lf 3506491))) (node (node (lf 972878684850667656) (lf 963875883037933632) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047702576) (lf 8855401024664405458996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 1108004265991782488) (lf 6912794663) (lf 6912794663)) (node (lf 3375481) (lf 1098986073566511160) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 6641539521041959993372) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315497029) (lf 85221681004558) (lf 7315497029) (lf 7315497029)) (node (lf 140753663541480) (lf 134149814222860) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 864786790463569966) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 7379481342685233922078) (lf 16308936883) (lf 16308936883)) (node (lf 729175) (lf 16846340214) (lf 729175) (lf 729175)) (node (lf 3211529) (lf 135250937036836) (lf 3211529) (lf 3211529))) (node (node (lf 47830836371463) (lf 864776900026302492) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 810742496027377708) (lf 1548467) (lf 1548467)) (node (lf 140752589652184) (lf 1130511270958104632) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293511) (lf 2097396) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 6420169582758764707864) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1008923970718318668) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 17181868187) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408255) (lf 1153030369411907652) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335435) (lf 109960827043907) (lf 1108019663248212056) (lf 1335435)) (node (lf 417827) (lf 864783497632940056) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 1044920334828765192) (lf 15503909063) (lf 15503909063)) (node (lf 7584194637) (lf 17180983304) (lf 7584194637) (lf 7584194637))) (node (node (lf 92919001325701) (lf 878296495940796446) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416781) (lf 7895981168451274506268) (lf 59926672416781) (lf 59926672416781)) (node (lf 7584096329) (lf 891797948303196180) (lf 7584096329) (lf 7584096329)) (node (lf 135805928259798) (lf 9932505108) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6420178585566483398790) (lf 900827140743299136) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 1080950779504328734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 1130534359360454692) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490077) (lf 1998896) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 109962438246472) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 810743595539005486) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1071964473856475204) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 882806686598234160) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 107213659242520) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 7379481339386699038744) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899512329) (lf 738675560435449868) (lf 4899512329) (lf 4899512329)) (node (lf 7449927727) (lf 9076680864566774104072) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 94569275613228) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 8855301932278463594524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 186922882859028) (lf 1044920335768289302) (lf 186922882859028) (lf 186922882859028)) (node (lf 25502253116) (lf 8560172037099036901396) (lf 25502253116) (lf 25502253116))) (node (node (lf 7748434236364146507923) (lf 1080973869248479299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 98967321411636) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 3326247) (lf 130855037943876) (lf 3326247) (lf 3326247))) (node (node (lf 119307280507029) (lf 95667175915566) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 8855446057362144362542) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 134153707413574) (lf 15369543845) (lf 15369543845)) (node (lf 3342697) (lf 140751984590896) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617368583) (lf 1008913529116033048) (lf 2617368583) (lf 2617368583)) (node (lf 11342766215) (lf 900803493458673688) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906121) (lf 1071941932861472780) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584210993) (lf 9395634188) (lf 7584210993) (lf 7584210993))) (node (node (lf 95117487743115) (lf 864785697394393132) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 963862689837924382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 16845946950) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 16375791638) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190661) (lf 810731505474502680) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416524441) (lf 1008923975550238806) (lf 12416524441) (lf 12416524441)) (node (lf 15101321375) (lf 138003205521456) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 17181638744) (lf 3440961) (lf 3440961))) (node (node (lf 253979) (lf 963880281084444744) (lf 253979) (lf 253979)) (node (lf 141300197728441) (lf 8265042170506912530496) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831)) (node (lf 3539321) (lf 8560262128882793775160) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 900809546141335580) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 7895918118056491204636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 972862741193359374) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662547) (lf 1099008060846604300) (lf 16443662547) (lf 16443662547))) (node (node (lf 87420906365067) (lf 107214061273134) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 1130494776941264932) (lf 5973401673) (lf 5973401673)) (node (lf 3457291) (lf 107763280150566) (lf 3457291) (lf 3457291))) (node (node (lf 118207768879251) (lf 1008892088102420508) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 7379562415175108132908) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 1130522266074546232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178833) (lf 972867685371478052) (lf 3178833) (lf 3178833))) (node (node (lf 990895282651873420) (lf 702645109854011416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5167980613) (lf 1130480481410842632) (lf 5167980613) (lf 5167980613)) (node (lf 132506789159081) (lf 81372987424776) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539327) (lf 1098997069488259140) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p36004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177422791b78b62181a8dac3170d19469e00e80f28117086c02c91a681130224000808aa367113c30051b1819604aa8d1c3f5234546be2eb911aa35b464431651ab821e04a2892c48902511da68928768a35307d40b551a78baa095a8d1c04f2345469610d85d704ad468e22c8408a25b086c0d2912d011146861638254a33f1bf48cec7590ef2407a883d1070e7d466e3d2873ca333164c3285197a1f21eda8cac2c904a9464e31791918b261a1a883c7590ef2104a276c3f708a2441a275c4eb0a6a13b28c7c523082e147a8c6c5bb221141461fa90508997174c2658414a3171ef48c4c0870df71e9437d51878386461603580b0868f179c0378422868b0d141bf8346a30700fc0909154a30316bc30350e5843243923e5c21b0f951c2e3ea870aa2ff16642c6917d89b6108a8bdc00b03351f2e2e5806304ad1c463e58710a2f309e4192c45f01650c861928377064145de2b0841709c945d62ad8570a2e715742b95171873a0e9c5b9516f807e02ac00a80eea2db45b475081ad1e5145b60d581b11d49436e1108049048d1a3e1dd855321b51a2e09a81628c6f1a3c2c2868a8c6718dc2c18632a2d71fb43a1c7d30e85031e24a848d018e047a8b4c5bf0499459e0898026a2cb0f2c19f51638b36009a8b0c1350335457e2c0915d8b0619428adc539091d1efe3ac87be8dbb1b743db4233843200d41508232a2b304d40b45157817e047a8aac0bf01dd454e33e868ca1830fd48605151878e42ba2bbc52b0aed453e2ae85710aef14bc246440b87ea102a109c565042515d62bb852b0ae945362a490e8a2970fd42dd840a842b0f3c10a51498666139a0ffc1e303fd451e1e38650a28b157c2b85143817e03b28a0c1e903c603b289fc2250516009a88dc05b223544f681e836702c544ee1e383e08ee3042409446dd8dba1dc4209501f8bae104e1f7841288070fd42014fed9fda1a9c80f51398a76123a89bc3ef00ce105289ac3f5008a102a899c2f30725435e0e190d6a2630dec1c682b4a25f088c2f2859ca25b095c895d04f0de9135609d84d5096144a62ae848ea24f0214397c72f224b1f8c37b474b8faa1d2a891c5f304aa448682787b68f0b1e943c2511f8fc21d1a88ed0f90efd446e1f78413010a44663b887e10de91fce3f987f50f0d445e22484311831445614482d6a227361c1828ca8a2230544654510f80d2123a886c4b722171fac3c5c7dd0f1544261fa845b220f011420451058b3a1acc3408546a20716d4336862ca203116430050ff8bb2180a3f3c3b907a51bae3f386eb0f5215a287ec39b07a943ee3f587db8d5a1bb637687da88030fb4200440f87de103a87cc7e10ee143de10c8232a1eb01ac05650f380d201bc24750f189de1482877c3a30d7143b62ec8600a1cf1acc87350eb87da168c21e84008e0b1c1439850e98aba15c2873c67f0a8d439618285a5007208d2871c289018a047a07ac13502c903c6078800d01e9414e1e69052a1b7436c2b450c78772431a870c6970d85437e1d390dd8c4a1af286dc3d721b31eb43d7876087d70794109416d89a24284393416782ce003c0b643e98442010c2de831504e6092a05ac3eb06ea0fa2059c0b5001602ca86bc06b01651b8602784048dbf002437086dea1ab1b24869d0410f4d1c563ee8714a1a316c420150cf8b4a08ca866c4d90845432e17d8392a1930bcc1a050c7873a0f5a862c3f50442014401350c38b6e100a860c5b70815321e14482b48f8f1f843e34c85990e32142a350bfa1761ee285ec5bf00a2101a3b6c7a50ed942ee3f1872ea17304dc1c94735826a013418c81688dd31ba439a40c983d20322859c23b004d1c8e8598722a16f18e416e46f18a921bc285ac11d05b942ce3fa87a6a163164c34450af85120b72856c36720fd08562b281e5023a0852855c3af07cd1c163ea8704a13f078c84f47c38faa1f0a854c67d0d0d429e3f18768800f001c00085a70c4e10043e187d50ed5429638d87a8a14741243d447938f261fd43f247998f5e1e62850c6ed0f2d427e1d781fea13b1db43d28732a1370eb483a50998ed21f8c3dc5097877a0f045d2509587461aea849c6110c5d42463a887dd0fd5423e14482d8a11b176c300460b8b5e1a242c686008c1318242c0860aa1173cc47ad86a71ec90c1e1778306a1130f6c3f747d18196186c83a46ef8dde1f42843c3a520c5421682087e4a1071fdc840d04920f941fe1d683e0a0fb0e8435d507b86ce0f8283cc36320750b861a4838705c141de1128227072541d614482baa0e741741ea50718eba1c6e3f4871aa0df41741e9506d84720ec415a474f8fd21d3a835c3f907f6151a834c4f720cf12ac25d50658c420a92831c6210d794186179905f85120ec41c941ef83ba07ba82ed0490eb9416e1a9834f149541661d9815d03f9415e0ff81fb076605a282ac35f03ad414e0f28183042541462dd8408a09f1f8439b43d98e3e0f623b1c7ff07a61bce37987628f671b743d9857e8e8b1f4c3a2504d826a009a825c1e5042941263f487e6a08f1d6c822c7f50e45410e3fe87298f5e1ca2820c7f50fe540fe1bb8340a07b0d8481dc3ab07c140e61d882b6a06f0f5c38fc7f30fea1d6a378c3b503fd0f6e378871e83fb078c0fe43d987b60dac1ec503583ba0e6c0f7503381520762818c619071a151a817c46f0919) (ReplayFast.packedGroup 6 0x43c132526d8b9210c420990f90f6e49b22bdc1350af64582952c2d5206149369269228a5270d741f042ab8556185494943e3878a0f8a951c03708f2479625287810efe429c87c91e4a543018419d82cb23a94a7e179831aa53b17a413242918522167229ac5350a7a124a94dc13f004d4a6629d8545091d4a5e2068490a52b162c316529381820a4a948d22908f24a1a947d28124894a362ec85ad0cd6180a945c47721d54a268759287a4ba1292942c5ad0c0515be915856e87cb0f1c1f246818d02488a941c51309f6259a890d2090cce448290dc4130cb6486a940c7b724ff43e480f527d807e049a914c037245149b693685f2a4f728845a9817515b549e613880b08dc71b8c07e52778c96124293ac5370ae549ce2ed8606a4e30ebc0fe526f8792083a936c59f081149ae2499269818603b2933c2f5027d49963378600a4c709c403680aea4c30be409f4eeb9dda109c77546e38e161b8a92fc5370ae149763c1876aa4b702e436f5259808a1012920c04500de490292bc06f0fc54956022924aa4a73434687854685c30f2c170525188f210028f2d1e50801493e2d6866b0c09493684c9244a2434484922524b8b621022924c4710925482602f9208a48f172c12a52458b4617ca921c5e3084549062118581081148fe2e48667082644742534f8f8cce197c7c7523da3364692914c47921d5487603091028e7f1cfc80f52018b6e10227c6c6670cca3e328ffc5350a7a123a891c0dd004d440e80f85d7058e1cfa880c6cd016943862af904aa19f15240fd473f8ef21cfc12a50658cde182282bd0e90aba48c2818c5e504c91fd60cd83cd0aca412a3f4c5eb08451f8e2ee84228fc343a42ae92288fbb078c82b47d58b96448a3e9c5a124011ed60f2921c8f5f184488147ad8d6a40c23d2c3a720c91e8e02a92088f4319648ff479f80b24682265c06709951e7610c90ce8f37155487047658b624402105c1df041508c610c8230846f086411b422f843208ba11ac219046907c60ee81f083e707740f941ed83ba07b2106c1df041908260ef8208840f077c10342518436094220ac3ef0829095610d825484a7086c129472b8eca1caa390c7650e411bfe3d786fe8f1f1ebc3d647598f5e1e3a38bc7af0e2d1bf63ac86fc88db1e9423646e78f4a1b9a3bbc7a50eed02f63e980bc8efb1f4c3be47518fba1d42372c7e90dc90dce3f483728eab1fd43aa47838faa1e0a381c7e30e051b6e3f086da8aff1ed42bf45298f4614a23bdc79f0a511d563cd85288dff1e8429446e58f3a14a2236c77b08d90dce3aa8372817b1bfc05e40098dca0022371c6e300111b6e36d80088dcf1b9c00451938b6a464a19dc061067548ee2a49144a2ff01e48bf5179839a45e28d2c067234945a61109168846716a411944d587f6135280fc067203d1b861fa86e0a0ff0f1c83f50c387ea430a868c3f521a11bc60f186f0827f079c09f46858d661a12149c22505250996111826483f3078c0fc41fb83c607ea100c1e304010936110824c84970884125424984420922202c3f50809186635a861888470fdc21144b187f612c2123c221048d08460f28210842f079410b420f83ca083a91cc3a90d751f062f387c0a17b0fd485e5237870e0e041a05235804e163c132523382f6009a2bdc0ff004d0afe2bd864085730ae41bc82bea46314bc249522f8b7613b2916c64b0ce51d5e29483730eae1e821a3c45507ee13641a3522b8a5648a6297848ea44f16dc2035061879641823abc7af0ead489617f81688e7f1d6439f4327864e0e4a911c5e10d3d448e10d82c90cba448a910d1210be5487e022845b230d40be308902ea20f172488346dd8b921b7290ec3cd041d486e8cb85f2a43314f4277521789b614823c4c7e90f11485609c8546a427086c167825484af086c12b52118b6a42a2907c5c90825483601681ad010d482e08a8026a32b086c8ca4797899a14a43cb87dd0f3d48262e591a0a40f168c2e2865d0be51cde3f087370f9546d633e85bb23694816308862c8f7f1bf43df85f2a4071efc37e52018cc617ca8fcc1c723f146f6895808089c313848de517d80f245f2243c4870a8d1f061fb807909c6108a24ac7e30f811246248853709291c1e3f087068f931f543e451ff853e169c23e91c8a3fb447c17551f78bae019c10d82c923ed47ee0e491f9808202c28fbc60d04aa1f3e320873f0eb21f3a8d1c5b1234547d605b80fca3e7137429051f1853e11f406d51ef821e02ca3a9c7f50ea60dca8f6c19d0a4146ce2ee91b2a3d7086c1638089225609428d0c21b234115be2ae856ea3d319f434f51e78b5a18443358630a3cb15e420951e38dfa1d643bc841187de10428f0c1c923bf0104056519d80ce46748d251dd837a02c28edc041015546768ce873ea3b30eb415a440987ea10228ebc41323ab03f43858774a3a714f429b84e4a23f447c39b51d18bae019c88351cf86f20b5a8e6c3c5067e0ddc1f051cb8bbe09c422e91b68e1b1f84386440787ea012c203519fa33e021a8e4c60d0c4d471e18b81668427084c8ab51c5825e05e28bec5dd07ee114c8be51c38b1e164401351c186520e4a265c3ef099646948cdd19b0eed46fe1fb85ad0096113c20351b38b6246ca8dec4df0a8d43361fb85db08a6433219dc5cf08250cde19b833b072546ee2bc911aa373)) (q (ReplayFast.packedGroup 6 0xa7461f8221218a009c62783f718a2019c21587d491b3079c0f488d911ae009aa43c29d187d52160ba8206a68317ac03d9340a907035c0f842418bfe09fc11080270482167230bc6b50c2e151aa40c22504460b5a0cac18f032a009aa3fc55103ba1b92a3ec28f05b951ee1e68563032e0faaa3cc58d0b021a32a3bc3cd0306083aa3ac563030a0842a39c563030a0faaa38c3cd0326083aa37c53d0a6e13a2a36c20b0e471c8c2b4546ba08241141e1942d041618e407b8496a433158490c8496a8d3096416d54678212108424854658b02162c31a8672a8c7032c07b8126a8c3023c094545f895613e425d54238786508a848d09106155176051812aa8b701d4277545984b609eaa2bc35f04be09ea16fc52708e612e216dc2df07020b6aa14c3b328515156087864b05b9514e12c8344a8a31a441a0544f84b2513691b82d8a897145c8a654498b660932a23c6c727360d3c35654458d2e1342a21c7952883412491c543f8a924162a1ec6cd0ae950ee1e382d8a8730554a1bc4ad027d41ee1e3907aa86b0104057543385ca0a1c31180d7054950c6a0b87eaa85f18eca16c3c30ab21b22a15c471019150a60ae81f8a0f30f1c83c50dd874a4e4439087f121b942c68588630a33316348cc54278d2e509687d9238a847410c10650b781ee42daa10c54922e5507e86e908903e5507612c82d8a8370a1c17282a4a833192c087849289a312ac27b84d0a82f1e2c25d53f988e24fe2a0ac26122c9504e373857ea82318ac314859ca81f0ef49eec55527b9503634b940b877a1b1a949c3c5252550261449407821e0b5aa02c35b07c1500e11c82f506354f5e1da80e703f205540ad808d014644fc9eb47f3895613dc34b84bb0fe61b1a9c4c55707861a5c9c49238a7f703949fd540184720c6a9ffc5df0c014ff631d86c8a7f7037c01353f9820603229fbc23904f54fd6179831ea7e71b442ba53f18eaa1e2c23984b6a7c71a449f153ef8dfe1fba9f6d06f0d754fae348816f06894e1e35693870d754fa682e86bca7cf152437881fd008e03840aa8026a7a70e8c9e953e58a9207f29edc3b527b54f8e0c584e8a7c3192c16c53df8e421e423efc6f30fbd4f7634b86c6a7b715249c053d781ce4f5a9ecc7e521294f5e0fc82bb056a056c9eac5b904954f4e184875127a31fac35d53cf87524f3630d86bca79708e418e53c9875a4e5a9e3d09515594f1620f859ca787039c0fc53c18a5a43a29dfc51721d14dde2c29376a77315249dc53bda0921ada9ddc3170c6d4ee63669172a76f157c82953b5a2d60a8a9d9c3c107862bda9c6c3cf27194ec61e186c7275f410c10553ada0821b1a9d5c14703dd4ea68249094a74f0c8c9d2c387056d4e8e1f093a187020ada9cfd0850d754e76356939b8dda1fe29ccc78b096d4e5e1e383e6a72b0f1c16e53938a9249c29c8c39f01ae4e3e0a881f2a71b042c870538b86ce02d29c4d0850d8d4e1e37687ea8f331e643fe53858d221b1a9c1c7eb0dda1ac29c0c0e703fd4dfe38d8712a6fb0ad49bdc28d0c594de62da868926ef164c3165375878a4dce1aa903aa6e30134123536f87860834363936d82de4dae3488342a6d3096416b536786b618229b2c549213d4d8e2a481fea233016421b85d7010e446420a53618b564b829afc1bd22c14d762d980430491495e22b9256a6b70154040535983564b7c3978088a09b01c482653578bae09529aac7550f0e12f29a9d12725c14d46017912726614d3e2e5805904ad4d362e585a50cce17ca9a5c04902554a9603992a4a693011c8d4816b20ee448a9a3c04904914d16182822ea6871cf421286fb01094c3e026930ea44b16ac91251a9808e46a29a0c5bf00a24aea99fd06104c94cf602685bd0632092a99dc9e3082e27b299cc54f09561e5a99bc04b08094cd62268408a667113420253318b4a4b82997c5bf00a2102a996c3c520f14cae3a582eaa653172421c802f0b4a1efa993c031010d4c962d285c50cba4b14970532380564c8602a8084a63f136c22687e8a63b00ac2e2865b0f7f1efc04244d789ae134c2a3531b8362022290dc5c524354c662d590f7052a455298bc051257941460279050a62b0a6c17552bd84d64af2977c5b125dd121e2418486a32b17448ca5313894a4c463c186f8a61f09d42d9930d8626092a985c5af0c014c262d58400a60f0c1459e52518b564942982c5cf0056446a981c2f306854c06025924aa5ff16c497ec4590c0d4bee04292f9a256095297bc5dd25eb114c30352f38bbe181a978c07725794bbe2278408a5db17ac13252eb80da02c2380c667086217ca36dc6db0e02036a974c783094943d60e190f4a5cf11e45a852e5880242642f952e380d204840e180aca5c300d414d90f6a5bf00ec96ec30504694b6e22f804304ee461a96cc78b0ef54b5e2de824aa5ab0bcc1e58342a5a714ac27452d1876241d2967c5b308ae4b362ee8606a59705fc09f52c980d6070405852c784ee010c03692bca58b42ec3dc85f2a58716c427652c1a4fe1cb2932c5d924c94afe02182b8a57b177c2d992bb84ca092c8308248a57316fc12552b793be258c0ba898ca56b0e0415d52b38b7e0922958c06f08ae02ba957c56507d54ab601e85a50be61ee485d90f725570a548c15225807a489411a51218b964482954c5d700ce0b2439f52a78bd6) (q (ReplayFast.packedGroup 6 0x79c86280850dee1be4853874b182123fe62f8d9f053e11f412c8b2c800f07a40f390c5000623fc00380890dee1be485387030e96308c62f91f11b3d308e32c8c1185d60a7c62785a7291e1002003c05700b607a40f390c503ca067460880070336308c1978c9f035635e2611c057000e0cbc61184db035606c465040078cb2183461c8007196d308e32c860d189635d4003c29f08fa001a608c057194a33040d5832f1b0123fe001890711fe10fc6cf4907887e313a47fc659053e0bac3a48703291e036a47dc0291aca30fc68e865905d61d243a684950e061bec3d08d09009e324c4098081000611ec06d48138356067c682832f196119ee409867b199123a690180848cf719ec4098ced0c1a359432c85a904661cc43e1847b0c4d1eb62a9946c8cf723ec1bd838d057609044098ced0cb23594299853b0a8a15043d68029187e2ff42d490f70e5a413c474867b1886237602c91948cf7183432c8c3f0b5200a487b87310f86189c85d87b90e5a1c3447f8c570bbe09bca478c4b187e0864008801306f60e2402785b1186a0c6c2ce83050cf623745b2863f0f6523fe2e285f3084a110c21c844b189e314462a804f263e1fa461a8c390982015c0cf91c491d30dec1c682bb11d22cc447f8c4291f730ec120804506f60e3415d881319da19643068d6511f616a411987310f86523c31348fb808a07a40f28d0908fa2dac59682cb0136047c6394813902633b2472c5df04c9204e0f481e7218a0904021802906f60e3415d860d0cb2239447d8c4f17fa169c4098c4304ca17ac2ef8c5118ae10b402d921a91f7196414f88fb08fa169c3d08b6b17261f14164876d080223fc21f8c0c91ff09942ef867291f70a7c60a88e91a6209942f585df1b1e365c02d84390b424c72474c2c9164d239632c804d008607a40f390c5005208fc472829f11d2305464d88fb1a620b242e8805905d6447c12a48fb83d2079c862826704d635d46cb81ab0b8a11243e99203011123a614f81e308fa169c3d08b6b153a2ddc3e282c90eda10040a88c97180209ac2218ca291cb1964306804303d2079c8628029189e2ff44098c4304d6315c22185c50fa621d63dc90a72515204e16485d100b21f3c12a424186f60e3415d81e7070607a41208813044208a4862949f1822009c1fb88e510ea0a7ca458c5f189e3144621948905b219641648c57120e09dc2ff8bfd085a23ea43ac3f7071a078c1c18c5b1bce366c6db88e905b2350416488ff01ae21d2474c5cf006e09a41358c231bba10b402d80850cba480c92248e599d20dec1c682bb03d2079c40988e90442009c608822904820e0ca4582d9294a440a409c24106f60e3415d81e7070607a46aa8d6511d2204c16c8223004e0fd4a4783f518b611e46cd48139aca23a40f381e911b2440ca528de71a320b2401a8d410446009c40988e51bb9440e46c81e703d2316c62f82c91886088c01383f5291d35966b2948718b5359614d829f1a31321664282cb058e3512642c5450a7614cc2a08c75059232126aac37b071a0aec6b28d55188d09061bd838d057609046b28c471822355668082a1294930466238d6506f60e3415d81e703d20884862949f004e35541fb847d0b4e00dc6ac8823220624c420080a70ede304437e9494a20710ac2168d6104ee3042120c37b071a0aec0f3838303d25244a46824105ae527411090c5293e009c1fb94a9188630cc6278c5100be440c215842d18ae09dc5fe54a9853e52b446c549d87060dec1c682bb2922090416b948d03ce07a4a54829f293a236401383f5295b23a423e94ab9a620b1c63c54a9988630cc61f82c7053a2362a4ed48d053e0dec1c682bb291a0904a4888bf0b12151429d848f11d25274a4754a787ee123aa4fc1e703d2527a120d48d06f60e3415d949104820a7ca52c47b11d109060f381e903ca1994a528c3f053a23a4a4783f5004e166c2c485910b2e22fc47884090c960904053811ea94b122462881e703d2079411090c5004e313ca478427119a2524498864b0bfe047c0538464a947029c2ff8464a94344ac042549f849208842c38026a9370eec1ea48e983ce07a447388e9004d52361bd838d057652440f381e918b63504a4680270442162468c829b117e526c6cd949d1b6e175c62d82211a320a6c45f80350b12102421288112236029c611549d88121144227827ea9370dec1c682bb0442346462d829b08f2239aa4bc0a704fd52361bd838d0576524462d83f51b36525ca468d18a92f35041fb8db70bae0fd46cd80370b0e0924a4b8ddd04ee308c216911aa92f35041fb8db700ce175c1fa8d9b0856168ca4b87770825525e2eb87bd0e0152460f381e90446009c1fa83f70b0e524462d8d9b1b6e00dca4b8d19049209a41358c231bba110ca4cc5c92235525e1fa8d9b291b0a6c23c88e891cb0fd46cd85ab053600dc1fb8db7118209c4611842d2919204e40983f71b6e0fd46cd842b0f3a23944608733014e1bec611949580b60212a48d4912915524e962879ca9230fd414e88e9291f11ec23b8c4ea91b016c9a9548b8b0e0fdc1fa948b053e11ec474548b83ce078c6278c51187e169c124826704d209ac6258bfd18ae00c4221805b0cc617242f987bd0df6021c0ce81ab02ca30d2a44cc5f18b616841bd838d0576311c0f3838303d2310c16c82c911b2) (ReplayFast.packedGroup 6 0x32362128545071a14ec1c181e903ca086c16c8c8d092537b6684865f2629181602c91bd2329086e00385ad071a079c1bd81e90c2219ac3188605056a08ec1108026819f334498e80070b5a0fdc1c681e706f607a4067821b1a9f18443358631056a0884013823b2519086e01585dd07ee079c0f4821b0442009c0268d4f00b2021437a86f9209e1e0c8ca8d9f194a11e425a8ded1ba2114c98586530949353e10d81e903ce0fdc1108027009a00ac6a28d31192e197c23c9313011209040d68cb322fa34e210dc02b043634c467e88e3a6c24274928421b8056016404286f70dea42ec82791951a3a4d846cf40cf99a24c742ee83f7000e0e340f3837b03d2431422782b5295a033c02c821a819f07a40f390c50b5a033c10dcd4519fa197c14d8b8d0ce2353a067c02b010a1be43c186f5209e1bdc85d81e903ce43140f1821b232a347414d822f11c6238454d8027009e329430081430ca61b7c06784a4a95b19ac8d9531d83b633441c681e706f607a462b8c1f1a7a52b46f0931d1b2e431415a8d1504fe0a6c6618996a63b52b46f08059005611e421f80850dee1bd4853904f080215e43cf931ca95b016401581e703d2197c16491950e761cf43a586fb05d6021414d843f1a2a43146cb54a982462662a52c1e703c6013418981cb02c552460158031189d4ce62ef9338a91b5234a4889ad05ca276aa48c2e305ce26daa46c9a9138a0ba44dd548b8b9e446aa43c6f721764d846d5533984de180a382c70501b54ca6017802b187d4c762448c80a3af02e48eb51f185ae1942858c26b0c05076e00381db084a430c660c449087a3052646c12b023d30ae06b89a883b7521c6688c051856001c0ed8cc118aa199c8f8931d081a30fc2d2802f26521be437d87830f7a17cc2e285c718be323426c9243089a122462784a7094a0494239933913d933066688c05198242c43339490a1633344660866703d2079c11083f7004e4314a4380072522368c858812b134d42c62dc823f047642c2950cddd196d33066688c0518564a84a528cc919825232a43ccd1180a30ac0038653290e00aca459491293252962f785450a7614cc2a0925326a24c9402c805500ae36ec69a8c7d19765276952832f050952566c791ef1a11524601585ef03ce07a48628465292252646c754918442079c0f181e9245211e4926876f12622d4456085c90dfa009c11f8089009a2f2c0a38c9ea91730140038cd11856521c2f781e703c607a41fb948b291a344411090c5004e364c234804d245211e4650876f15820524a47c6fd011152369a8932500aa37442448c7ea917001c6688c2b180a521c6608cc9000e33446028c2b290e194c0f381e9218a4a44a458da28b27164c31a548b800e07a40f390c52422369c3518d7529130c5431b4cc1a6624d44992873300aa015c37d8089033a3774660848918d9521e3298c5523e24c7461f85a5005e4ca437b90bb046a0bfc31b8c62a6530224042819d00ae4ca298ed1f107ee079c0f482210b7243140138c4f0052013461a931d011209040ce93299bba30e298ec6fb0f7a481c9228c6318be171c2e5861118ce310c33e912ea3e3079c0f48c5123e2172402d90c5189e00c44749244a54300aca4c51f1987e31448f7c05b2651471e042805b19b947162a2853b0919447e05c92a0998712240924c2b99a2001c1c681e706f607a46158cc317fa30542db90c5056a30249928c270c2230c4336862e9b0b00ac04480850362069c02c8d0519620cbc67e4cc399a2001c0f381e90d4e1a8466190c5191a48446318d851a424d4402c83311a8d32366338d2526a24c9402d80551be2370c2448c8c9987368c9088da69857001c3508cc3185648446174dfb8cce49126fbc0590109330e66880070d4e330c35086f70df6429c3de9207238a447c3368dfb242237da88fd11f2452318a8e2cdf1242237b28e1c05b0829330e01884b519aa0224042819d198601640f18d47238e325a661c1e3011206740d391c3065e059c18b8cc2a3870cbc647516383ce078c0268164a23f16d490892051be1440e308912e9bcf079c0f181649bbb079c0f284db033536de0f381e90b32458a6cdc425081135960d880869aab079c0f491c28b17162c31a4d418cd61802003c00719a123ee23c89b08f8b07348f74007800e33a2120c057033e0202003c37b071a0aec12080070f8a30146a0804519b20a7c47d4d4180520dec1c48bfd008a010c0208c4f1aca30fc6a08c570bb2318ca478d5508be460404f82791466312c18d835116ed355661a8c4f096a31526a0c79d0e661db49454d19a50e10023e2c7c51875316e02d86630b4210e42e487be91ff11242448db28f8b0a7c03f837b071a0aec23d812b136119ee2008769010908ce3e2876d0801001e1c6867b058209041bd82bb000e00a447f865904662ff40228043189e359461f85a705d643dc608d0bb0e9108ce32c829f05d61d2424a90bb0f4208cc483c90700a201146044907982a010c68448ff98be309c14f80451b3e23ee23e874d965a026c4d84007871a0e0c33d82d90582090401480071aca23ec2d490f70e621d2c33282ea800f0e341c1867b05b209041bd82bb009a07a40f390c5058200a400388ff0cb23044483829f05d61d243a684950df61e840408c9b033e06ac611ccb7065e35d2608c65903d2)))) (q (q (ReplayFast.packedGroup 6 0x2c9c14d8d09087a3452593c9a901362c9a663c5450a7630ba658c1e703d20fd40228026983f30241c1838d05ae2ff41bd8c03056a03340f381e303d2230460f8026985f479c2494c1f994232ac04d8b3298130e345fe837b18060ad40668cd1000e15140f3853b03d231446218c3307ee124c60f8027008a313c60491e72242315a60fc383071a0b5c6688c4318660b1c09388149813313c8f3843d18ad2ff65fe840d06f60e3460182b5019a33440038c09238a306c60f8c2f0862109c6cb4c2f83c630bc6508cab01364b9c66c4cab93ba25e406b89ae9943028404e8c6b92de268406b8996985f079c0f48c2f004d307e0f381e9008a009c60f8c2f985e332414d81db1863029c4084c2f91c2309e14d8cc8983f10949004c1b800e0dec1c68c03056a479a604cc0918853056940934c9813079c0f48c09189e16dc0228409004e10942cb92a90c62317c3368c6a9813175c21392a918be479c62b8667251d2ff61bd838d18060ad4668800707ea161c2ca86310ca62ff46278c43084e175c9548c5f23ce4a3c62b4bfd981216541bd838d18060ad400385870c6203341c193e117f9303614d8d0897fb16542c3863107ea10342a2853b03d2079408f848d0cda36ac23c842717f930262a2840d2271300e0f481e7044203340218027118230ec0f481e70442010c01390c519b211e4213882317fb24c405388cc91830fdc66e41db83ce07a445f88c1004d033e20691c4819b001c66881db019e03342d691c501b71844335862c8007109c01b84a525461e04001870301b5241e087812491c716b433590ec8dbf367c63c92a51a6105162ef8602819b079c0f181e918ae307c6d9802b08660fbc02d890711c60a6c68a8221218a1194560892b12620334013804d1946051437b8084828b051436f48e398ae307c6d989070866079c0f181e911c6345411090c508ca2b045c48931004e01341218ca302a22f2a471c05b086600ac471490780b610cc01581e703d211e46cb90c51a2a238e8dd9352819f076c0678ce4843710fc47140cf819e001c1c6837b0b5a086c308866b251a09ac6a742bf84de4a3210dc0070b5a07a40f383f7019e088c013802919a20e3429d83830a820afc10d826f065e4bb497b833105ba13a43f192a7120e10945fe8d9f1b26369c65b865f098e4cec3388daa97fb14ec2a084e9180631546eb847917f9300e2128c0318ce37c466384790cbe015c0d384a52622020a601c42517fa11e462f8c390cbe131c99d867118d52ff634b89e4920f14ec2a084e917fa30546018c1b185e11e426389e48437001c2d680cf0bd6086c2128907057e086c618843f1b551f1e223843f1b25086e15f81e903ce0fdc0678223004e334400387c708a6086c604867118d6362c6ed81b10112521c6d58d29009a12d46554c09819e17ac00385ad071a0dec604421b800e16b406785eb071a0dec10d8c098c0609ac525c2b50c651f1e15f8cd1000e1f1c5fe8c27182a197c23c821b17e51f1e29d85450926033c3e3826b25f91f1e66882bf071a0dec15a87c722fa30ec5258c0905362e2423c8d750362364a604cd0503623442525c0890dee42ec66c936119911f1e29d85450926292c61d829b0f8d292e07b81e507060e2457483430d2228c62ac93b08f8f34746828cb11a12197c0d284792626022215fc0070b5a07a40f383f7019e088c0138cd1071a0dec0f18389218a113c02782b50fd20afc3e38c09181a0c6c65087c103aa292c518829b1a22361468e8c930df2197c409878313fa035c2524ca186f60e2418d87e90a761504274818b149628c414d8d111a0a1a946924a3183c62a6c5ba8a31028e326665081b11931292e1bd8389063630fc61a8c4b03560c1452552fda5da304e087899e981b14ec2a0826f065e49cc2744c098bd62ee413792fc8f8f334400380cf06f60e340f481e7218a0ad415f844f0fd213041fb8223004e013c01487c7186a111c62a917d1872015c097819f0482300637a870d02f11f1e29d85450926113c3f481e903ce0fdc1118027009e43141bd8389088e1f1c976826f06362ee46888ca11afa0a6c0d58305145a062c0ea4bb987060e24866917d06851f1e087844f03d2079c86285ad0bd61f1c14d8d29120f19c430047c784b2265a15fc1e903ce0fdc1118027009e43141fe8bfd184e241c32f829b237230041bd838904de304c18d830516fa086e3388c30819f33440f381e9263a033c5fe8c0d1772086c61382c90ba2197c99490c5181200d414d82eb0e921d1c85d87c7057e43da994c3830712305421d8c1b262b43348ded17d0691086e5dc8425263a17741fb821a9773033c98e85dd07ee079c0f48bb9237a08848628027182a013410d8c0108a612d460d51bd800e4c745dc866b0c2216b41c6837b1a9f0ad43184bb9819e30345fe931d19a20e340f3837b070607a416c8c270592197c5dc90c5089e0ad4604829b16d12ee65fe8c1508f22cd45d785ff1771033e668931d000e16b41fb838d03ce0dec0f480cf1886016498a91bd2922021437a904f232a353c62f51bda62a033c621805919a2079c0f490c5237a4ca462f94ad810a44ac8ca5315819e310c668931d03ce07a421f8447189e315486291bd234645f49948c5f186a30e40cf8604991b0bfc31b40cf819e0fdc98e85dd191946f698e94ad000d) (ReplayFast.packedGroup 6 0x16c02c80571b1e327c6868d351976168c9ac832f1af11a36674868d292a194c31885b51b451a3685d8ce90b46526464f8d0d046a36fc17f814b0b6a022434686310df619f432987bd1b86171c9224b27852a03ca47fc1e303d231cc39bc2b101e5132e0038737164e01cc47f8c470996310c69a93051a89132e0038b2700e623fc39b8c47187601c402985cb18ae5244015802d18a230e42658c35225a312c8da8c6298af172c0038053010a1bd4827924718ae0b2488d8d5898af172c88d8dba9877001c0298d6118ae34f46f0802b295923fe0038b2700e61cdc47f8c3b1b66315c69e802b235d30ee59388ff000e014c0058c3b0e7a1bec0428089005600b40ce8de7186930ee5938c3b11fe33a43088c670b92446ca4885b70c59319e39b8b27000e01c40398d350f9632ea265cc571872310c6338439099530ee651802b1875328e0038737164e01cc674866d1b8e328c21991af1a79328e2e48439223532062d1840098ef18443368650988f10cc2248db2964f4a6439bc00700fe33a41c6838300f601d416b8737226209fc0928c4711f62664593899705ca269a619cd3d1a8a481c698473780fe001c03d90f3050601d403c80530016311c39b842500fe33a46199201198130ce62b8cbf1a7a307c01584471962372c37a94a50482328a39bc07500f6014c39b8c57190234f460f8d848e6f01d403c807b00a631dc63a8c6d186600ac39b808498ef01ec63b86f5209e48246664c77a64630ea623c00700ea01ec03c8d2b18ee35846238cb508924c8c39bc7370de943ce003807f21e644646b050f3800e01d403d807f21e6307c88cc44900ea106c092899ea1e70e0c0038075071a01ec16b807f295143b62b886ce9bdb01246f6476d8b5a1db2862c18b03a53e3e0de80aa9bdb16e415882489bb704840034dd7801600fc00347578b5a4bda066c1e703d20332102c5450a7643cc0034203840608143ab4d859b0a4c8a6cbc27525ed362e16381a526b6361689582509a9f0e341bd81e303d203b40788049056d34560f381e9044601ec0134d058b5600f4663d12721ed32f6027816a9963413c1284ca18ab2082a47fc43311fd321692e840098bf16842f94c5587521af2627d04707a930fe03d92ec8a0314040ba8cbc984f10c491f4b278cda33e247dc5450a76124a460d2030fa51d3621993048dd30b248fe91948dbf069c262911883b700f42d586e926c103362c38589004d001e06681db044632c4668838d03ce0dec0f1838903d230ec003827104da09a415a86df07ee009c020809b0142027c18d8cab0e9a10f44608c9b12e2256c0a389aa8e9b365c68a829b11f51b7e36f8d971a2a36cc23c8037053616ac87b84270dd3427420046df8a8a14ec29985410cce2c9c36f9229249a1dbc2e486e92662494a36fcd8f1a12172499885a52589001e06681db044632c4003874d0dbe2c9e218843d1b1d1b7e3a6800703b62c9c2f28265058230ec31c80cd044632c41278c271b1e1b7c2e4806123ad309e0f481e703b6088c6138027164e4a9461d8479024e208a613ccd1000e199c0ed80cd044632c461d838d06f6010c15a9291184d1d36668800703b603341118cb1164e17941328c3b071a079c1bd81e907ee009c02182b50e9a309c914876f0dd24cc46644c278086078c4608ca116551d36333843d0c9623045984007800e076c066822319622c9c94692a519a230ec1c681e706f607a46cb847925320fdc0138043056a345414d874c9813529c0134bfd87a20da2593c0cd03b6088c6588cd103ce078c5938bfd04da09a46048c3f18ae317c6278c4b007a169421e92070f7242ec11a90e505fe30d4608c04102d5302666880cd03b62c9c5fe826906f60e3415a85450a7612341348223196215140f381e30a7607a40f283f7004e026c0508cab0926047c1608c1111f610f46044c1ba662300e995873097fb03340ed82230a8a079c29d81e917fa010c60d4bfd99a203340ed8b271806088c658838d06f60e0c15a8c27005201048e292ed05820b745fe8c11021e23ea608cd971a12367c6f68c1126612ff662b8c4f087a2ff2613c54503ce14ec0f48c1b804e30361fb848c98070a546018043293d300e1118cb11182300c21e8c5718130a6c68a4c03844632c446081e703d2033c60483f7004e00a40208bfd053611e468a8f8f25112ff60f18c3f18ae317c61a85ab240e12d43dc8c552176115411a815115152c9e2a280cd03b6001c29d85ad04e2177c593848c91833034627400388f2000a3b6c6710c05076e0668cd1071a0dec1c18c03056a23040ed82d90ed92c9e22b86068edb1db46138c3a8edb2c9c46c41db83b6001c66880cd18060dec1c682b517fa306c3b64c098a8a14ec299854118a20a6c92948c183b62ff41bd838d18060ad40668cd1000e302460d88c119a130263b688c1999a0b24676476d8a8a14ec2998541091231449298db305364cc433387330eda48a46c78dc7196219b447841db86f60e3460182b5019a33440038c09118232148f388fd0536307c99887330eda076c91494aa83b716dc0228cb11022076c0538408983f32041638d3c91fb33f41638c72918330241c1838d05ae0dec60182b503c6230446b887101ae23f2460ccd118120e0c1c682d717fa0dec60182b5019a001c0f381e91962307c4608027198e)) (q (ReplayFast.packedGroup 6 0x1bc048806d00d6023c04682d709ce2ccc93d84ca812b375c04a9141000d025606782050a761504037806d012e0254034806b09ce0e0c1c682d703ca26644ac8983134605d4265c8e31969033e102853b0a82132c003806f00d6139c06785011ac2356465a8d5d0f8e13144ef4501840a132c003838300da0e3403482d70a02033c037853b0a8201ac27381e5183e1f1c471899f01264ada471ccb3058e31b23e3c431088a36ba280c06f0a76150403584e703ca26f44cc89c1130e024c280895c819f132c0038ce911c601bc06744cb9bae45021c4c5ab0f8d0816265820500de11541fb8dd71a2a355421184db068e0e241c183488e6f02b405781cd04f908162658dd7040a1cdc8a0473f80ce1cfa3e3c03d18011cde2a2853b0242123a265c05318090afe01e85ab21ed033e2a2853b00d2125a029cce90996014c21288e3238a132c67485450a76033c0038075188e124a067c053084a33a491383f7057e345426583830712033c03a93150f8d033e029842519d2132c2ee85ad1a8223ea029c053019e3372029cbb919a20afc2658ce907ee34548df805311fa23fc66c83f71a2a07a40f3802704421cdc01880850dea413c8ca848918651cde39b8d3091fb0fdc15f8d1511fa016402a8c7491fb0e0c1fb82bf1a2a0e3416b8cd103d2079c0298027044236dc5dc84cb19d246fc61788fd18f234c468482c7005e23e404284170dea413c91191a10baa369a47ec2bf07ee345411087370062021437a904f19a2078c0f480f3052a341447e82508e6f078c0f48b2719f9014e5dc84cb19d246fc1fb82bf1a2a33440f181e900a6311c39b8c2e988f17742d6866b08361802617cc2f1867078c0f48d1d1b3e2c9e5938d04985f078c0f4865f164e1ba467e8d051a612ee667484cb0a8a14ec0038bb900ea30cc8988c2e97733344067800700a633a42658c510056021437a904f253201cc69a9195177236ea619c2bf000e006c2658d1500f201d4619838907060cfa619cce904ea4a3447d40cf819e33a426580db8b5a036a5dcc6110cd617642a2853b17721942600c401213a43da5dcc11b091d0afe15f8cd08d1b30e40d591890e650afe15f91c509961a342ef82bf19d2151429d8bb905aa123a346c68d057e002c0038049009633a4265838d03c60e0c6988cfd1a6a016c21691c50bb22ee416b810f1a0a0a54078468d80b20afc0148ce909961a348e285d917720b04600873f1b86175497d473f8bae1cfa600cce9057e132c34691c50bb200442d680130c221674014867d235e36fa346c00b000e012c21f84331b1d0afe005800709960afc34690cd22fa0e241c1824f06911a3602c85dd0092011c02580290022002c0098ce90b5a1f1c3468c011926021468286f5052a413c8ca91e71949300602587c700b201240148ce9010a1bd48279195096a34446e88d05052a479a5dcc6110f3f19ac328468d8f8e01646748c9b1b26300490686050dea367c6d1904f0c22167433e8da70baa1e7c2448c78857f33a4265800b000e01243468ccd1772012c61982bf188e06b404486f72176315c25a8d7498af002c003804b008e01241bd8389063600a46748c571a4234a4338937898af33a461c9345052a368c6d58c4b8ce2464a623cd931a2235f461dc5ab26b130e62d592de986b30d44af814912e930d60a8814b12a90afe0058ce9071a078c1c1826f057e30fc16e92a712de05240a8895906b2266a619c00b000e011c6484bb9801616b46198bb88d1b10fc3464c3384de4bda346c00b000e011c0258c9b0d1a30060d68c331b251a3600580070096011c64d84cb084a00a43e387e3098245f465b8057048204bc60044cb80fe33a4265868d084a489c6608ce4986706740cf92a09847088402480268d1b1a3467248138b6e012c20547a380b21f52346c68d099630d43d1804b008e01246198cd10cce30e42448c230b46204c90392451a3a32942e393591be20cc46c0481380161ee43de90bb0df602140448057033a204c647832f1bba3262409cc431025308e6848c9b0b4a367c2e285f30f721ef485d86fb21ca09046114c398cce012c02483f719d230ec6848c790b4a015404286fb0f7a17cc2e385c51b46369c61c8d9e9877199c02483f700fe33a40f1812901e20a5462386f70df642ec3de879d240e49142e38c3a988f021402a8c6e9887052c11a4c3b9a3a34946908c398c2219f42da912e9867132c3d18047001630d43468c33010a022402c8057033a325c6598ddd035a34e2619c4cb0f46012c008868d18721bec3de83f719d234ac6988c330cce18442f192451a8e171c2da8d4b0cfa167261cc6f5209e4d3a3d1c68d07ee345461a84cb03c607a407982950f461e7439986fb010a23fe02c8ccc8f4733a40f481e301e60ac414a83f71a2a340467e866700b21ba40428d1d0dea413c3d188fe986b1a341fb84cb00fe33a40148031005e00b468a90c1186923fe24488fe986b342464d85b91bda0ac4126831305051a362658ce9238a1a340148031005e078c0f480f305624304684468d8d1a30d437b91c6986b33a42a281e30a7614cc2a081e9217603cc14a82b10f3a5264929468d99d21844346804900160a540728c3521761e746644c35986a1dcc9078cdc986b07a40f2805b00b2015469a8c7d05aa047a346c049008e012c34686f7010a) (q (ReplayFast.packedGroup 6 0x63401354b385b651f413080269be31acc6f854b1808e012419054af8f321332a56c4ad0a8d4a3e1d98161251d52ae1cc83d6a9531c9c0dac7150369529e0a0945ea78b124c248846f278952968429310a93f52449a3831aa9334dd436952218ab20f0c91054958fca1aea910d04520824882a48c31b0b7a0c7aa43c69109dd370e1798dc2a90b0e9c35d548380820592a2bc7fd0e523142a0ac5b921254a260af9288a7fb0ef41eb53e780d202aa9f0d05d2471347623b8d1ca7af05248e2503b879240ea829c56520a54cee390933aa79741c41ea416d8aae05b29bfd37f03754ec60c087b4a757085458753a587364e1e0a481eea703061ca0a430f870e0c3c15b5193a3262d329b6c3b104864b9a982c3b104864c129b4c5e50ca148fe348816f247d4d8629b80e101914d169a28726a6bf1a5c518535d8832124230cd4110c3216729acc6cf016948ce1e18559246650b2978c3c325e14d5e179833ea68b1c540dc533b8fe21afa99ac3b102c203a40fc4efb9df63a141678f1ca65700fc055531d87624c72994c5f70b39455e871915705754c8e20b856109194c7e01f80aca63b09142d7831ca62b01a40559313801a047a988c3c127b94c260c18c09068617a41328073041d4c1601f82b48d971a4436552f185120b5c84780f70c724bc465052fd848a2ee2389c7890e254bde036929ca5e3410ca1652ed8aaa352a85ac2892169367e3158d9ea16b0f3c85a52e781d20ad296fc47b0d794b168ff84e6a56f1b4c67d50b58c9642d236bc6d71e694ace2b087e8a54f08e415c52a386b24312950c41708c54a3e11f831aa51308fc190527b82be0c6a929c6d31e454946034807103a149366e387fea48f105c248523f992648ce8218208a443324c9b68208a25b089c896521b84c6423a85bd42d216e3282906c6d51e45482e0c09232a2cf0e7487983d6823304648b351fda0921af28f5c11b2415417e0f382f520bd47161d491c503dd045e28c81d68223045c08851d78486057c19051c78a1a4e1a8e2d089247146fe1219142a3771a1c18e51b580ee09928d6c687063d46a60ac8161004d469e34383209b5717fc6d54c79830631e28d0c5bd0d0d464e1a98a26a3130ee41dd8af8a2d306541f5514188aa123a89cc38706f20c72088c111004d254e0ab80268e2f1c5c3b0495192a2254c2ce51318c422e4230cc46f0c3144b617a8026a24f449c38c4c6f80da31ba893d045041544860258468a23307f484e81fe852341dc1488392a1e71d74869d049164d427602380ee9fdb07fc0fe804722a93f8611c827e9be30bdc1c942bd857a0c8a6f3c7c30e6137861c99077051a1672606c3f91819377612282b8846342ec1184ddb8d0e3dda6ebc61f1edd031606282929ba3090c15c4dcb99f24182186c30d0725371e37983d49b870f341c94dbf86a60f526ddc61f0d7936de1478c1e9b670a2481c42bd870e0af2321c6430c8e16726d7c3b303f936ae0548da784720a126d1c5610925367e1d882451b270a2415b46458c8a19242ce4d8f98da4f5a36ec4270db9362e21392a291fb10ac47e4d8580b2362a62fc5cb18bd359602c8d649b0310c490d47018b921c026bec26b25e135e621e924c9aeb10f48904d5d80b247aa6acc059225935562dd84029a970f049fe421b805e086a6a2c09328ad350608394609a7b155ca424241805a090269cc3a1275534d61d893ca9a6300e49a24d2b80f64a9a694c03524a1078602f91a0817b078405e446d87e211b2692c3a52905324e2ac8c929a430ea40f84d1d807a4c2263bc5e118ed345603393569a2301e46ee4d0d80d64d7a684c3b527013406027933499fb01e498f4ce587924382666c6590b9e0b2c306864099833fb435186a11fc131e62b28c78849b16e41264cbf8b7614ea65dc3f71a2932de02892b2996b09dc9ae4cb388ba49523f4c07b0fd132c6028916899470f0c8229041194532961e494729947156464982090d2205bc2744c9f8742144c2b490a52755326e85e92270569326612f806904fd325e2ac87e50fe2411482086f3041650b416590c699270f0c3634c8f829231fe1d481ee98fb09648b24c79879e047410b44df8bce137c2114c758aa215a2639c3b527cd31be03482da98db039ca14425d84ba19248474c678a9e15a2631c1970f6905b60b6820898af0e041ba82b698a3155c0ba82088fcf0b9c3f34c478d9a15ca619c565185f04348254c238ad2434c3634c1f87964da2604c183079a0cfa600c38706ee08e415b4bb987624e9418e4b27873a1aea4efc49322ae01d424649018c3619d2126c0490562093247fc5b5220523f601885c90a1a021c37a90f909ee470a47dc3cd07d5238e02381f5234e46a23e3c059248d151685d92248a77013c205450183ce07a461144cb8b6a46b2102d0a719010256910825480a7014c04a8c04812f0d9c13d4095812a025c067c0691bb5025e6748205012e033c0379298819f10946eb854503ce14ec29981e9000e489c2b880cf07ee3454013849319b20e0c1c682d7087a10ec6e58d5d18fe34e433582c71202127c48240cf99b233842148cdc812f02546eb82050a8a079c29d81e9012e033c6048cd118de0e0c111948111f20b1c66640cf9bae15140f3853b03d2029c6048383044652044618ccd18de0b1c6684097871a14ec1c1854103ca) (ReplayFast.packedGroup 6 0x148ab07c5390a86124ab06c66f0921582e2b084e6a27332fc89c560980f2108ab03c5eb0b3958166d18422ac0726741a98958ac030f141f042bd857a101230cc59d051a1862affc581084557f62a8940aabf70dfc1ba831cabf305740ec55f7803a003c07755f582720592af5c2212bd546fe1d882b7237e0aeaaf9d32f08c957c629c8543091957be287851312c5370e0f28dc29043208c24c8820a3af46a40fe430f8762090c8eb830f063557b61cd81f0abd7089415b55e98e361d74af3c3bd07a94ff61ce93fcabcb16e431a54b1a9624552accc3b3235244b4acc55e38c36014a455c3bd11554b2e25692caabc30e641de82e307ad349669287210fe2437aaefc50f158157760c59356ab6356c44cf55dba1be2612aecd0bd08061b842dd8320abaf430c33951918b6a464431a55d58b5e16cc18e4761a1461aea3acc7590ec10af602882bc861f0ec418755d38aa2308a2c9c5850b25346623b85a71a3157461d9912d063e0c7411091a8a933159ca4c55cf87861eb2ae6c39d2935572e1df8310ab9357244c255bd844256f2ae4c96d1a4a263aae3d257025157162c485970c694b2e17a92ca8b1716042c547238aa61c8c10355c3801a002c08f4de187623782ae0c141238956fe0538128ab7b088c13d53a787624e9aaddc139090d254e0208953016156e617a8322ab6f010419155b59e2e3d6478192a91e8d4a6e0e381c1253556ce0378043015d0c462a9872304110c36188830cab6312644d055af8b761a1a15ec3b10096013c15e55ad8b8a17ca600cc0106ca34d2ad5c4230b1a12c2ad4c2f502ae04faad3d32f064556960c2851909cd568e2d99272ab4301c40399356933326644ce4f0985960b1c784559f8b1a160434351bb8442089c2cd858923755676593839d20e53dfe82490de9ceb39d41508f7eab37313c105489f9166437c44f55998402009c296813eab2f0b8c50d546d8aa60eeca365491863e19f48d64999ab2e26628d6d49123592d9e1d38b66ab2f0b8c4cb50b7a082411414483cb216d56560869474ab27005c005816aab230434a3b50719a4a41c4a554763877a1d8c9ee47418e82506aac7c0a30251562e1e68c328cd319a43fd55118ab2562aa80d5112a014f5615d804d27a954461d79566aa035444a808b42aa2354441a580b4aad30d7405a5567878a0f9aa88d5672ad11d06a888740a2bb43fc2ec915caaaf0ea438d90491a421af40659556ab1b05d4a548c50ab170e8cac4cd4b210a36ea617c565079230baac3c259280d561684286bcab0705d49a255818c6e3f3aabfc5bd0d111a36018868caafb021c39790f6a62701a498980aca5cf08ec973557b81d255e60ad81f8aaef010c0555575803a005c08f557389121182ab8c365047e027c13d420d82de08329c7c3a1271d55be0ee81df1501540e0be9502aadb4e6c35751698ac645a2ab4c1672ad23ac2ab5c3c9255d55a60a581511401559e1ae8f34aacb0bbc910407d884201f2ab1c39d0d79558623b8bf2aabf012c8aa53b182324ec401351058bce4412aaec6371eed531e25583ff096d517e0a5945ea8af03dc248523f8786515c9ee5131879609641e1855918fa48fc1a04b999732187c8984b99a98e2e62840c3a121014ca62fd9328aab70ad430895598b7218b2aabc61b057153c61e383ad29e1555617d8340aaa70964aa8c3cb25e148c62959230aa9f0964aa6c3cb211d52fe1de94be8d0b12bc342554baa5e1b22aa4c6b305fa0e4aaa3c01d001e03b2aa2c01d01d9550e8229041216d55060a593d2aa7f1b3c9e4553d872e5412a02c3c5280954ee20b8466aa730e6ca835537874636eaa9ad4ef29c954ce1a693cb1a7154c611d809f050954bea2087f6aa5b0884111827caa57059c0a48ea0aa5300fc07655278b021942a92c2f90685548e1e49521875a0f9aa82c3bd2a09547e3ad951da0824f72a8dc7f727b954661e39404aa2f131410455158bba1672a89c377068554468208d4a85c30964170550f879609641ad950b0e521ff4649942d0d2218e4a26550b86b60f0c2ac8ca1041203dc0b7950b183d543616c835f2a170e1c63e55098c9651a2a79c3cb29e506d60da871caa0f0ef4840d0810eba54161a783d4aa070be463e550186b602d2a7fc37907c153de15a85b929ed53f613082d6a9f70adc02485b3049553e68228ca0a9ef010c12554f5a4421f9483e54f3a08a41049108387216d53c614487d10fee1c9485b54ef8e421fc484a54eda0fa53ae84293dca9d316bc301858d0d11539e2d982b8a9bb537483e430982a20c22a72c3a102a207ba3e8c3a90e3641243e850b7878642da3e8cd210fa21af2a71c71b03dd538602892b8a9bf16bc34454dd8fde0f6c69c54db801e005c055533b87524cec69054d985760adc96bc04925ad535e0248047063553562ff8284a9a7010413d527b847e49eaa68c55907860822650c3c31941533e2fa841908c9527e1d9949ea97752ec021831aa93f0574a4f942894c314342848a60a99b1b4c79a54cb875644eaa64c6331edd531e3128bfaa98b16cc2d78320a987105c962c5612589530631c80f705b552fe92686c8a97b0a3ca1554b3844a088c16c46efa3d652ca334c6ef0cd145ae8b586b8a75f50b41e18559275d52ee18d9491049152e62dc862e8c9b1934327859ca96f18e4a1654b58326))))) (q (q (q (ReplayFast.packedGroup 6 0x35a265cc43900b6462c3298d2f1bf1327635991a08e6b36946e0819d0356069464e87351971370621c85c900b6104ca47877886330c641264d698d6635a26c6c6531b1935a62f4869e9a6f466c6a443158d661962045cccf04a20c540458c2c8cb3179c26c869e8117466c04543158cb234dc18a843900b2441a642c777241d0c5669b904f0f6e1cf437d865901161acc6b48c85062a16fc1fa86b50a860e4429c8531044237046ea91050d4237d2642d19b190935a669b904f0f6e1cf437d86590b96022c8cd92031af635a402c85a11b8237ac224964f089a489c6324d69889217cc3338d68a407022c8cd8d37209e1edc39e86fb0cb2321664284490b9617cc90186671aad480e02c80310109466e35983149abb17cc9018df69a6f4d3c32c4315862a55fa641c5e31b691966045827519cd105632c86e881174c9c67383850716597c11085b32a2a55cc66b8d4d04a21ad43598d7b0b3a10546c88031087e34dc6ad816f0d66022c348869f09ba065c0c58db10362357441d8c930ab2508a045cd3700b23714a50808a882b0e141c58341082a10b4359837d070a1a7c26084dd0316320c69d81b110a617fc6458d50990748f43d044158d6634cc2eb84151b521a7c26084dd190646948cd91c2882b34cc2eb808b0e7a1ddc02d869708661052ab9d32704a2088461085b32cc235ecab98c16acc30e141c5965f8bb60d02ab9d5151832303c8ce84271831545635a86b307ee5452993c2510bde0a0a6fdc6b50a860e4429c85311b5236446f7c3f7220937662df86b30d0d36f622690bc9b0f567c6c34d8d9a5e36326c4c6b50ca20b0439f4d7f88fa10026b7c4252179357e22193269a9b0e2c1c2833e9a5f0df41c28c8b87c21b42641cc83183a36c42168d949907320c60b84371b21320e2148441183109461c2838b04d209cc128833e98ef111421e8d9489db16fc27642539b521a8c6bb425184a210941398269070a0e2c12985e18f820d02129c25104a6109485e8257886210f46c8425384ee339a128c27704ae094c1288db484a7095c13b85e104d249fc69f425184ae09dc2f0904f04d234fc6b1825319060b1c02f825084a709dc13482571ac617848278d3f0912378c2e882c904a5095e1398269070a0e2c19f826904ae170c2e58d5f18ed095e2f0904f1916095c64582690bc243e469784131a6d34be13482731a5e35bc6a64d5f84d20fdc35a86b30442357c2ce4d6f87ee1ad42a183910a7214c411091051abf16f46a44c8b84ee09a413985e11abe413c35a8543072214e429882211ade35fc1fb85e7068e1f048828d7b0b7a352490482530592322cab98cee9aff09a466f8067199d35be1c5838504d209cc1a04d5fa09e357c6964d539aa61a8c6b74d5f9aa61a8c6b786a71abe0d1c8d28d5a8bc309cc13b85e11ac6354c6b685bd0d4642a46b74d698cb6356c2f18d688bc31edc139826904ee17846734d7b8d6a1acc11083f50b7e16722f0c6b50a860e4429c8531044217841fb87d30b7e44146bf47d38fa634bc6bb85cb1bf51f4e1fb86b50a861acc1c885390a6208843e991050b3a178c6bd86a31b5135ee90386a31be51f4e2dc85bd0fa6172c6a447d38fa637aa2f0cdbd1b1231dc2f082c11af634dcb308d329af71cfc6fd8d908bc331dc2f08d7b2cc235da63bc5c90b9634da2f0c6b50fa637642f086510ca649146ce8c771b5937663518da92cc237126c4c6b50d6608841fa85bf0b3a17846bf4d4d8d4635326bfcd7f0d4e1a846c44d7f9bb235fc8c68d869bb337bc3518dd89bdf46343518df49b7b37bc6bd8dbd240e1a9c6c88dc1231a36c26f7d65f1b0637bcb308da1231a1a9c6e956618b461c02b2fd2072cbe4aa4699565fa55234bc6a486a7231a34ea642c5a31b4912a623b85a7190a12a2b2ec29d21ed596e02f82c7012939c614e8e70acb301b40218269015d27a6310862513d1595e1d781f8acab109c23b85a70826000420040958b9602520dac149036a4e1ab29c55f07920faaabec36906854b5e14e957ca3bb0c5496b518b806217248c59244a01f01ac02091dc9fef594c7fb843b201d594e21784272001594603480acac9f00ac0425137805e02123d0c5d7226d08ce23e803704661e82b26c49f09362d6a11bc03d046d592e842940aac93564ca1a564780da09928b4c3c922d1591617494aaac8731d486987a8ac8343ec593563f875a4a4ab1ec39d05d218849f494aaac7717dc3394763869e1d8ab1cc3c327b958de2a7963589f615a2a18d431212958ce1d081eeac6301cc4725605ac0a1242a81c3c12ba523f602d88fc984f018461354bd86be540a944c36525114ce62d793388d0b0454a5e438d85fa1a121bdc38d00a6186c1bd82ba8407077c101536f8ab24dba98cc03d263151ae2ac946a8fe715543f951e5884e47922bdc0710af5511e1de9446a7970e6c9e5554983ce5522b17c7a918e958b64f984fd151d4bf62d792fc992f0ee464b50d58aa243542b4562b89b65822b13d62701e558a671b843d1c95589e00e8164ac4b0e940f8562386ea0d0ab10d0df153147f61ce91fcac3f005400580f2a46b088c91a53cba79607c2965c157259558762a985690f4e4104a16561b8d7a1fbc3c78c74ac330eec62850fd877643f2611c5530786308ab0bc2cb194158563f48490ac2756f430356118ace) (ReplayFast.packedGroup 6 0x154449c4627807e44822bec5a925ad0cae22485a3006210043b48c9c864f0cac19341e183c215f43134cc7950e052450e4cbb80da47e264ec0550892021262fc05718bd31ee02d802f198d31a62d285f298bf00bc0d28086976b0164b278769006d2cd61d79396934f0e9c83141db88f2076a263c67305722e3201bc5a7006d130e2618ed5098e3d42261c4c509863b824a4cead119b12d47a048c98b5259723e9c5a50e011e8e30895270c591dbe5b185f116a91dae028824919764d0239ac3a920e6315220ec5670d9d105622c90bc84a731a43518c4c84a3016420a4249a65e022e1108d8d0f4617a42cf824904a21074129808b1b32358c018847708021994943408b844236343d185e90b7a022c61f82c10492107412987d31ada1cd43b786fd0ed61d2c018866105da022425488758a26590a3e9c2211b1a1e8c2f485bd1b491e8e1248d8d04a2107412987a30cc216843e98d571a66596c02c8c7b0faa12246d047d38492094c20e8d8d04a21e8c3308735214e1ee462f8d2d1a6e1f4a3d1cd991a7e00c42d384770ecf35fc200465b8b96199c6ae42498492088435986b51b1a0fdc32d8de90bc625242ce465b849236341288ddf01160e3c1c286390cb61d9c6a18c3f0ce60b7408789a68ecf09246ce8d8d04a2377c2d1841d04a601643ea8d6684931d9c6c6825107ee1074129808b0d6608846f685b910ea2324a0885e90bc6092423c8c5918c2312462285a30f4509261108d8d0b72094412488cd1b311d9e6c6808b071e0e1411087671b3a32742dc86390bd2355c16c8d3305922cd23b3cd8d04a20fdc20e82530d66088401887671bbe16e443a88c9282217a46b185c30bc634fc6f182c91aed1d9e20e80311b1a094c2d190eb0ece429c82787b9176a21d46d886532b592ed620e8bb5269e350a5dacd8d044217a44a4c5bd1bd510761248221083a16cc1288d91176a37046dc84772be21ad435985d90b3a25243378dc89b83092412888750ce237225dac249083a09446ad86530cca21d46dc441d8492107466f48e98a8614e4887441d811623a420e8bb5184a305c6f688751b622ffc32985c51af136c61fb808b0d6a1acc1108ded0b7221d42ce86530b86178c6bc8c60993b0fdc35a86b3044236746d085b90bc616725dacbb507ee1acc1108c9d1baa1a846f58df510ea23242f39410976b010c04583850716352220ec8e907ee094c04586b5071e1acc1c282211bbe36646108ded0b7231642f4859d1ac611e469f85e31bc60b641648baf137e115420e80a51b9a2ed427c8a4091d3339c4748cda9a9301bc22a83470162461c0e6834291d323a423b86610c360fdc129808b0d6a1acc1108db10bc616742de8dc11a9137660e680b09b83172c23b86610b4217cc97487ba9b6319cc5ae4da980d63e3a3e3c2c90f8d36361248cde9aff1da46fb4d7780b24bea466cd771bf5232635a95e490eb1ad4aac47b38a86456a124c24919b51876030920e8beb19bcaf8424987de094c04586b50d6608846c6803b1afe169c12485b308ee2d4446688c9080216743b385c30bb2176c2fa8b5d0cae18746f986930f6509266bf8d8d0076094c12485bd1bca1f0e94590991b5109266bf85a71b1a00ec129808b0d6a1acc12487c308ee23342008b5d0ece195c8278de3225e469469f47c3849235fc04584770cc22d72124cd7f0b4e363401d82530ca609242e488750be509263298d7f0b4e363401d840d04a6022c359822108ee2d44466840108ca1dac02187c304920a548e486431bc535fe64e8d7f011637ac6ec928d1bc935fe64e85c91afe35e43338d6c9aff32746bf4da98b9219849224d7f811637ac6f68c64806f00dc6bf4d8d9b52363423c847701164cf4632808b267a37b46f54d8d9b521034129808b0a622d446e08db1261e0c4c0e5846526e2059c6848d8c9b6336a40458253267a1ad46d88de50b9244146f58ded0b7218b463286531af144162d185c90cc217cc3dc87b7214e43e4b2a4dd9881a57c26d8c08b119a1ad43598385071608842d98db09b83022c466825316a2103435a86b3070a0e2c11084610b664c3c6d8c59d0bbe597a6d4cda90d661a1c6544da98b7a32a26cac05b005a06ac0434d8d80860c4c0e394db02d1361e026930c8cb30b245994253884a196485e82531af710cc2138c1684a7196421290bd04a6306421f8d908cb31964034853904a6150c24744978a72150c24b4cb99b6a109c6cc4659884a022c02180b106fa0e2c65c86591af6538265cc25319b631de2138cde8cb3109412990bd0cb210ec2138db08cb336442178d9484a7109465c86591b0e3634045804300de02c46d48c77039a0d1c1294da98cb213b46c34d7ba31a35ea6c6c25109da366232cc65904a232e46b78d988cb332e4212844b217a1acc6ca8d770cb236a26bbc6a31aee466c6d24d87997235bc60b4d7ba3f6073418f4cb9887a339c128c2210b665452045c251011623a611085e90b7a33ca128c25119bd1cd6018928a8bd31ad435983f72c0d09462f482510d661cd43438c2c8e6b09442f485bd185917a62f4808b04d6339a2f4c08b0e6a35ec2f488e90d4637646fa48e981161cd46bd82671b0d1cd621c85c900b6022c13387351aee23a46c6924491d300c447447358116099c39a88fd193a375465c81a5198a1a8c6fa84dd89ba)) (q (ReplayFast.packedGroup 6 0xfec278846108c617fc0558dcd1aed0f8e1d583e29bb70eb49d095208497092c15b4dc7853a0e226c6c0f7275d1f0e08587c2929f5614a16494d88f211dc73448ab87765912432cfef205a1a8c814483386ce24e22cac08b0b29208e12482b68b2b05b42c785950ca2219441984f10c720fdc1fc8823021e123c2a686cf11560f1c855961d00cd25160528128915705b42b487a720824354a1688aa92870e9414f81f0928309241c7837d056d21961fb83f90aca047424748338c7216542c7865110660854045816d07ee0fe41fa855112821ff4394878f128615a44118463021e21942b0848e9287022c0b6855107ee0fec45983c3041205bcb05963512852506045816d07f61544361942d0d2245dc3cd88b69067022c0b68809128212744984823904620ca49cc3af07c1208e24e8822924b0e746dd4917ac32411ca4d48ef869a376a469c34f0d22590245dd0d907a9224628e880890d7147c7af406780ce21aa42cc51309f6216242fc249257520b613b86068b3357a40f74587a9ca4f7c25d416d91a616642c3816d105a019c42f8d8d1272148c404485f912220b448b8365129e057445d436f869e0e741b7416d8b3224941ce816d069e0dbe84a93d30fe20dbc6e3485782d207e22ccc8d306b6019c44883af2c01161e2ca85870c5a215c2c385990d0e3daa0b6c16d129a05b442f81410b0e16644a2814b122e20b41d9868711dd38de82e949a91df16542c381f901ce23bc71ac6351ed536263ef86b099b30ef471b494d99b222421f1c35507c522ee2cc88bb06b20bcc1d991ac9177249427885870b32245c344834f212a1fac37686b11e9a17bc1fb83f51fb63f5c2158939014a11920b6c82d1c6a24946c484f102823d347c781cf02de3e6449c8519129a12ac0c188bb07761a5c0b64f99884a062c28e4f8f8146234a7a6c35f11a53c9e2168e149dd73834792842d1e4d38de1cb951f2a0938d694983af00ce22426fdc6972106324a6fac3630169379e1d792929bcb0e749f64ddb874641bc84a4dcd8ac656926c8c0a503b136264048939123e20b2678c2f306aa0f1419f48ef8c4a23ba66cc14910bd31de1e090d492a30ef4ae9494f8116245c448808b101224e441680a52bf1247e1fb83f51b21221e13b824a91070f1c88a4809901210bc1fa8cd907ee3cda404c80907ee0fd448f8951110e09c44a78cf11f3231dc7fb8653110e19bc338888323ee3fea696c29b267533c6213895099bb14ac0fe4c7798ee379c7aa4c7792a210ac1fa8f38981b57ec81e495187ee3d1a48fc3f7123e3d1a4a7c4271f49247e212858f0b0e181c1fa8886912f0a6c73e48878862109c7fc4883884e3ff2404cdcd1011215e2ca858f0b0e16644a8861f128920261fb83f5101238dc2138e4290130fdc1fa8433087e3fc23ecc5870b321a1a3e1c3cf2095022e03385950b0e0fdc1fa8c7701161f0c3ec88570ada1524316888708c6225c30f8f3d08f239a440481212455215e63b87c30b0e1664874894f0d0e33ca3ecc7d91106152442b83f719be253c87448578fb216542c783f707f20fec2ae85472be2123c32882d51b12333a3e1c5870b32376a045c5870b32376c045806718ee1b343e18c0d10ad1f0e63b808b129e0fdc1fa84610cde1f0a42bc94f0fb20fdc1fc83fb1106247c2a4923b077a151c457854d0ab650b449a88570ffa1a5c3948f5d2a2e3d42606c6390f871574606408b8fb20fdc1fc83f50a72022c66d8cfb19be332c246803d0cde19b467387c319d531de2c385990d0e33c23ecc3f70fb231dc696842719b931de1fb8c769a5b37d43ec83f907f633642b5856d0a8d33661fb8d2c8fb30fdc1fa8cdb1e8a3cdc66c842f129e3ce2033c7d9084a163c2c38e3500ce181a696c43b084e3d1a033c7d91c6a37d41fb83f51bf6194c337867100ce10fc69684271e96384478a8f4d0b4e09dc775803d053a3794b2e40679c6a0fdc1fa8f371e263cfc79e84330b9e183470782711dfe019c16487cf232938d61fb83f51c6a3cdc2188f3a9c6b109c21e8f489bf7379c3ec4df587ee0fd47a284271ea5379e212858f0b0e18026e6c44707ee0fd46e64de59bce47226f1c34f2935373621d842f1c6923364668c7e9b830bcc1d894009b630d64aee4373843a087c1b94d9985ce431a6c8c0a508c536361fb83f52945215e2c785990d3d1f663ec8856929f15b42b5906a907f0fdc1fc8565107d215e2c385990d0e215a487c71d0f1612e242bc3f51e81214e6ae962e907f043424747d99a5a214ca2087a90fb2215c41f84f127ae243c28c8c7510bd243e41f84f107ee0fd463a894f129a11942f786970d51215e41f851b27ae215a41fc3f707ea118c230890f1b1a02942ff93d7107d36362cc85870d0e0fd44118d2d1e81253e9eb882d014a217a487c3f507ee1184231858f0b0e180c0548279014e09dc0f585950b0e009400985990042059434383210c5a03b44a79535121d253e69683f5129e35fe23d8f3c929f0fd47304865893a253c41984fd014a21926bbc4fb0a26216405288269abb0ea46abc71b209234fe96f8d209a5b11e423b933a919b422462a485390a6161c2cc83f50d0e47144668f5a90a7214c260858f0b0e1664343869f0d2e3dd2429c4f11a5a24d442989391a6f15a4a2087a89a5b155449a8d2d10a7145c9eb88529a5b) (q (ReplayFast.packedGroup 6 0x1ee485d82bf052a18d42da8c65255a583a3e2ccfb04a2336c21e866704921ad41c7837d0f8a0ad431a86330b6a19b43eb85c51af231923ebc2491a3e076c63047c5802633ec119825119b610f435987c50fae23e461488ff185923e61248c0b0d6a481c3dc90bb057e0a5431a85b518591f5e1288cdb0fae22ce1248cca8faf33ec11987c5087a199c35a87d713c622cc9b482d5025122ce11185430a7212342f485b519e51f5e018843d0b461ad43368cef240e1ee43de90bb0df60afc11a8089010a0a540a580570c6a16d400982230a8614e424980bf19523314023904c8f8b092413f8ccf087a168c3338249071e0e145ab866d05b22ccc1648d1f185200f432d425199b608cc12482510f8a17043eb88b3049210f418a8d229167004c124838f06fa0adc35a86b31a2e0a7423b866517122e4c47384270ce6320c2ce47d7802609241c7837d056e1ad435985c30b3a1f5c68b829d08ee239a3ebc43d08ee24b23e2c23304a209241c7837d056e1f5c3e285c70b9610f423b8b89053a349c1988cfe8faf09241c7837d056e08cc1a58539070a345c14e84770cca2e245c98427087619cc3588db50c7212243eb904b208250b457547c5887a198c2d3831508ee0924972803b2776325218ac6630b4e00f414e949284a3092468d8ddf0cce00f42d5843d1bd6094492287b92176323411a42518b8e172c7b683311a8508ce0098cfb04921ad41c786b306fa08cc11185df04de1674304876d230216c415b82512c6235b418a8ceb0492332c39fc29d16550c5612483151a16367414e85430a7250644cb4315887e10ec18a8dcf0f8a309218ac07308ee301c124837d0a6247e48c18201062a0a742fac29f18810c56124838b06fa0c8c54e911116ed094667d823304de1824337960e846733ec35a838f070a17d411985dd091219bc8f842338bba0c54128876d230235b41c7838505b21774303859f04920df415b8543237219640379605230637541198de92052368423b8b2c84671cfc6a18d33188a10ec119473f859214245994659871e0e1416c824906fa0adc39f88f90cb210ec21f8c1c8cb32cac459829d0cb2350a47cc249071e0df415b8c291ba640a42238b2a84a30c54124838f06fa14e41c2853104f23ff416c82b71af609446148dd31bd240a4223866511c2305c5c64251849223e46898d3b183a09446e748f98492197c47c8c0f18163094164829d16e2235c60b48f98492111c47c8d431a36411e16485d100b24be489b48f98cbe23e4a8a85b10bf6558439f48f98492238447c829d059233fa6bdc6b306ae537c6b64c178bf6545218ac31507160e148de473f849234cc6ce8c171a163684128c29d04a117d667d902d0bea09e466f86b50a8614e424692650bb216c43288d7b05821cfc667502d8bea1822814c2491a3e0a746f44ffd8ce243b27fdc5810d3d3fde1c2838b28a13fc631b8cf29f330d3448b4f8f829207b27a6c01305760adc05f90b29e130a2460f83cb072631f402980710c36140415b4efb80260f2c14482f320c2417c0f4837b29ae009cad094fc9ddb0ea406b941e9cfb0e1c1bc831a996f014465b92d12571306e14d8c1a9cf7004c07191229cc73b4c706819f1d4128766bb8a1f069e28726bbc35106a62cea663c14b198d31d600985b9220514060098501000d3146007917a926b24d423d84771cf524d673e84791ff524c60ae9400923f0d6496a48b7869653ca457c5512819228610c85ab007a504a404c697288d1f660859476802720243ec8013113f159c3698f7691230d4c63a90d9103520fe1cb834d07a91a3ea36868f0596435240dc39b2bcd203629885390ae505b607b816c90070f1440643fb86aa43221fbc5511a95019e1e3908e8027019cb1f801282db3c2477d408b81ce0ad2033c08b02da019c1fb87ef0f1e200c2a8801a87ef019c9ba90951035019e00983fb07ee019c0738577213d019e045816d0a0a019c045816d07f60fdc1e194570f5920861a886b0902f0e949c3480d86aa4c0a2c7c3c318a10fe67318eed05423d2a1fac10f05b500961e28021aa264a4a00dc5130ad1004e045816d002620842c7801b07f20fecb0280f707ee12342b0810f107e22449d988af126a13ec3d6401387f60fdc1fc848d264612442b28025021e004c45088b7294a227a009c3f707f6124407b801309e20082012c3f707f6124407b83f9091a159400984f1101a008604595cf02d9004e1fa83f708c6022c0b683fb07f2123499184910aca03dc009880d1aee573a009c3fb07f20fdc248932307ea118c212808b02da009400d80130042043c0539235102e56d2459c2491a45208e1c7882290b3421486f483b8956052ca1842df8956052416f8754904f0d4c9e543fb87f62026045816c80cf20fc03345958216318a1fdc3fb107e18e44138595126222cc40483c309e243522cac595104e192c2a8863907ee126445793b3285a43543fe84f10e521e3c105820901ee05bc96296371269209e1fd85950c72192c41388a107824354278891f0a2620ea413c3fb0aa218e41fb83f9285a0f0c3fe8729041603dc247856121aa205e278891f10b10fee2a885950c720fdc00d83f90042192c40b83c10d921ff43c783fb023e123c2b09637104d0fee31c85510b2a192c40b83c10d921ff43c78c7510420fdc00d801307ea) (ReplayFast.packedGroup 6 0x1d9a616c0bf008e004a614c441263530968258c1d86ea07fa60cc5d9249d305e02f9194981f00e485d8c4296a3067c5a84c0ba41244ac9ad4c078c22178c19d408180aa00ac0404bff88660222009c01320992e4e009916896e3004c8eb4b478026574259ec0131bc11866009861892a7004c896492d8026566247fc01312a523a600991a89167004ca5a488780264ec23ebc01324151bbe00986ee8c9b004c326465580264f12321c0130c85191600991ea8233004c08c411180260442148c013052117d600988fe8bc3004c63945c7802650422cec0130c89065600981948af7004c9a444dd80264fea254c0131b1d125e009857a871f004c89f433b80261672013c013004d095e21f8d1c84a709d4ad14213809a4af204ac043110d00a601484a911d2084c04a83850716094c2f08d4c84a709241c591170bde095c1c2827d243e0cfa119c5512ba615a41b58760812b084c25485ef0052092413e80950052084c29c83850716412c1198adb0ffa0f0c2ac8729041205bc19f42338052084c04a8539070a412c7fb8c9315b5025601484a9042623a427885ef049208cc140825316aa15442b487a72082333c6038ccb00b216947fb95d32a061b0c1b580950caa586a129c0290952084c2f7824904660a0407b88e90a720e147fb8a3119ee2b6c9db91f307d508ce01484a9042623a42f78249071e1acc1be838b00d209f48fd831b167a1f5c34485b5056e2cac8c185f484272e4c5a38b9317fe00a425488e916e217bc1c88385071601b412981c318160cec1198213092d094e5c98bff19f600a425488e916e2094c19d824919be332c6778caf0b4a01946c0433b870a14e40368bff005223a45b885430722123c19d812104250cee0098249071e0df467d86b517fe4da433682b70d6644bc5c985f51712171c61e425380262dc412486b5071e150c359837d0a72137419d912f26d219b415b848f183217d45c482530b8f11e423d892d1bd50cee26e8b711aa60cec2e38c170cba303c3dc88b3217630641be8531264a31348728c37008207fc07a4c19807e4b8a60bcdf30d46360a19dc5c71aa633bc32e8c0f0676337a607c24918d2303a19dc7b721f20cec63842338466334a607cd070d46349a5c9c02909522e4c4744c0b80da070c0518b5697ff00a425488e916e22ffc88b8bff168f12a42f7802904920a1467d88e906fa0e141f086d3168e302c510835319ad302e1de851716a653ac5934bff99f600a447484a91a5e194c5b8824906fa0e141c5806d07c21b4c5ff91e106363fc25ffc567058209246698cdf1996306c6138c3d024231c25c9cb710862337a5bec4ab28612dc61c587e909b20e142f5962b0685171e2e385c51be52d5e94e834296a300bc02b8086949704d40de80410a8924b62dd85b51b3923e68428c9291d312a40148ce30d4e335a39fc3d10da1196632c8b770c3e2df232cc6250c422f4a254cce7005233ec12486b5071e1acc1be88e9125a537c2548d2f0ce20adc32c8d6d185a23e43eb91a314962d5c39f4a4b8492342c68d843f08ee2d4247cc249071e0df415b8b3d165210fc21988f9053a342c8dc8d0e91f336748dc8db88cb3004cade9328895333ec014837d070a23e425485fb191512a6359892d29be23e42d885ad0b0218243378d6d2be2150c3298659187e01ecb02810f149609246058d131a16346c22395b1006212a2525ca4b185a2d5e21f8da4949709241c7837d056e1cfe39f8dea91f3004c12486b50d6623e2496c01304921ad4359837d0716575447cc8f92a2a16742ef892d04f61822496c5f7205923e62c8961291d333ec0148ce7070a0df41f085430a7223a447c86d122fa19bc24648e999f600a41c2837d07c224b4474493d8b5a18b2496ccfb00520e141be83e10da2150c3378539091a00a41c2838b068e0d0a47cc38506fa0f84474c5390a6215c436947d78492444c69147698b5a1da22fac2490bea340c62482a11acd1f16036827123f51da6338862e8e9b34a43b4964e8bd3016489b453f84da3762014c02919a5131e7bf875c84af095c65c4251a66242fc9a642338492332c6778ce7264a30f2014c25124b2094429f823319f6092426385e90e9a1f147c68d171a36302c687805b18b600a493647c584921f1488b8b2b04fe1f5c3dc87b7217643e43ce8001005e483c60c47d78cce1f4c6348695066237123e2cddf184236d42d487b3886631ea3a6c53f0d6a16dc317866d2be117a629f82490d6a17a42db92270c5e194c33687b31816343c620874d1a3d1ece14d8c5917fe47bc62945e9849217a43d98d1b1bbe36e433391ee8f6717a42fa804b04920a743328d171a1e016c93645e98492302c14e8c24898f08cc12893370f6614fc2fa84c71bbe3164332847b172626c46618672898f1ecc2fa853f0492131c6128bff08f61f1459688e70b7617a413f44c78cce112426347c58cce17d412484c7089230b22fac2490f8a17d468d47c5853a0a6c62e44c7898e330c4d747b38a7e1ad42db86348a7f09241c7837d056a489c41142518466339c1288cfb04920e3c1be866719b610f43e287d70cda24f452588e9071e14e41c2838b0a7e00fc3d188f90f660b5c3f4826d06620cbc6a484e891f3004c01f838b0a7e048405f929b015923a603788e88faf33bc45985c5087a199c35a81db18d2)))) (q (q (ReplayFast.packedGroup 6 0x3aa488c5970b22451a075c3750b2e16246b38f23012e0f2c07548d98b2e16246b34705806a1c1487b416d82da2362486c51b0ae924166bd809687b30b9c1ec942e91e30f1c6bd48d99d063a3c1648e8491471454874489390e218ec44946698cd250b2357c6af121120f641e88a30d5e008e2c480110046166c1108165234d1abe41e86af1069228e41a83bd0696241241ec8d911e220d41ac834b073620f4a9a83b7077651cc45148f191e220d48e295351b02353440c4905873620f247ac3bd22cd23c646c822323760dd4aee48ed844a089c6768cef0725239e1d888e68d5f1abc8e248e7844e0884470d5c1063523661de859b0b221a7c111822710b60d2c1a78345068205bc1ba83cd2376228c48893dd2086534242dc3bd2b3920d61de885b106a23561a9959c91131d6c8229041104521fe08687f490b7216c1af886c90b721fc433885b1112062c1ce8223068a1a449cf8c9291a7412435d48c5873a0d3c71b909490ff216ca3d888890b7088c113885b10ce30249db8183079a0d64446834910ee13ec469485b90b60d2c437c3bb2b39218e851963690b71304697816f0aae0eec1ce885b10ee0d3c627485b8b12166c110868709562c9c27b83210fd60504a0b48498a2a15d2423cd171cd2344c6998e5c907b4f841ea482399425304a1648218aa6006a0dac50d03691f7e1118225079e34b23b4c3970732236a357cd4310910a86ade8c3111c1058e1ea87df0d5d03ae07588d711ea0ba448240eb81d6237c17388f081d70b8c1728926812f0f142c4859b012e4dd434480eb0442348c6b6829d2b8a37aa075d3750b12166c04b86890b2e35b46fc80eb0d9a18bc47886651bd503ae9ba85890b36025c34488bf1bf200a436785ff06b654b204bc5890b361da404b88211046211c1d583af07be03ac3448163054209e441e42a18c3619e44318ecf1232051c6a9889281d7025c4108847075e0eac1ef88230ed20d9c2c4859b0d12186c2c880110442007c15080eb014a181c33c862111a9211e4118769044a089c1c9822119920a746684823a6ea208404b85890446004411280190b36089c4118393000e360c344812105ae23646b58d47058e3222411c5890b360ebc3448163117e0d9c6d041638022008c0e3816290431da41f08821104623c430f88e690470eac46d83af10de211c11182211045211e1118225044e02d4880866f11da41f416c87e50aa2235c82083c11a4d20861f080970ed216242cd8221072a0eac1d780b5104221b4462868920fa363c15048218b3654b4a6f88210b2216240088221003e180415080a701d520862cd952d29be17bc1118011044a088400f85ff220219bc16c884710ee223443f850f0542521407587eb01461bb44108834908f08844238913121a143c2a88d130ad2429469048478022088400f88471a9a03ac15048478022008c0b1884710b60d440a38eba908f08846da85510446089c423923907821f948208d27a8a21b1a150cd2705420a7c7c04d279ce60a7473b40978ed236746d280b5075e0eac04b8d26907b008c0088163044221b4462883d1b6b051c6da4d278b12166c1108689117e3f3c14e8f90812f162400880230b36025c89e868904423f3c7c88d271d9d36d674f829d1d3936966ce83e69a4f0a746934d9d8ed208941138d9d072636741f0822103c6162400880230b363324668829d117e40f404b913d0d1236866938eac9b3b0f7cade83af07560e5443688c5101e04ac83e8d8f81961fbc1ed81f09a5b042c16b476980a641dc1d783ab0b12166c110876910da22fc3448d2c8ed30eac2c4859b1b1e1da4a964d2d9e3e34b477a4d8f87be1a247bb40978446088404b47698b2e02d43b4859b29be3daa6c1c0110032007c0f180eb000d35ee1128227075a57acaf18392909335ec4244d81918a05444364d7b82a220d26b3c62d2bd5354e310886e9a9b028cade483f877a425482e883e9a8705240a588769887155c0ba8c429a7734ec219843f1d7934ee70284271c0534ce14e8e5e9a5f1644111859b0d3e0d1248cc6211231349e46d8843028e21ba68fc75d27f9346e0d48e1290c718844314d179a263bcc14d8f1a9a270a8414f8ee898bb0f2c14482dd03c60ed41c982f905f6317407080e9004d343e04f823b04f527a67f486a5203926de4f489b10c3e26da411c27d117d0c761798efb0d66092441185f50639342e00a800b01d9313e6278208998b00540058cc4863f0bcc1ac831e9a0f3ccc79486a11e55340e1dc82e320e133fe165942c99d705d427e831099cb04343da4ce3879e042c1074cdf8776336e3128c74988b0f3c6224cd78a120ffc25f4ccba58a12440b7863924651d8e1cb8762998b157c3eb81050421330e1de951c997316bc8544caf8a0a15a264ac0f7025132362918f5e99173dfc3d44c7b875e15249b18c7b03f9320e27e8c668e3f0ef41a993dd0e3e206a63dd653185a339263ac39d27d20f5a639c55118e31bac84a4c65882e582a62ec28918b9318614490af18bb0b5c83a8c750569316e14480e1022a50aa62cc7a718a74104b1c45998736166238bc1bb0e2e0f52626c10f2b1d31261de83972a6531162af90e100260faa621c3bb188352a4104491786a60e7448b458782a2161a61ec43f0e990aa615482af072530de21884a1223a483a3b3c031087e) (q (ReplayFast.packedGroup 6 0xbac14e8f6c8c6318c474880351ea21cb43188e9104aa387401a8f510ba2197c39c81db1cda00fc09092ad1ece115c47547398cbe18c474880351ea2095470e8425087a10ec7b38f5d0bba58ac77080630dd20a5414d91831cd91cc62448f508e5b12247b8463184aa38743828e6d007e017c16380351ea201bc6ba8f670bba115c3188739057e1cb439887070e9603f417580b70ca619947b682270b5a4c2c603838d004d1ce601a8f5104aa387422b85dd053a23b2318c0351ea2095470e845700de177402f80f71ee2581432f846f0dd20a5414e8f6d0b5a18c43388f788e0b16ac14d80b908f21c1212ac2551e8610fc39c8f6704aa3d0c2d58059208e1d9c6828f7108ee0a548f38f6c8e7309547a185ab005e110c32d425580b200d47a882551ece1ce48ca92091ee2244e2448e908e7300bc39c904f2176244c99888c9084a39b49138f6c84ab00bc02c80351ea2113c48c89271d220b1c99086f70dea42ec82788c904aa3db42bc922725c239b2493c0351ea212248238f70923324642238f5c923300d47a8844f0b6217740178d012c563abc7708241033e1bdc30290bb1ee246cc464866b1ed900d601a89190866387248cc0351232109c7a14919806a109492a8918806b249c01a8e1c924f00bc8d749199ece169448c89271c3a00bc32d4927806a24662188f66922700bc37a8084806b00d460a8f6692134a043804035a43a3a4401a8e6d007e49fc090872d26323d0c22e92271eda232401c8eaf20a23dd201ad2a91ee2076c7a1845d258200d42ec88c911db3db47ba866b261523ae475919d1ea113ae27584c316a523ae127806f256202b413c834522fa06f4473cf5d11bf12d475748db80de08a412792c308a23d9c05780ad0b4a1f5413e81c100c63b8246cc65d0b8a11243df80570e9b0cbc770468d84d20ac47908f0d2306305c748467b8d4e3cca2fac74d0d1a39b46168eae8423116422f8f431c3a11dc2d3803100b619ea096c211041e14ac60e4005806204b400285450dee021a2a6c04325d50c760f384dd06f5085e1e5948105120b5c13085f518ba42bc18e88d90c72307c10b837b07260eb42a6938d18c651dc47388df143e236c51348e795122a441de962d21a9237e46f8b3b16862d041de84fd21a9237e6248d39169a2d2c8528c8291b70ef42a8954a8a9b0f2ca40828905ae098446c85f5042e0dec1c9839518ba42bc18e8c1f0a9a236c538950715ad236e1e5948105120b5c13088d924421b0e3f28b26858b0b14a4d454d8796520414482d704c223642fa821706f60e4c1d68c5d215e0c7460f8ad9167653d45444217879642bc32583cb29020a2416b826111b217d426e81e707260eb4156839501ca037c0658c5d215e0c7431c8c1f11be236c9c688b30686085c348854d0d862a34549849d15211b0eaab87f70d85236e5718a7111b62b7246fc8df11ce187c59f95351519239e54995351689237e46f88e726762a4a473d33b151a2a1c6dd87f10de6378a46fcb4f16922a2446dc61f267517d61e586b3128242bc14482d70bea33ca46cc3cb06ee0be417d84dd18c10c761d8831c8ddf0f2c37742a984920aa246bc3971f31084e12482129177054483448a784924d02446c249262d21de1248d7c90e3092495e4867808236a21f2c3ad07c90fee1e283fa8f8b117c3e2483584da32ea30ec4310c3908de2d58236840f1564103482f84924b1a04ac5b301291bbea5986ee8cab158432a430f82be0c3a15ed0c3057920661d98b708c33190c30c4815873e418a184c3a90611201601a93528d5f16b497e430d84920c322c8c36524f50b16a79875a854322ec2b4429185f205f48b242278542089c14883ad2bd6089411082b5058a039c40a83c50b2e1624453862c8607144cb0d42c5a6ea089411083ad056a032caf5861b0b12088c2cd933b10e221dc1d1880511b21af43f290450d120b0c4468c2f10ce0efc2a9820b058e3c2a161c6cd1eed0a46150822504420a44af582b920720ed406586af058a0b0c43d42c58d5e032c41a82c3a9de3482148c22705420a441618375076e089411082b50196186c162839d0d7a1fc437983d506960d3c8dd8818858b0894110808b267620d2161c591058a205445383b505850b162c8881505ce20ba161c3b9106a0e6c0ee861b0446088462a87350fca1fbc1a583db11ce31fc3578303060a1d4c16182c51efa19b47bd459184420894045883c8523186c150829101961642453c61b00a641dc1118ccf19f60b2433688ec8b234cec43d80e710390a46150822504420ad415083b510f60ec4a9a8908844f0a841138591052220722c8c2a10446019c4788941075a235c46c42918442089404587df10f6229c11182212aae1fdc3928822844f0a8411381eb1079089e2cb85910b12088c112859b044e20d40f183b52bd618b41e582d90522235e3368cfa91130d948dd4843a3fa1d72045c3b501151da61e5876885430a8445f48119112526a3b4c223044a0b6416b86391b190a864218589044608943b48f352a5a3bf4150842524ca3cbc16488d707960b623b4c22510221da444dc3cb2b0d1da61ab88db012e237c3b4884311ae0ee41ea875b208a410466c88eb28f6226c488ccff1941210e1a5891110863534408491186a6025c46f40eb81d63dcc1ba86d111b2025a075c9110da2) (ReplayFast.packedGroup 6 0x16c61e85f51cda3a440238061010a118c37b81bf0a8900160168f43000a239461f806d1ea238742168254800b00b47a18005261e3bdc1978ee10bbe0b4c70e8835038e109422b8f5100ca10443b990a71a3a3db47ba876d062e0da459a816685a700b47a18005261e3bdc2d5832f1dc233d467b8057087e10d474882d31e420c9c4028d051cda0a5405f804703ea03ca21ac02d1e8610fc03f80f700c204a44d18255082e3d42030c0f7005a3d0c21f807f0af900160168f4300c238740028435087e15f6094899e886b00140308e1d2c6201ee0168f43087e304a002c0611c3a3ccc111802d1e8633d421284351ea2114c03d8f5d042606c477b857d1e42076c7368c29185a011c37a8ee103ae1c3402b800502f115f60168f431eea387474880551852341437b8295214e095c7b6857998963de221ac061084a095670e805b005a3d0c01891e301090186111806d008223941608255201e04d4433842508ae009c0808f51016e3a44030843484ab01b447282c1079633d44178ef70082088c0168f431dc24b541a182f9004e02dc12a842508ae3d4403284351d2202fc79084ed83b639b221ad1d508210956020822300da0be4013838711ca0f2c67a8cf724c615ec9fc40d984ee0202016c02d197e3dd2040c6311ded00e63188f0c805b3c8401c8ef70b7e00b48848081005a00e477b80d9045f0fa47ba40d9845e3d9a016c0391dee036474880811d5e38740168255086a3d446b78e1d1e1a01647b380850dea413c3e3872c886b387412a8f0d01023d9c757802d087246ba12ac0811ece10d412a8f70886b10d47b680811ece00e477b80d91d223abc95282671e661cc421c85c91182365221ac43508bb3dc47bc844b8f5e3dd221ac0811ece0956757802d00723bdc67a844929163d4445382671e661a9c6de8f5c8483112412080891dc206ac1978f328073036474880811ece3abc01c825508963db421a87b921764cc44098e6c886b3d9c22e8e1d1ece112424484348897387401a8f0d1ece00e4114866311921ccc85d86fb0f7211246348b510b8a3b84a4e8f7084ab3d9c12a90bb0f72112c22ec7d31ea1112e022845108090956998879d255639b206cc0811ece036477b85a504aa112c70e84511ea218748cb87008897095421280d91dee02047b3805526a2112c3b38e6c886b3dc42e2865d18d1095606c8ef701023d9c757803908ba3db433188c921761ee412a844b1c3909560408f6704aa3d449178f7484ab1724634843504a9112e0408f6701b23bdc757803911921ccc37d8663006a3c34990824123de112c7708f5119fa3d7222ec0d91dee00d478680811ece3abc01c845d05963dc42f282c10b6e489c73693310e661bec204800b008a099470e828504821d3222ec45d1eda489c736866718351176331841591920a7460140d981023d9c75780d9000200cc0168e6d1c3a10542df805119ea09a4036876b1bda217c7a88f6d0bca3dc466690bd0f9a109464240d98b7e01440408f6719ea036470e845d04d201b43b5885f1ea217940308f71217a1094907911f0eea39b43e48ded199a3db222ec0d91c3a02047b384159e1a482439e877709da18747a840d98b7e01440408f671d5e03640d5819f1e663b841978f0d24121cf437d8d9b1bed036667a8c0b1e1a42f406c8f51114e1134133822f8cf63d7206cd0bd084a4d6c37a90f900aa483a040ceaf082a3a44790845d1ea2020478680350f663bda040d2c31c3a00b402a92ef0f66012c77b8e6d053602e404080fd058230fc1378f330e6e34c4397935a810302e401687090e161c0c85d86f901b208bc0a3808088bb105474880611e4216c475787390bb211742bc857d1e1a00d44168ef68afb16c436f45799d5e1054748806108ba1ce42ec8e1d025200b421991af1e1a1cec46d8f330e6e36542be89630dee15e40e790bb1119236e13792fe911b33d4446473b882a04a470e8eaf0e763d7222ec40d19ea109422e84591c3a3d7401691af035a3c3404186f70dea42ec87c8413082215e4261888d80ee0cbc4468f3325ba3bda39cc415252d1b7e13892f28afb10cc88d44159d5e15f4038806900ea01cc7708e1d1ea23c343188ef7005a1b7c20a457d8afa3bdc39c8415882a3d7239cc57d1dee1ecc39c8f508f67113c85e47398afa3bdc39c8e1d19ea22347868eaf035a00b402c8437233d1ce622e90bc8afb16c42be8f5d08b2100a2beceaf0c623c3439c857d0e7638741388045015d1cee278807f088e06b44cf896304de07622bec4f11d5e1ce47908039084a11742278e1d1ea206b402d8bff291615f437b8f711eda42ec95282d50cd609bc8198f3312ba25ac1728d308e733c8401c87391eba1cec212845d089e38740958f51035a016c2be876790263db239dc7391eba3c8439d8e1d04e2043cb18473b807201fc22381ad0256022491386f71eda42ec46447399e4211648e58e1d0256012c91392ef1eda3d442d4829d0f651cde0d881ab1eba468c7574631806a3c8212acf5d231a3dd201ac0351ea2095470e86311e864b0c7b386670e723a442448f7105921cdc0908c1b1cd91cde3188f4304aa387401a8f510e723a442448f7125863d9c022845100de08a4127873711b611147ae473984aa387401a8f510c623d0c9618f670cce1144163920918361cec736874b244e))) (q (ReplayFast.packedGroup 6 0x1de15f8295007e4894afb8137014e30fc1e582c106862ff4176403d805a3d0c01d803d1d5e3bdc134807680f706ac75740379ef200dc70e802d1e8600147b3803100f6429c64084791cda4a2c7b680af01023d442d180b71ee217142f987b70f7a413c37d8c9d1d2201d405f80871dee08841268049056203cc79088e90f8e3abc1208f0c810f00b47a180871ee902de0168f43006e3874018807b214e00147b3928b1eda02bc0408f51091219b409489e2815f00147b386671e41020679080051ece00b47a180371c3a168c47e8f5d0e02172402d87b70f7a43e437d91c31abe13048f6407b9e421ee437b802d1e8600dc70e8031000a3d9c2d1920726423dc474884890e023d4201bc02d1e8600147b385a300f63d4479080370f721c0201bc02d1e86020401b8f0d00da02bc8fd8eaf000a3d9c2d190bb1eea02dc79981cd07d228846078ef6816f01b40028f6719ea439477b80430b7a567c42f40af806e3c3403d8f511e4200147b385c9005a3d0c1348ef7062a3db47ba80870f721f4a043d0bb057e0a548c84081800a3d9c01b8f0d1eba0204136867a81033d7403080051ece01ec27592c90cf501ee01b8f0d0fd201ec26d806d010e30fc0408ef7008659642a6853f021e085c48f8246810301ec01b8f0d00da021c8fd8eaf187e1fa426d8f21010239b401f853f1e664b54983408780f613c479080371e1a1fa40028f67005a3d0c67a8cf704d209b477b8f33010239b433380871ee2120426b80af0f02129423b8f7908963db2057c02d1e8600f40028f670b4642ec87282351d5e0bfc0e481f702cd021e0028f670cce00b47a185c5240e4ab43dd8e910e961e0c16582ed12a2129a040c02d03b63d0a03dcf5d00f600dc786826d1e6600143538f6680f73d7403080371e1a1fa4959806d044600b47a18cf519ee30fc1e580b1015e062c48f84e9095a12d40138eaf0af61a12030c02d1e86010446f403985f250da01bcf21006e3d440028f67005a3d0c2d18908806f18c477b8f21000a3d9c2e5802d1e8601ec7488489006e3dc4030865d007101ee0168f43000a35d47b340378c623bdc01b8f6d1e4200147b385cb005a3d0c2448f710cba481c3db904f0d1a00e66bc8e6c806f18c477b8043044200147b385cb005a3d0c2d180390be61ee43db90a7209e00dc7368f2124121f2c7488ee1024230b487a88e680c300147b3802d1e8656cc0908f211aea3a4201cc0051ece198c7904005800a3c3404080391c3a08bc01c8e1d00c23d7496d80050689018603d80611d5d01ee01684b51e85018603b80391c3a001406c8f0c80730014786802d1e8601847998039085a11047a88f5d1e4200d477b85b31b2d00e60168f430072237c0308f33000a3c34987808080730014786808100723b840308f33000a3c3402c802d1e8600c498782751d5e067c79080870dea413c46e8f751ee247749468e6d176a3db201cc0611e663d740028f0d22fa3d4403d80391dee16cc13a8f2111ba3dc42ec928d0c0e08447b6407b9eba45f47a8800523a23c32030c0051e1a01640168f43006202dc03d873d0df61ddc6b280871eba0694770917d00c102de016843f1e85020e0168f43080212d423b84791d5e3db418c8e6c80f70014786802d1e8600c40418e9100f63b846c28f2080f700147868059005a3d0c018808300f63d4404286f50e0e3a4401c8ef722fa01e47ae88df04420014786804d026a009c05b8f21058e03f2041c07b1ea2001478684891ee22374790407b800a46947864061a03e3d4201cc039000b00b47a1800504e2387421f802d1e8600141388e1d00623c841358ef700c21bdc85d88c9057e3db414a85791ee901860308eaf005a3d0c00282711c3a00c41378f331e4209ac77b82232642317c7488ee1185a13b2030c02d1e8600141388e1d04de3ccc1358ef7087e30ea02ac42d1b29001610980611c3a00b47a180051d5e00ec67a843f01063ccc61d8ef700aa01cc952963110e23dc403d8049291604ac7a8895908a6076202ac06101063ccc70e80051d5e00b47a1843f18763bdc2d9821319ea3a440948055133e25640ec81cf08a621dc7a881450092194c6c58e6c8107018470e832f1dc2015c0168f43087e084c0028eaf0076177c04186f7214e3dd48c0821b1cda477477b8257096a3db47ae928d08a63dc4a458f50843700b47a18d2929123bda109c0611c3a001475781ab033e1d34799406199ea20bc77b806104263c847488e6d005a1c147a1421380c239b467a882f1dee177c9528f211ee20a6c0168f430cbe000c7a884570425018601f8061005a3d0c03680051d5e12d47ae845f0a7e02c400285df03a6117c109d1811ee901860168f4300da0014757821303860182109c03f005a3d0c058845f00c312d47ae4005844633d467b80050982018470e87c500da010492b8f5d11ca0f2c2618135037a219c6868335004e125c825828f0a6e0e4c06481f501e901860308ef700ef4cf47ba406180c23b8402b802d1e8610fc01885df010a1bdc85382571eda1db47bc40618bbe088c0168f4319ea04d41978077236a3ccc10982c11dee01847a8917d1eba06c412a8e91185a3c8410d8e6c84ab00b47a1843f0062015461e80871cda1bd4023870723ea009a030ccf500ee084c77b832f1e6604d40168f43087e00c403f8223081a) (q (ReplayFast.packedGroup 6 0x13c437a44bd897a0f4432a86530e06153435347038a2a4fca32ac54d0df622f42ae8655097a15342e184f109ee14342ba8571116a20e42978417014a4c8c33784668df7562c32a46f98a920ed4378845d03f91bd61de86de8dc70fb41f98149121e4e9236fc3f307de1a5c9ee8555295d1a9e45a84f70b8519562a6880b0caa12f42e1850d09ee20044129145030a1a362968c648cab12f427885c2897b195425e86a70d1a1a1c27b850d104a329440046a7897a30bc32a44bd8d1a153432a880b07da0fcc91c86870fd613c4286878b107212f4052814102a207641b188a48d1b153432a83ed07e21a3440588690a924f6c84f889d019622c486f86250fda1df423f468d8caa0fa41e48c33100d1a26278868787da0fcc88692388cbb1b34a9046558caa24842aa854d11520fcc1f8865d10fa07743aa867b8fca48e232ec6970aaa0fcc1f7923b09e2085426688f721421fe49884655882e228c2a688a90a2a48ec43e852d1b9a4f5c427464d86a6206a30cc5bf01ee082c51887290d221ff4a5b859d882e474c991454d8ab218642a681df0c6115362ce81df29a21534392459d8b3a0fb41f781a3033e3ce47a384511c2519162a485708c87187c63a46198b8e16740ef85e50c3215d4366855907e60fc427b875512421f9445192390a9221f230cc5e50c3118c61f683f307e24d5230cc55d0ab216740ef83f307e215c42a487550dca18643f287f70c6217d41d183a910f2225441b90791a9621ca318c9290b9621f230cc885075217d61f983f10eaa52522f0c1df07e60fc42f045e583be0fcc1f88b270ab24fba2f0c7550d85172e30f8c548b8f077c2cdc5590b35170e1f683f3221a2c9a2dfc417199516f61f683f3096d16762ac84f103be166e1f683f307e24e643bd459787e60fbc0ba84ce8b130bcc9fa832306ae4d1a2bec28906ee0be415b90750092009a2bdd09514ed15e68229041122115361f883f30dc915161e5944e8a7f141c84a94310fde14943c7801a8a6f0ed4073907483ef01d43f1401f803e07da276c155066913ae023954502c913762af829707d5130e17f86371e6112ce1de839d2c860f54352939f2bf91296a318ca0892f0ed40ff447382424caa134c2690a990c762da861304050046008831c88bb0044616444b8022331221ac011180d10460088c44881b004462e43e9802231ea19dc0111df50ce60088f4c866b004473d40138022004a195c01117250c660088818862b004430c4301802224b2176c01111fd0b4e00888e8853300446f74297802222ca135c011110d095e00887d684ab004432642418022195211ac0110c85089e00886448233004408c411180220442112c0110b8d088e008859c832b00440ca422180221372108c0110bc1080e008833a804f004401340eb8cae19847e040978a1e590a040c5ff292d0046108809701d602041ab801081d716242cd86890b2e16241108f1f1dea089c14e82951c69025e10882230442089404b8203075a0a5406595eb0c36089c6698f23120a23c41ee827d0ce203ac99d8892844b089441e884d27ae21ea112c83d10f608441d4822501963484117c7210fe21aea112c22f06ca0892117c5890b3608843448f1f1dea39ac14d8226844b353440e4211901e08d4463822f044a08843ef88c307720904436808b117e0844a55875d2092437c465424183d608d441e88c6846b025c11783c9120a0a541138cd2845f22641128221045e231c04b8203075a032c15b861b267621b4073880e845f0eec11788bf046a337c465423585c61da4461422f873a088414a822718ea0f5c30d875d2bd6555c1da886c84370eb4ab3421387762352108c8bf118e0b8c40787df1185080e112822123b2025a0fbc94d1cc1008e6dd87e5208250ba00fc94d1afd00661d390df0c4a4ed2008c589002200642cd801f0d0e2d1c0114057a08241142ac8057041103f634f8697000903665938cc30fc902de9cf9638815f3f5c21e8fe4810f05bca4340838a3643a2040c3b3111101ee1a78de480c3411482094d100af4fac649403d847a364a01bc69727ba140cab6403586720cd41c9402d80ba02e43714005800a3d9c0168f43087a3c8401a8e1d005a3d0c01880610f7a1bec9908e910f72429c01e8f0d044600dc0028f670b4611949148489010a02247368f7100ae23647708f33185a01ea03bccdd07d501860308f6d000a3d9c0168f43240e1172030c0051ece00b47a192071ee200d470e85a30cc617cc2e48f5108ee0cac489403d805a3d0c01a8e1d006200147b385a30cb500d60308f6d1e4200f478680351dee00147b385cb005a3d0c3338d791aea39b474882b1230501860028f67007a3c342e58f21005a3d0c2d186630be6596c3dc87b71d22429c93f8f51251600043ea872c807b3c8401b80051ece00b47a18cf500da00f42e185c91ea211547ae806100ee3db423b8dc71dee09a442f85bd1ee901de0028f67007a171422e403d9e4200147b38667007a00dc0168f43000a3d9c2d185f325ca1edc87c84771af23db4736807708aa3d4430e8e91255a460c1588ef680ef00b47a180051ece00f42d185f31af239b497284730f72429c3dd874b21763c8401b8f5d08c212cc25a8f751d5e020c77b82bf046a292c9568299052e0bfc7708e910f6a01dc05280a9038e260c79983010405) (ReplayFast.packedGroup 6 0x2b4239bd09515611cce22a84908e630d54a7987a68db714349c192388afb23e486f44dd8a924d8c0fe8047099d05861d993630a9236bc0b084cf879a137405f90e0897708942be42d1878a0d6c49c42cd829612ea127c2cd0aa227ac1278991099e0b444be454d876208e417988e0899f0b342a889eb049e133c4c8436d877a0b9c81b8d4a859b093c4c882cd13d60db44be84cf87d2275c1de905311aa259a1b6c2cd13d6093c4c882d1a7ae4edc4b342a186a60a82166c2d1059a275a168c1f107464dd44e642cd849e2644b219053250507c635d90a3195d017602e80f90e3641240f8424f899e270416689ed285e1fdc824824f212a2732127c2cd13da133c4e0863b246650bc3fb90490ffe1bcc6cc89d702de1fec3a2854d078627946dd836d05a2093c67841f187ae0ea463f81f11b7604bc01986da859b133c4e082cd13ae0fce64b8b26859b0b344be93b913d615646f392830ad20fcc3d493a913990b3626789c10ab20f0c33d90452082328436482cd07520f0c0ef83c50e1a273483e94dd0fca259c3a9835d2ac91caea1787f72092269a386d441097115362a689cd099e27042bc93d88a9b133c4e085790a9a26cc3f290df13c9153626789c10a9a27b4173937513ad153626789c10af21f942a6897d0e1a2c9c4eb470d899e27042bc87a70ab24ee44f585691bce4a0a2a6c4cf138215e43f287191a423154065861b254e268a267c54d0e5626cc39889cd074e1c3426789d713460d3c12c8810899f133c4e6473193461cb6179835722611caeaa989a28e1f0a241e5906125e237c44a0826304491c364be855907861c344d982892a5e1b2431c94410e4a328407b83cb05b91c364be868913461c2682290410dff0964411414da08a53440a68ca08d131c643f2894318a915362a68689139a275c1e1807a8dc74ea43ae4689aa1e268a318c6cd1669133e84a90491bce133c4b345f5aa864f622a6c3c30a52275c9fe875b07960bcc910834b2b390fce1e1831107e6574a294c3552995133e4e6875d2a7a275c4e6835109860d6c4d1414d87ae0174a6e907d238a1fbc097814d07b605e4690925b0e1d12e639287f7192653441f9c69102de200a1f8c3352af10fbe38c87e51a7d0fb6278870a87af1c2426783ef07da248c1eb885d0a1a1b8a1ebc3ef07ae15642aa88b91296565441543d787ae0d2c1f783ed12460fc426743d787de0f5c46843f187e21d6c40d43f1899e07741f983f10ea90f5e1f784b9120620ac051854d1172133c1f783ed12460e6c1de81dd07e60fc43aa86ff0a521d6c3fe872b07ae585c364454d87de0fb44918183079a51cc0eb854d129512e61f7882b07de12e43ec88b8897309641f783ed1246133c1cd913110220bcc34443ed87de20ac26783ef0c6221740a483ed07e617d43c3850d097117d61f785f5185e22e2372c105209518c626783a907de0fb41f991c52a6a1aec0a089150fd60d8c3c5882b096e13c42848d91126d17860618026899f0fbc38485e11172133c27b947b1295178638483ef0ab21b9442e86310bc2248a372c50d099d18c638483ef111e133c27883f307e213dc4a58ca51172077c2ac86310dca05043fb9271192614b429593e28beb077c2fa470ba8de368a384c505099d1bee05f81d124a200fc013459d82ba4b2ca148335031202340e845978d8e1b2434886390b39133e2cb84ce8b8f0ed49e1411982c204622cbc5510b2d133e26783ef12960fbca3d85c711711b7e1cb870d07a91ab61a884c28d4f12b40c7815924cd1a261a789148d0f05f40c38334825b04b4082c10501fe009a2f2c3cf0222083a2e1c10528e116f643190948b371a5c35345978ad216f43d444f5829612fa25ec5210ae90fbe1f7859b097a13d449985090e62171c34444f589ee133e34383710dbd0fbe2e183ef109e133c9db88a8899f170c1e185e487df170c2cd892107de21f40ee814907da12f448e84f507e612e43c383f307e215543aa43ef8b36170c49084bd123a13d41f683f30d5a0fbc3ca878909710fbe2cd85c31242155425e891d09ea0fcc1f78597099e22a40b7855f11f51ab62a485c30282052c6d7890a8d4f0d4435645e58b36248425e85e512391a2644583e911691a1e1f983ef07e2155434b87968beb0fcc1f887088b37166c34485f48b37166c44286870b3617d427883e90b8e22c22cdc6870ab612f42cd88070d4e152437d459b8d0e17d4278855b0b3615249b2927127b615cc06581410d9a0fb41f983f109721e343c5877d0fd611fc30f90df11e5166e34385f509e2170c3968c2f0b3621a237dcc47106116f63c485bc8d0f17d42e184f128f6171c45445f58bea156c2b885c3097a24742a4873110f917d62fa854922e917d637d84bd0e161a1c24d8c2f1102077445683a90ab217d2385c6fb097a1a9ca1e88308df715d436689470d9a12f449785f10df612f4284892e8df70fb41f786fa8d0f12f42ba86cd112a1c2c34347318a121a1a396c1dd03be201c43e8c2f10d11c363ac84be8bcb13fc36f4411876a1bc407081fd01d210422e1c5c30bca12f49db870c8bcb17942e1470d8a12143442845e5897a179428488ac8e17142449f47098ab21d52383c4050806002caff4705a5b212e237dcf391eaa46cc7a346f5808a01bc05646a78936207a32ac15504d512f637d84bc8a9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154428285690f4e1ea482090490d9615442b386d315ea0f0444286c88c2f185c24e8ba71616144c43148a7935a0c0e1d3862506051b2e1e186ca914b0ea46ab87a88e170f042b3950321aa1eb438583109143159c28988950f5a0c44a81870b8c7203dc0b786910e15227e28988708d97105c2b090452082082c10480f702de491c8ff86390d9613ba44eca3d141a0f0444cc50510e31eb486a80f710e1225628990d48c2f2c445d683bf0a260c443d6816f01ee185a449c61b254d1c2e38592470a452246097802c911b0ee4446488f821a318a446c2e319b5222e1638f9691131bcc3f34887824e04ac08480b0910b18e448086b6910358342d247c9a0960e043e48c2490fb148c3854435a2be10d2360c2730b8112ee1d1917080e701cc36084bb27910bee14482fa897701cc20e86c109762136029884d06f521ee05485ff109d21e684a89b88d8301ccb1f86c090ef0ea40f846c180e64dd436048718c72491a360c5050c6e15442b482330f4e1ea4820904928f621c436083130f5a21dc1658f1e90ef257429f89b890e714f43e24871a1aa50b41e0898690db330480c48698aa607c2433c561187e0cc419784ee90cb18ec63b48638c765872133c3ad2809097634d955484b70974144826704b6321c6c9822d2a92089242fd59f10c92176359822512811e7e33b8675092216b420b841f0c0d04463da81108c2317ec10145b58c2217643cf43238b6a0c8a428c3c50ed5213e1b3828285f7098417d8501072510364418261081912ee32584bb022a4542426c61b1a9d12ee1e38289075a192c8a880670a86046c1c982fb85f6098c25d430d861a0ad241ec5ad29cd20e61c3813f071d20de82083c10d8d185e20b92990c2d20c69979138905f4254579482da0921c6c69093c68c2f1584416849123fe13bc34e8616905b105c9154039832200e2405c283101609ea415c28304f616cc93242bba9f60aea0d7d16d1bfe38340d78e12904f160494a482583ce42e240fd37d057119466398afe8c2f185c32845b9857616e415a45438a864c8c01440c9804e08b406441118a323192039c1110a0a01cc4bb947b1316154c69b481da56e372a3bac3a90ee9206600d90a5191d1696230804508cd08c632982ff052a08e42ff82eb1df23da43a485a5046108de11b8f44822304442789642846f42ec11b42bd880616ec15e45258a4a32ba407c1510b31202e2d98600900f059c61a8eb0900b141c50744818902135a400c801100a10ac79348059e92110c70848019e6e3cec21c8e0e8ff742f415c47df86ea4ad23ebc1e729591f4e0eb8c1103a51ede1b28daa8f43119c23185b108151de61da81fc85fb0bf4a1b472380fe06ea37ec1990322009a2f4c5190bfe02a4a9d437f8a262592189d09513110616116849680e7061403985670da6141418994750aa215a43d387a9208a41048248119192650b4a6886910c7205bcaae8359123e0bcc1a287b3187e4862189c5050ace1b4c646418580e6078c0c241958a5a4b4a0c2c5670da64adc0c290612ab9061663185050aa215a43d4904902321e9c82090450fa61a4420b94d1285a05bc3db407380e603dc2b386d3030a5572039c5050ace1b4c646841700e604420c2c505030a0652039c0f709e201cc1bf81958aa215a43d387a9208a41246508119964e262a039d61100e604462b386d30a0a3d7a039c5670da6557407b84f10232065407480e1084a159c36983b5098201cc0fe81110a5a14aca43419582de06543919643131504463e981110fad01ce22e82d31ea63b8c03480731c3e3c3c2eb87a11ab21de479a86fd062617a477c4119823218dc44f4119876a07e427880f7092e14b429581190aa215a43d886f30fae1a44277816f0e4612cc4c547d78aa215a43d393ad078625444c5411982b204623eac2f306911f4e4a895031375065607081948f97121cb05453f829614fa0cac0e903291f2629780c88f730a243dc47c7a31e1c2a3e2c48709dd1ee61da92e68df70a2483687b926da1bea3dcc3650472024ca2c47b583121ed2116c0e104591ede31c92188df7038401346a7876a14b4256849703fa03a40b4456385fe063e369955c8223158c1e7904b07d6063c0884185a8e60edca3a81850ac61e1c353905902ba50a429680e10df6009c2788075290e574a3dac17f004d195615a82b90b5a4dea1bfc78728e60dfca3a8185022609ac32a94368f670ed449847af891219ca3cec3c712711e5e00b800b02d11c46282850d14d51b7e1a6850d02961b7a2bfc513112108b6074802684570e6c1cb8ab082f308ac116857e801305e43888008859b143416646ef879650722f2c64b2a9d01de1e78289076a1e1c03b85e50222095c9b0904a80ef05ec0aa8076842308443c380170c961bba3cad37929b11e3e1ae91008f1b42dc5c14787876a55ea3bdd08521291b9e36790aa8aff1b9c2bf4777874e1dd62a881f08ee7187c3108b8e87cb192c33a83e50ced1dae35990ca8ed308e481c44118776209a1ebc549082100b61eb802c8ecf0f5c450400987ae00222bfc3d70afd1b9e1eb86e68eb30f1c1d68289238241fa1f2c61b00a616b41d683e50512019c31485df04061acc193474da90a2e0a313c62701de455492444dd876a13723a5c3a703e11d1610a8aa88e7b18dc7ad473ba9320f8a39ccbd71a72) (ReplayFast.packedGroup 6 0x4ce04b8215012e03441e385670dce1544150813301a2144c2a882a1012e0fb424f88550ca21cc42b448558542226445a46518aa20a8464f889917950fb62898551159a327c2b4873117a504ce9ba865081a30a8404b88a701a228442ca896481a30a8445389650542025c453855101a227fc12d874b146503461508097114e0f0c42a83c70582043c2b0864b283223641f690af08d6297c38d8a3328fe143cb1287ad06220344099802c829b41f40a687e4914f025c10a88e10aa2144c453856891330f0c44c48a7854201cc04b87770f5241243d38aeb212a53cc1aa8b768d9742dc32842a1812e08541504511814e04aa150c5110542255c28882a111c2127450b45bf812204a22cbc9f5115627ea288c597054214442a985bf0f4e126424e86cb14c520b6a8789f28b7f154c04b849d0ad212642788a63021e16fa2cbc8e1054201cc1e1859712b510763128af0854320b415087a92092107403995da85c3425457242a18f621bcc3d39041208a1074039809705425344650942d192605bc07b86390d220b842b386d3114e14dc1ce92d50696579a47bc3cb22650a86150841d075e025c1e387a7208a4104039856729a2324caa1816f0d220a3c043918f032a4462479c96d01ae2612150c2a1105b154465742a1883a01cc3d4871b2b92154c41683bb054120b620e882d00e6229a416c41d0aa61ea43d3807309324dd43658cab105923c608792768b730ed414480e70b7123b6144808a91d720940b448e98796078c1da828901ce41d42dc876b044a088c90d441d90ea1072472c3532bcd107624e88e5083a025c46f8b1091cf0404083802685f7092417d48e58aa6006c3d385670f8f41046498691285a18e482294d102de328407b87c7010d08068208c930d2250b431c904529a205bc65080f710460f2ca79826104b2550ca3e836906f20b4c01c8335040214b4295819509de148c22a812490fb0a2444d4769812e043c2b09419046f049c094847110f908c63698f2305fe194c1608295051208e41d8823105d61da477c8c9b046e1d22470c09711bf043c3258129024e2364a34946711b700fc058489f821e542229bc369143a3cd220ec537012e0f1c44f841d21550c0614483008a6f025c1e3889f1272043c3259231248e04a416d883524e1096e14488d106020f1c49c90ab075e14dc12d866d00cd2366087924691a3039c18648cb8c720fd2461c10f0c9651a43cf48a190421e9c3d4904921be425454b835529e5227e04b8567113e1b3c9e49397075618cc7b7861f0c4a1964a6e8aa2913f025c43983c7021e192ca3e8895824e04a443ec03f01e521ce1e388718512515240bca23207a2932402d383212908362b084172646491c2bb820c8c2f026c095420d8a7a03dc10687c486ff30bc50b432b813609fa180c3af01ce022c9ea9656812f0c0404b87770c2d0c0e30b837f12f615442b487a90e36205a04bc301012e0cac5208551060519465808c9f14f90cae04b8301185e0cac50883ed209242549ba8a4c86571544617832b0a2615a43d49049212a4dd4580432b87822282181c5130ad21e9c3d490452082412446194d1192642540b7869110062e7a180c32b06021944181895c8ca30cac18083c10b2f15441d390df0c4a1f94b0d904109e2165caf7432b900a025c1808c2f0ca20f0c1954805812e0c0461783c1065715441d390df0c4a1f94824961b20820fb4278859710090c0624c830100e626a44d7895b0782158420b80730a262254a8188710c721a444c28543248e4c8c2bb81e5032e21ca180c097065630bc18086518aa221f42b488c30f510c06617849907860fb46ae889f0602194244fc3c3154e227c4fb432b8656025a180cd0901ce14bc180432b865612641e08651985e14142a885690f52412484a865110e24dd45724651a6ea2dd2195c4990782232c68480e70a5e595c093812b00820c0407f832a86031414b2b812b0082049c03480f721aa1eb431c9323020619440098300919714142a884990ad21ea46ae8c2f0aa215a43d49049212a232c9ba8a76919715442b487a7208a0f0486a86392a061a44ae58ca102de03dc92388031559231e20b808691874124a3d9375105d23063158ddc900b143c40248bf87520e8c53b48bda1be28e245cd15f24c9021e82090450ac251aca688c930a7a021a43ec51314111c2e61589728a2312744b5409790fa14443858875012e297a45acacd093e2b02064c38f01910fc600783f0886b466421a43e58d9a0f92459c3b128051ece1b287b289eb143427a483b89f220ea458c073049d1bd622886f488e701a423948ad8512307a1bdc277259d0c3683f8289078e0dec1d6830c91530eec627489d833a331a19dc3b10675196e224865a911f297c24f8a688aff15fc53e486387720eec57d470b8e1621d4288470b8932218c43e8a3f141e1414385487d8a220ef42a896430d8613c4820859690c71444447807312b622344ae461780e626c2150c39d0a260a82288c61710c622745d38b0b14ae2f6c28883bf0ace1eb418880f702de2254a8186390d2221f244ec8630c2e1264584889d17490fb62a987f70e4a1ea4649942d29a232842b486910c7205bc07b83ec913b126452a85670a2620843d386d30af222162918fbe90c7218c44789d490c7185c24c888f13a5185ea3d889d0c2e)) (q (ReplayFast.packedGroup 6 0xaa60788e6912aa035c4ad419785522594154896b05520c340cb83e912ad065e154830d065225744aa89570752594cac48555032e093a252cf6f0f463dca186c3290552187c4ae830d285d0ca615484a50652144c1eb89568d130b445024513842a27c2194c2a9094a41fc4268289078e187c1d6933b12ae032cb29909b06520ad2252c289078e187caa1837f8fca1ada154d3db055229a44ff837f148212946178a10894b50bc3fb87fd0e361ca42528d2086ff4f6c4ff938d29e22842154c2a906fe1a2452393db0a2641043734513a62229b49ba85128dcf4f6c33d8a028d134f6c501938d29e2285a154d3db05521a24365cc2f13e11a262e587ef07b631fc617815126ea282a154c2a90c3e4f6c2ac830713ee352c186d3bd0fed0c1e2ac861f0752172c99d95890fca1fbc0698845208a0f6ca688ca1112231fa154c61f00a64f6c1d683c705124e3483f834b060e27c41d485cb26761fac065875121360c3415a82a914150c1e14483c72a8653c43f295370a5227e2154c229060e0aa21f7c3a91e4615e41f7438785ca3c6a191c81f070e0c8a2cbc3b10fa20cec3ae834b2b9916562ca859712c1194611686f08b2f165432885968b2b165c2ca868914b6295c9ed861f0c661b2a344c5970b2a1a2453393db146618cc31086cb8da23dba344c39d077a187c6dd963d18ea1f943f882e70de60f541a586892b1653cc50a93db140d1a2652293db1455165e2ca8a6914ba29bc4b5839d077a4f6c51c88bd0c4a1f943f88c750de60b8c1ea8a4706964e34a798a168b2b16542cb89610ca325941de861f2c7a31d44ad82e712ba2564aa988ad023a255a2cbc59714b6295c4fd85cb1a4a1f9451790410ca228349c6947b147a4bb452c4651a08242dca178a3c8b2f0ef41ce859714ce58f4519865114224e34a3d8a4114ca15541b64651873a15641b68a412aa6288a2cbc39d077a187c6dd963d18ea1f943f787f105ce0f6c37983d50696562c32889f10b2e27dcaa989f28ca34cec0f780d3208a1944a798a0710fa2812328ca09108a16fea68889119411656534896b0b2a562c50b45959406349451c8a5d0b2a0fcc5234595aaa628a2289c4c1140621840a68a5289fb05240a58aae8467025c27e8067003608cc9ba8be289fb006c03382330aa22f3c2898c70846713f434b82328aff011cb13447588f211d438242df8e320b7c38e45458fca4fc43f542df8f16077416f45378c721512259c35726ad125e1aa929e87db0d444e3432986520aa21e7c28f11ed0c4e17983570472529c18d430381ce0ed499a849703f2170c2988159071e370a170c0e706ae08e48368e7d05160b4c047825f27ed0a8607f829680cf019c00d851307a20a82099d1592a4a05a2033c01b0266019c12784fd0543159c29b406782660a8400d824f0aa213f42b487a920920c0c03395db042a1ea482487a72082437c98889a880cf093c27e824f0aa215a43d490490f4e41041e2893926ea1a5c3cd9311000a18e443c833100cd0a8609982a1062613f42a885690f5241246ae90df12e10a861708313093a0a844c042e1862613f417085510ad21e9c3d49041216a357498889728627006c12742e18036093c27e83030aa215a43d4904926ea0c4a099c2e10266006cac5849d16220c0c5f542e185c204cc1e741fb821607ea1e7c567078a1b9a170d58b0036154409982e106060f3c24e8b10879f13f42b487a90e360c0c24e8a831a724dd458342e185c212745f542e18a2615442b487a70f521c6c82482e11646172c53f42e1a0824114a688c9302de1a44401849d0e71083e31c923083f70f34825820f0a5607ea12dc6470ced07ee2e1818d066a1f74091804103f502460848091024904ce1e78215003604cc1e7825b0aa2144c17088e90a2615a43d490490606437c57342e18aa215a43d490490f4e437c259425b84b6042c3e18ce30a5649c484f8135066a01ac094425b84b615441f684fd0ad21ea4824830326ea437c17043ed8aa215fc3d4904904b60fb21e7c56700360f3c28985378da621aa1e7c133003630bc1e7855109fa15a43d490490f4e41041819375262220ba1e7c551079e14dc2bfc5670e2215a229cc1090b7d14de3d4904907db4dd486f909516f10f3e2a885670e2215a43d5871501ce595c0a083c512720d2c391812a826704cc00d93d70a6e15442898abb07da15a41e7810b0f4e1ea482090490f3618e485796208a6f30bc2a888730a6e13f41818569191629ca29bc8a114fd079667187c30a7207943ac44b38f1a2c321f6cabb14f20c0e1e18cea8267006c18181330aa2144c2b487a7208230bc55d931115490c0e2a88818854322946414133826629fc53a850304031a5ca814133878633ac55d8aa91042144ca8195cb0f521a440b7904910061cda068c75b0d1252aa00dc2a10036034452b8097873a12cc469875c803721d400d82a101a2275200dc0970b2a03441508b0b012e154c06881330ace08043d3801a826704cc150830284630e641cd8a9c826704cc2ca809682670344150823101a204cc04b82a110421e9c3d49049216e21d45c08be7210e2ae2099c1330ed108c62bf8b0a8267025c85a855100361e9c06885670aa2025c150813304621b2a099c5670da633e495b90610a6d034609982a112ca04cc04b859501a20a845088899111d) (q (ReplayFast.packedGroup 6 0x216682088ae90570964051938b20f60de41b383c710f620ac16c48558d9e5402425d09502a24242422c17d2a4921061dd963c854745ac151482fac5220b621d8445088e38e2411cf571c2e06b475448219d4a3a6c0d38dfe903f013c204407980f2066a40bc0e51ba1200e5ab833e8e1f2d343878b628e23067438847ff8bba12423f3c18702fa08823d7c5ff0f5e119218ac315046a58ea3e8c0a502551f1e0e780a329751f0e3fb872512210fd632583f48f570404a3e43fb85c62ce20a2c35505e6575430181450bb60fea3d1c50d0d611e4e05190548f1b0e94a1947238a061c8a388c5030e211da61a78b428eb30d4c1ec428b9a8a0a2c0ab4117814a045a391c697273a4c4207fc0ff0146055c0e7412f86b21c8a096c12f021a039404c81228193039c082812d030203223abc0e7076a07e40aa87870952048c3848109004d1d060878944825f30cc672838102f6060412b822127f1034e0ef839b077a206c3ae83730ab20e6c1de881b279622a42cc875b01a604bc822802d04151ce69c793df11751cde3c588ba820f0964a5e88ad06be041a398c08d004d1c8e179949e820f041c0808d0f004d1c761a787e682af055c0af80268e1f0b9c59c470985164fe2382c51929851bfe0ab8026843f12ac27b8586843b087410f87528dcf155434b84d10f261aea365c3c30fe51b0e1d180b68d13155434b944309a116fe20b85771145165e1e1859590b24f72289c221257e04aa267d42f072e0d3c26744dd82125182267c8890ffd07ee0fb849281831b34a914009801207ec16180c0894b0d6c880431b8d2e28d2161c6cd07c618dc16140578cea19dc3ab8576801307ec060800900ae0c6c252884d099e42d450644cf85120f2c2fa83f3149112969c68a0d05120f2c2fa92f1149209841d880110e1d0fce1d8870e863708bc85a895705120f2caa186c2845f0a241e5945480af07ec004805712c208bcac58a0c845f28f49ed89fb10960ea48e286bb029e1f948229041194203e4098405783f60024117895900ae0ef44ab84dd12aa42044af82392aae1fdc9ee82a1a8f6093a02bc3bd07e6231451d83b104720bcc1ab831b0282471459389f70fca056482280572442328412f838101ee08b4a1582d2845f07ec004822f05420ef49ed89f3140a51eca20951b14490ca639a847b27950a861f98a1a845f0ca41ce84a50542032c11795ec85430ca41de84a52102133c1508a3a899f4a9c2a6861b06961cd2150c3bd2102133c1a5854d1416157c1e6812b024e0fac04d82a0899f0ef4840881b0e6a1d6c30d9041254e4c44505947b149d12969ed89f1061a03942674329a7b60ca446283f314760dbe1ab854c86530e744fb81ff992e1aea098d311065100260fd800903fe04c44b241ff83fe04c44b042a586f20a3c88c41ff8262256c1de813110b24f74127895903fe51ec4ab41ff8e121d6ca9e872d12bd04c6098938d1422295c1de8b272b3a22dc3f24131826228bc9c68a0d0786349486f89fb0fca152482290411942208c9ee80f714b2049c09488a304b2098407180b0826304c49c68a07118a28b43968a1882634e3409886252ac634943f289f1208a410437f89f282630e649c68549077a437c3f287f1208a410437983d503fe0354a9e813083ff041c6a08129140a01b44114131869653cc50540d5876636bc0ac833503fd002600480d512ba2584446895a8013002406aca571466290417190f3218d00260fd958b001228f45158a09073a0ef431286bd18ea349446287e52b2e27dc51d83570a9236bc1d9805702b24d8c12f83348013002451783f3140d00261d38625050e22344258a0d03be0efc86f87e50fda411482085790ea61d0ca688ca127ba0a9409880fb01f2035400441fb83f60dbc617896886df07ec1b78a15074602dc84a8a6b0f8e1f921b7d37514a107ee53380c112d20dbc0fd90b514b628544628a5111d228043698cfb0b2d07ee1b78a5b146e349486f8a010fca1fc437981fb142a22dcae643efa49a502a1b7ca5b148a0ee41f784a5146e0dbc500947b14d64f746ae87f686df296c2e3851302820dbc52844a594b6223452243ef94b629141dc8a15094a28dc4628a510a26280436983ee8a27296c17091932b3912965228a5b2bc21d6c82087c7262229aa1c3c493092211c420d82d2846f08dc2494329a9a2328409780fb00110c360868126860f27ec0a88a48832f11a42ee84628183065c06086ce832f03045338a6f0c3e53240608a6714de187c2ca8197166a291431d84a4832f03042ca9523142a299c5378a0129e20c1a060c595032e18cc0608a3312ca29a431083a7065227fc9b283e9019628442ac874114820f1c18687e5102a205a194ca690c4231543f2830d070e2902186d04114d24e342898a10818316540cb8633018228e445e86251a4a1f94501904520820fa450b94d1192605bc3488803055318dc7b540c1832e18cc30f830d055215249b283af07d2446406580c10652256c1d390df0fda1d0ca0d895c8653256c4ab90df0fca0f1caa142a98c3e0aa2186c30d07d2187c19490df0fca410434485139e36197ca16432985a22862186c30d13ea437c3f29041065227dca1786ca86534e3441689f0861b187c2e58d252676034c3f287ef208a0f6c63f830d060e30bc503430d90820b049c685bf140d) (ReplayFast.packedGroup 6 0x82188c311157e127455c4311862220aa41bc8610e1120ae1d28a83093a29f2404c35f101120763e885390441202683494c702822adc0e787e70fa11f3627b88088f8b0e8442547a386a21e8a3dfc3cb289905161d58144879f05741e747758aaa511238ec3970e390c0646883008ec3141453045c798da171a07fc7d901fd1d2e1358ba28e130bfc03346eb81be1c22119c19d046515ee2b087c4874b1f640c14371a6be2ac20a9c9e91ed90086010815306e2379c3df43718aa6060445a855310ee2a5a0f8c1f12275054e3df8de720a61dd4010c7bf1bce054c1d280210aa632bc3d3904106e2223a1d2c15320a606042bd4371918e1e9a010c7bf1bce14140a987bf20a606041b88021074a21a44c481512472207445487eb049e260c3768367087a1aa434883c50316544ca0240218f7e414c0c0896d12ea42543f2904107864f74649835d078a093c348818b00410dc64bc898d13920e940a883708af72624292896c853f15ec73a829f1ce115ee7c588971f7515168938d2087e30fc40ec44cd8316045a0f8c37903e1054e28287bf1bce054a1b8c55310f615a20a9c7bf099a0d9c1e28153031650141bb83430d22308c26680a30f7e0d9c1b8815320a606042a2839f03160f14a02882b039e0ddc0a083430d2215ec84a87ef07b646c40f9457b8af629d43f28551106d15161b388bf0d7615440c583c5280a20ac3f2837704d641041a183c12709133682987bf078a054c0c5835d022e4a4c1bb83430d22308c0c08ad7117a42543f586ed14e21aa40a8843d115112deac981ce86e31efc2b386cf2ad107c6087939482a7054c45b87bf02a6414c0c08de703e2154486f87e52082437453f84ab27ba0dc42a2417785a22d820a9c7bf1bce414c0c081f10a4a2b240c090530dd607c4329874b0956153c1e196390d2e1fcc3fb87f902a61e2485084b7288a13340bb91e48e97153c829874a83e31d841d281f110d22c0a0f8c54f03e11d864698a768dd7414c0c086eb0f9a149453e46eb8dd6154c46983a50ec215a2469cab1074e02da375cb07160618842a786ea917b54d453d47bf812e06043df8b7320a62b9c2a988b5874607c22a2c54521291efe28287be90fb19c4a9d47bf812e414c0c088b50c6e3d6c3df851910fa22de2a988b68f7f025c45a90530f7e22de6458568916b025c829818116162f0c3e6c553073e07c23dfc54f0aa62c32221c4430f7d19060c590548c1f062c3c9446d8c1e190423687cc9157314c3ad48a9a12a442c25f48a7a9f21c62452d53515f90fde58383f704d52286a728a78913305ac0f392148b0f187c5c0407b85c601ea292d4e50e361ea428285250b0d21ae1af9452903b13cc5be459da1f652120c0c2ff0b3a06023a5c74b14e504061b282f304b252f49c09571004e04046db43cf87660d941e7878784924a7a2cec0970b390f3e1b283b305e652f41e79381251e009a2cec59d11411dce3b98b968b3b1e1c03e88990b3a21ac2e3c3590b8d167644c84f100fa1e1c2ce881c9133154c03e85690f4e41141e195d329a21a440b7891e911f58e41274787842a01f43c3888f20f2025c573488f8f0e01f44399079012e2a623c3c09700fa41e43c382150aa2226240ec72d103921ce2a988768eeb1dd4539481d90e6085440e888f0aa6262a450c55100fa085483c88998e962b9a439c31110e522263698fe290e708544c1481da0f201f21e7c1e9079d01f603e852985fe06042b385290da614a440e473b80fa01cc17f81810ace1cec95b90610ace147c2828ce08f93092447b407d84661f2400d850500f90c6e00d886110e501f603e85510ad21ea41e190492ba6521418d487ba9c61ea243cc43320151bae37586b690cf010cadb48539d6206ac70f45f98bf217f4101423f847e534c73e45a58b4a4f9a3e4c2ff042a06023bbc2d303f10606033818104d51cc62ff846680cf4dd4033470581321cc21f8c45d03ad01f63bb8a0680cf025c03e870503062c34033855310f6093c63683f080cf019c52c470580fa060c58d8be30623154c3e4407d911201f4135850510f101f6135888900fa154c00d88670a0a0efc3d6831101ee05bc429870509322ada433c877157101f600d807d18da22c203ec15d077e154c965888f20b21674a14852d09e20cd43d6808d031203dc0e7836510ce01f2447c74b1359222604b81831616006c4c5888914f22c2c28288529113167428c887d89322c2243dc877157521e61ce868e90eb02fc01348738466284a42cd59f26151a3e1df868e8f8f040c24743f18e962e0a135c26b0f8e58fc1f8426b84d6060c57985530f922e6a3e3c26b0f8e2d923e4c39d03e11f1e0c18af30f0f154c3a5468798b258da2e3c2f307660574a1485c38d0e1f1a135d375012e14140c183f10b8e154c2b487a92092170c1358c6d1375171e04b8af48acb316463343f187e208cc51d43f1a6ea0fc400d85648b8748e4552426b95ea154c135456584662164521426b96ce07c20c1d053012e060c1358c2f07e109ae0c1826a87e328f40338ba684d708cc4ae4201830222c20c1d0532b16006c127818189e608020bdc10d0aca30cc672837502f6060419a83f10f9209aa064c5c71a121e1c0aa852f019103fe1e682f328ee0d640c193090b8603fa42cd63710b21e9a435c4fb049d2186b1b951d0f4d)))) (q (q (ReplayFast.packedGroup 6 0x196a264c5491b5d11b600d807b157a2fa400d821f178d08ae39b87ea817715541de81dd01a23494822904129a23284649942d0d3213243aa80bb08d902be2ec87be80f702bc06c822b2a720ef403d8aa9189a2a3a115cab11a4a2f3a107c0a50c1104b604c854e815f02bc096822b077a420432986d1212a1f943f890410de6083c38e874514fd083e00d8acf099e2aa4a169173021e083a115c34f072e0ef434b876327ba1fdc3fc90490dda1ae433186aa815f02bc115801b077a33648408ace8457006c06c8bd4815f02bc096c0d904562de42a2812d1605151635d87e5192e42dc5d040af815e0ef466c9081153d02be2a28cd9025a0d3c1cb86372a7229fc35d87e50fd64104376942d0c7202bc2a88a8e815f13c428d86b1158617bc3398a8f21860d7c0574551a8ba1f9c3c94545869e33642a2454f844204aa2a2c80f15a10dce108824f28ea0dcca39453f803642545bd452990da33047f286a5204d141e7ad85071ec9149624e84fa8a1f006c5aa45078d420012282c82f105a112421f8ff889f718dc7f744f380362d3224fc01b15c1127600d87691699126600d885487df379c13542bb8ce20aea1e7c01b139e264c3bd8c9284d7063c119c54904224efc1274211842209ac119812f879e04ba135c211076608cc144826a86771b2c4c4421184660fbc10883af20f60fa419d849915ae2ca42cb8b3e893308cc1f78211272641fc0e5914c84230cec1198211093212741de821515ca1654580449d8776272c2ca89aa89330844119833b17862dcc10a859507862bf2108c23307de08441f783f38da2508219dcde719b208cc1f793b70a920fcc34b83a306762b9c18384f70dce05042ce816f03fa0d2c1bb8c7d15b10fce11983ef07e658e43fb904921de186c3fc86ed0d2e152487484f10d5217bc91643f78d06192434f43f38da2557219dc3b5067607f21f7c01b139e379c66c823300361b0c9d543bf89aa121a1c8c2592a190dc61de83ee846708cc1c8943f077e0fcc1f4939306e22bca1dfc391287e08cc1f983e9272605044c483bf0fe50fce1c8943f046603644e343a589ee442c8334391a0a6379c033839d00360e421d0c01b139d0dce1ba8fec8467414c66c83a106e64ee411943a18d862bd41e0877b27b90dce6f38372872302dc4c9437380361b0c587431b8c42161a119c233130e26542aa877b1a9508ce119831b13764e4c1b8c1410d950c6e119831b27260cee0a08306863708cc4ed8549212a0c1c3f681410e86433c0fe80cb076a52344d682870f490c1e25584f7286108ce00d89d9078a20cc4d241818cfe12c203bc01b2a01019e00d89d8805b0dd41f5401b803614a40c0402187e60e4419d401b80ce00b4010855100ee206400d8306805b01dc28384f3005a0c1a00dc077005a006c63c856513110086010807712e90086119802085f748fc4c5426b83c605741ac87c9253d08061da81e30401060e14483cb0ed6088c0c1420198b6192c0c1c28907961dac847826305f6089415b402180ce008418380778aa222d2010c01b004200b403b8201030641e434389888307006c010807703c6159c369802d0a9e008427d85690f4e33ec0c142018b7a00b20c1c01b20824184b1c8988805b008401688b08037060c0338201003609ac18d853f14110c6e100826b06e20082100c01b04020f0418d42018402008200dc01b0d0e093a039c13902d1006e00d807300410dc62de88b0862353744c043078e76257a130c5df068908be035819a82871ed4a1c802681730ddcb11409782920c1a03ec64b07ea043cb0a4067805a019c2a98097003608cc03e88b5149d025e3438067805a08ccac5807d1416006c2de8a12805b00b43a0802d014a0c440338553025604a406580f7012e09ac1df8544812f229c9c74067804258fc05c83a5012e019a05cc02106220bfc09680971149019e1358afd078220da016c0210ace00b405c953f00ce02e401087d902860a2401483cb020e4bc4131826100224cfc2fa83708263199c7b440b9804258fc09880678042019c01685672a7e019c016849f0fb20c4443980971621019e05c802d0622143c1d288730aa215a43d886f30f4e4104117953d115e019c1fb422f9622219457a402d804208bc010963f00590dc604b8bc08287025c584402d805a04c61d28311212e218438481310a4a2f04135839b0a0a1a3a098d09710c21c242928afe805b0084117802d017358fc010402d805a159c36983110a1e09ac2a88c770ad218e43d4867520924f3a016c021025a0c4428783a103d607740ce85510ad21e9c3d487b1208a410438d86f3271e58cca9e8033028622841e18ca129a20dcc05c813100590c46010875709320084052812b01ca037c40e8111025a251407b831114fa4d7c5644311804258fc0108311025a1264052894501ee08bc09580e501be20740888371093a2a9455d931109f61fdc3c48808893b0c4424c80a50042251407b812d045e04ac07280df103a0444425837180421eb41b88a770f6e29c21b8d46d093a0dc23d6c3bd0aa20e5c1a7959b0f9a29fa24cc021062204b4117849914f64ecc545958f01ee14143d64499804204b424c95df14fa2a34ac780f728da58fc55c484bac7e2a2219dc359067520ae873838c86230084b1f8310822312b4088449d89f61c22188c3110eae) (q (ReplayFast.packedGroup 6 0x340c3e6412d876208e43db812d253d0876179821102ba0ecc127929f2922062c8628345039e1464b2c41a986a6019cac586d306a60d4437d819d107a08740d4877b29a248cc3928639209219d430d8c55044106a60ce883d06a61dec36983510df60bcc1a5816f035205d40d08c7d0f62122c23687190fca0bb2236c579118e221210ec3530ef60d4437d819d107a1cec10e872d0342122ca1787f70e364124176cc7f044317d417094850d1d08761a983510ef61cec37d872d246618ec245420b89e61924174856883e71864277888d0be905fe2d885b70cf104b60ae81410b2e1f3417a8cd707521e443c587210fd607cc35f80cb112500ce1d485cb119a4cec3f28033208a0874104889104150446b1f812d0eae11b40bf81110dd604a409581090442055c0be81ce831347fc921853482ff0294051808d0dd658fc254812d08da0bb408887050a3a05f40e9412d82221bac096870525961492096c6eb022204b4b1f81cf025204240ab818e825b1bac0c487b502fe04b2088d63f022121a6acf918082231d5c088835908d92176144810f07960b5a3e5c6650cbe199c810450f8956187c27c4111822206240e0817f0a9d044643481290212153c08881cb007104464348129021204442a784ad002204ac07381d12c16143c20f885c8a1f12b40e5854b0f9504461af8869025204ac07286eb0212009c088850e90d3029405186eb0e0a02348fc80388a4b028cb1f86d30a49143e2b4964d0a1d2196080859090c310fc68c46cb833a07aca95425190ca2f5c3658251160e218455a83e901b22f22432c25128f62c1a430c85727ae294a42bc6cb04a24edc583401b803646223b4c01b0ed11c3e00d870e87f7006c1fd40098036002242ac01b186d1dbe00d876e90a7006cab7484b80362e6241ec01b232520de00d8c269067006c50a4829803620a2417c01b138520b600d8b6e903b006c57c481980362912251c01b0945202600d89ee8f9b006c4f344a78036129a3e4c01b17291efe00d8b208f73006c56747b380362fda3d8c01b17d11eb600d8b168f53006c54047a780362c723d2c01b16091dee00d8b0e8ed7006c59247638036264a3aac01b14b51d1600d8be48e83006c5ef473b80362fb239bc01b16f51c7600d8bd08e13006c52846fb80362f1a365c01b17b11ad600d8a6e8d67006c50046ab803626d2350c01b15dd1a6600d8b908d1f006c5c2468b8036233a343c01b144d1a0e00d8b5e8cff006c5a1466380362ce2324c01b165d186600d8aa08beb006c55e45e580362b122dec01b1595168600d8ab28b2f006c4bf459180362a422c3c01b16b515a600d8b628acf006c4d244a1803612822b2c01b12d113e600d8bb689df006c55544b380362eea255c01b177d122e00d8baa879f006c5fd438980362b4a17dc01b17e10bd600d89e0852f006c5e6427380362ec212ac01b171509461288bd704aa4e2455a425184aa094455a425593a2006c5ec85491a1218cc32c82a884a3006c5ec855b27ae48e452987e50a2e328c29693be83b721140b540ed8ab21862050c369143a227475040178016005c42b403d8a36075a015c8ad023a03b4212803d2a9e179423a83ad051241b414a80a1005609e413980a7057248142db81db084a094472f8f131dd211e41c442518cce26544e8823d918a276a0edcef11e32399c0ed8f3a8057028412c954f007a179423a83ad052e0abc13a86d11ed2387c7378f231e1e3dbc2d0802b0cb502860768259047a08ec050827a847b096401e954f0bca11d41bb9165076a0eb4144906d115a08f42b282b90da209dc128801b00121a2c4298f34847b0f2c12c837706820eb4144906d04fa08f48a986d11eed03b601e85e52a9e11d407688ad2a9e122412c82890236226c11394bd015a095413f82af217a007c40089dc81db22b4aa78489007a179423a83ad04b208ec15c92050b5a1b44076429789560ae212ad54f0bb220f43004251a97a089a076cf691ea610c477c8f691cde3c8c1288f0e812f387c0cf8eb0807b22b405f809703c60ed407684f9007a060a076c3cb012e0ed414481e30ed61ee407382f5115a02fcaa7825901da0b4436882fb052e01c40cd82f9091209541c9803d0b6e37246d68d51084e467217dc259079612cc00d809705a2039c076824f05ea00241e783d705f63364aa98988879f006c0338cd9139d088e36893930d9d03b61e58259012e1ee445680bf0dfa12cc1da80e705ea553c353951928f603b4111827f19324c7c245848909de1c0c34883ce8447025c1e583b50512078c3b5954f047a0952076c097076a0f2c14481e30ed6553c2b2803d04a9025e456810f115a03b41d683b1055a096419c827b0bca025c1af834b0196088c00d8975107e002204bc9772286011c1af86d1012e18dc7674339817e0484a944223877a4f2a076c8ad017e553c14483cb067213e415b803d0092088c076954911cd13e630d862b00a6060a19cd54f115a0964144810f017e342caa391432a520ce411d84aba40a16b413f44758512556c83a426b8a92416413542df829213e4255855703be0b7c23a8f8e8acb16b490245538d661ad410143658b6642c2145c239076241b4145929e861f01bc21142f787620d94a98830f0b2217dc17b822485eb0fbc3d982f50df515463f485458906135a267c0310b46) (ReplayFast.packedGroup 6 0x5040dd8251074642543f5878b05520bb405b83b70c4a1dcc4518cd7171906ee0a9835b060221b40dd83a303e220bc366815306b60c04319834b26ea1ae43f586ed229a13c431b86b10cce3f1a0ddc1f1105e1b340a9835b060218cc11193750cb23db40dd87e520820d6c9c693750d2e2b5c2a4835b26ea50b431c810f02520b6c41a88a3168106ee087937503e220bc0a9835b06021b3432c86331eda1a5c439938d0ff2088c0a0835d00121524094807f03760b6c41a88a3290a2de2439c4f10c8a1ae42ad83a716f11fe658090df15c906ee31c834b285a1fe438a81ba907b1eac0879151112920be0a9835b06ba4dd459a81670c6e3b3c44e8008848f091c86d804302550d0662880b083e3054c0f88b3506b616420f8c1f10ca61b3a0f8c15306b615a40a9835d26ea002446f812e82a707c405a83cb22760ddc1a082d5075a20bc41e86cd07960d0412c815310cb2194436c6210c3e2cb2432c3b70c4a2cc20a9c3cb0682096449c93750aba04a40938895007e030c2478d490c6e054a41ed13b075a0f2c1bb834104b224e432485911a4a161a417c66d0c65208639b85a11a4a1c7240bc5dd28c9202686895d68c23174490945f78bee18423fdc57722e51fd631b8167186a3aea2ccc3bd0782122a27dc215105d131e1cc84c707a90f6603383d90b2e05441d043d9825a16642cb43238da613ea0eac6e1080a01140ea42b58e1e3c8a121c3b1102e090c19182b480670ea4011803281a70f64069415d8a1a05723acca89150a1d64538405d8c7650bc91993af00ba1fda019c5590065065e30181970c111f667738e59033e3b2a3e6c7b50862392a3dac7a3088a10bc72247a38892111c43c479986d2287473140a182ce02823b7cedb0ede385a3c8c421083614823bacd1104591dbe0cf8ea88ed33b640cf8ea68ebf3b740cf8eaa8b573bd42d58f408eaf380c21e8e068e9f4f5c544473d89ae56aa38bc76f203506c60d88ed6835b208438b819f035a3b5a38bce1303463822388c0d917e91bfe29792748dbf14bc92f4195832a4efa35fc5170d572afc06c8ad0876f1aac5f383c526e61aac5f38251076e2b341688b5c876f0edca6e80088d570edc307c009079f0ef446a43b7876e2f9c1e7823d01b22fe45ae85170c1d0ede1e783b704a250fc56693b70e1a2c7a1dbc2ff076e2f9c1288b5d0d562fe4168821f15991aae1e7851703161e4c11e43b784a20f3c35583b7159a152406c93bf17f11aae1e783d104d654e456643b787a209440f5807b21020edc1dd9473163d166e2cd93dc8c3350fc004444382960942189d58b04790c461d88312847b110c128831113b608f44ca8b270fd61e2c30c896b28be0a8230cc23d132a4edc4044443901208f44ca8443276e25aa221c31113b62c9c3f783db047a265440493a502c22602188d37504a20c444b58351047a2654089898128f6093c2819426862308f44ca811313022024b29816f194a1a24127423d862225ac11e84431bce2602221d5350c3108f611e861886230c44127883b0c310c4630c821313b620241a882ff062215249c98141088613c428a863713c6130c4549367087a3d92221d17510110e5e286814b069a0eec1cb85592a7a511c620875d0ebe1b7c38b869502e61d3c376803106161e8c2d584428c3318644ed83c526e6094230cc3bb04a2202430c8981287e23544b5461987761aac30c91668d570eec8404619a882094439283bb0eba43f41a58559041205bc3fb87c30d8e271434892d48b87170c34782e710590ba631082e91f91170e17282e9091514967e486611f89112e1728648820b112c2af854909da056c0828c2489eb19947e644d1a1861fea1f9c1491dd9077632983f28067077430f803285870b0c539947b09a213d44fa814b153e0c1c26844f5858629cc9db861889a3134454c82c314e60364a3d8a9e89a318641618a73152e13d454f85552ca605bc34b83e30d9a2a8c26882c314e6352c29244d18ff242842684525842a2a5227ac2c328f629ca161c9710c32149455182c3153213d44fa8b2701b21f9454f818b2082145c9df8c930d220652292c5c3153214942ac84f513ea0e8c54b9079152a352c3fb9049153a187c35b45c3873a14962928a9d0ab213d44fa80a52b1246ac54a43f182420fc22cdc7990ee913d627a83c30c3248fc54f80ed8a2a03b227ac21315320b0c5518a9b153a187c1ff86b70fd64dd43c584f5152d149654d849b1539147e9a2820885870b0c30c451d9eee0f8c31b44a9800a107634b824e87d3140c2cd43c98c422a7217bc61f0c422baa176c41d163d0a2e5518625159908b66488c05033e32b20c9c6cd272d044ea3d811282bb4e0c35b411387924abc617824f042206340c987f5185e093c108818d032600241f481132cae08b48c1815c84433cb470b81ab1d51057628f81af06aa04ba089c193185e093c108800907d2044c169812f8a3e1c4439e40df851608e417b8dc101be351437f410785e650a40ae8c6d0766170a010c46d025a04bc1a787d907960d2c083810105e6219424f92210042034432441078fb20d2c3b482ed0b42041c12c806101a20882097c46d025a23a4097818e88db06a400442ed869e1e92110c34f0e6d04b60d48565031e0d2c10e80670b2e0e6c2b3834b20a61d8c2ac872d105e0db4404812d0d56))) (q (ReplayFast.packedGroup 6 0xef4b1e44c7898e037c329873e898f1934a10831e81bf183c35a80df098e1674ac780f71942434c39244c78c9a156c9df8517289614b4651831f0e321d6c2f240df8c9a0ef406f851728960c7cace84c72389037e35c864d077a4edc58a8adb0b2a33641af8ae901be2bfa35cc64d0d721b249db80d916291b26aca8b128d73193435c855b277e145ca25852d194619ec18f46b997de1a5c51880f72b1e167235ac6b50e2219341e8851727e51ad61de88d514c5193617a864d2b161eb41dd80ff0c860444b1e82548c9b0f4435a87ad0776193413980212b39193635a87ad0776193412a82e322cd1ad6ac886428c9b0444321c3bd07a211b4ace45e58c9a40d487e8009098f05041a590c480c30ef403084c68b3b03645a9459986a60022030c34b21be349444687e5063e4114030854929e6328459989bd01ee097cac780d520b5165e479898e8afb1d5c21f84491d7d15960d680088ac7260c4cd88d713390d36279834d0cfd147628e86b302a21c2228ec14b029216821edc64316250c7e1ed8ab70ac61474561831f107627f218fc5e5063e4edc53d431f8a3a2b0c1e19639247e1fdc82089fd20920c7a262c4c51e9d0c7e28e8ac30d2e00140c987f327b21aec8548141155a0e5418f451d958217941ed8ab70a3a1adc84a861f155a2b1c36683e28a3b0f6c55b851d06b62a2a28ec3db156e51ec2f2851d0a2e27f453d83c50fca412491084b905de2ab41a895408a3b51ec53d851d0fca0f6c55b90950ac74dd4556451d8bca156c9e08ca287b70f6c4bc44fb8aaa1a5c1a9837087b70f6c1e789fc87b717941ed851703161e4c54543db8bca4edc53d8ac30d2e28c407b958f15150f669ed826a87434f5c55b43918cce40920dac3a903690d561e58390843f0e84277907d0fde0f6c10f8d391031087e1ec83a109de41f43f29041078a1fac3c5835d25260ddc10f881d1bf6324c1aa84b2843f329410f43d9874213bc245859921010e862b183af280a198a10fc8bb0965053628e812a820f087c26081070ec6165c41484fb029a0e8210fc3d90afa165c12783e3043e0e8227dc4fb07b304b4033859710361d7438d857d1e6a4e941ec83590ac915f63698597020e1d8c27d83a1105215a66fd814c89f7041c3b1870d0b2d0d560c5936a820f165c1aa8067073604b408383710d2e0a821aac355074242543f290410ad213ea1aac355207515a698882a0892f0eac24b405d8e560172255c8a300510e26366890c862717d43a28d250d1d06a61ce83a70d1d041e2aa82a081ff041c07f825106261cec1a784c2820f03fc1288313078a24e4a9a838881ff08f418980ff0712041c2be40ffa6ea1cec07f876b077606a42b4952f0d6a1564a688ca119261b240b78691123e12ac16594411a3d03fe11e80ff0afb06a435a4569a8821c92189c1a90d6a0d7c2b441a98afa1cec0d4831310de1daa2bec57d04a21b3c1f1457d8d9e0f1485594dd071108761ac821c82a7054c00444f584f218221efc7b50f461f34721430181364d2a0f8cf6d0cae13d20f2c28527fe09ea0ddced5033e3a8a0c9c5851ff5042e1e381e507c20de444d810a82a7059c0d7410b821607940f88193271a06ec0a9428fa8f247a20ddd101037507960a9833110ba0d741a5810b03e207940c981530d220a3c161907d284a1fbc27883db0aea1b3469c8a38851f064c1ae835b03e207940048301076e0a3c54943018696042c0a986910d9a15d4278859c85af324ca7187f683e307c40a982d720fe0cc442e42d783260794085938d02a61a4443690ef0fca1fbc82083db192629c456e939115a90a3e0a38eec83cb064c1e3810b271a054c348893905a20c041a581e5051e324c17b90ef229a1fac27887da851f0e8c3fb90491b76205459641e582160b443188193271a054c0ddc69107461aec3f2904119262b8a0c9d37502164e340a9869103260b441808ad7167e15f459441938326042c9c681530d224dd453b8c930ffa1ca4a858a8683274dd40c9810b271a0a3c1ae8a0b06960ea40a98691238d064e0a9869126ea042c1e3828f066207946499041146203dc16b8379032606ec12841e5851e0d749ba81e505124f5c51641e582a60a3c19881e4851f042c1e3938d02a61a449ba83e106f20a3c1ef46598a361f44052851d87e204a21efc89b15ad06ee3f29086821706ec18493750b42054c348810b0f4a0a3ea978c928377425414783c710e206ea085c30902a60f1c08594ff07bd06ee0f881530d220f1c0dd837907be1f948208c93093d0f7e671833d1a5906ee3f290410612054c3489375078e0f84949810b0376324c3d44309851e054c1e3893906620fd216dd4850e6d0a3e9ba849883e30d6c1e383e106f2226a0f2c3c7280d04c60988f22837700240f587ef07b634e4410410b821606ec0f2828f112906ee1e5810b24de0cbc69641538a3a06ec0a981eb07961b3c325883c82a7054c0dd86cd07be4dd431b81eb06ba059c1a583cb058207c412890950fd61fbc3a883db0f8a0c240a8938f05de3ae46548ca70726306c14d82890db628e20f8d3750c6e07ac1ae81670696002436d81490cce3ae20ddc15306b64dd41e581f1271a06ec32c82db14e119663fb9049212a2a1a16dd42d0c721eac08790af112906ee0f8882f0d9a054c9c6835b26ea0c0411185490c66) (q (ReplayFast.packedGroup 6 0x1c72162c101019216f41b785868193019c06482e10b0d032603380c90f4e231438e40c981920c0ca3d80090e3a20ec3d9423187760ee43d3821509f104064d8860f02022ddc1a787570d31040634c810116d6067430c8699276e2bac11881fe8203067434c821502022bac3af861906b208c4162475f8d3204045bb87578ebe512c3ab475f96ee203c1614101869e2ddc0808b2c8eaf33645c7474990ca53223a3d3dd05ee1fdc0a0904927261a1c35d47419caa10cc809473f82920e9239dd23122e51cae0b796528e531e4424841a79c1a3ca40d38ed28e4320ec4dc43f392e626fc1f989a88e33263c4b683f3130915be28a84170add1c462f19608874b0e9435d4709a85e1dea36dc3bb22cd1b269ee87b08d7319242798841093d1a1e1d483a7058514fe3ef90ae898b145c03d4451870253dc3ef41c1838249640e381cd08a107060e681c7038211461ac86370d7107060e6853f014a07042288687049e0d6431b84c48d7325247ad44c59eb6131476f46b5887a111479c468d8d1a43a2343c55b08a24f04273464d8c9a10bc2138ffe8c9b403421d8ff48c7f15743e34617a486040c82b43f9853e10bc1fc45f3832649ca29fc35d06b2063a212d63f0a7d02162128084894f10942f944a3884a128a250c425094d10062128400811310940444413884a104a207c425081d110621284a080c3110403045098a12018221fc43f00c110f621e8060888f111c03044ff89fe018221cc43900c110de21b8060886710cc030443188620182217c42f00c110b62168060885710ac030442988520182213c42700c111262248060888b111403045f18be2018205dc84101750bde27b82f6800310c400041958a2e0652308c66f1171005e1da8016854b0a2415245f9887a4a4210ec5c70439134699b84d08bcb0ecc3bb459d806221822cdc3bd0b3504160aa810480f70f4403d457d81ca185a2bcc05f0c210d962ef836484330df43c34179843205e22b4c5531679142e2a490cf00821f7224ac5b1103d10ee21d806087f70fec32442eba17a041a163c50b00c101c6038945a83c30a742d482c705d61d243a38495209e078217bc7f320ce0dac3c593d085db0bdc17645678ce603ac11e4565820e122433b454d8bba14162a28422898f3624a9e43ed86a60fb225cc35313a9126e04d808f004d0d06035834088fb07640d7800888d307442b244678ebe3862206d0611439065e0cb83de87ff3bac03043ef8bf20a121efc50508d201820c0c4870a8a06021edc5452b550e8624d806086ff2c440ba8bea86db0f0cac6434d84ee1822184c01f076e0c2478d86671ec10c263308308863f3c6c32b8f1c81d71f2c0758f1a862f15142904189831204fa184cf3b1e32199423b83b685f749943ff860085eb02343b842a380c215f43f18d3a8543002c007887f0335081608880668003128442a8781000208120a3cd39028e4dfa14bc0d9133906d64b881b512b509ce1a6868684ab119c1ef8060820f11944008060810f0ffc0304067810e019c083821781b20a82083c087025a019c4378762810f041c168856680fb0b4424f4061810e018403e89d281bf1fdcb1c407d80c2021c48d874100fa0c7cac58b090ad22f0406f8bdd0742471452a81410a2e4a8a06fc061010e562c584807d27120c7a043c0df00fa0c7c64780870011037e39087f100fa48e418f40d382ce18dc7564087810e37d4aae8087810e1b349db80df01a6085cb1f8ae8842f01f418f870d006624ec2b4885680670f0c01940df80fa0c7c4958b130ad21c345e540d380fa349418f408780fa0c7c17d963f1a4a095203ec061042e274c10b806100fa2e945ed891b01be15249ed8b7f050e425c86f83a70c4a16543f28bdd208a41049df80092b162c244a78579010e53446508c930c7e18f4151842102e605c407c869302f203545e0407d81a6018410b8be101be09cc2a4807d277e237a139c21700c2274a10bc0df2772085c06989e2842f034c06f93db04e62e340898b1917e64dd40858217176509ce9dc80df80c21d0406f827306120bd206fc2f500c21d0408987ad05f6037cb1f80e70a461d842688f171e7239942bc847d06fd037e030874102261eb412a80df042f437c3f286370af23c7a06fc06126ea1d02069c0d300c21d049ba80d3052e01843a082fb0c3e43bc3f282f5061201843a0904102261eb4a17827281a7034c35b87e501be077408980d30ca6085c4c693db0c660aa210bd041208a037c0ee80d30052194c650942f01ee0aa431993db081a26f206fc1dd0226034c06f93db131a4ef425c40df83ba4d9406581132726034c32986330d6e1fb4824874309722ba41d38f6b28360c5c3ce8af681a7034c9ed861f13b9034e30f86211711018606f80d30c9a26bc10b898d00c2277210bc0d301be26bc10a89bd111a277206fc0d301be085c41f8962842f037c17f80d3077a0fbc840831e81bf193406989c901be50fc18f83590a9a267a06fc0d3079e258a069c0df098e16741ed836d042e2e24069834f16561cb45ba421786da0f6c263839b077a42dc3ad83d50696043c10b436d81be131c1cd83db0ab20db42ce8653175e2da4069834b06a60d3c5998009173a028c17982391b4e4c740f243db81be562c1de85e515ee0b9c1ed45e58b3a562c57482892b16226c56d459d81be) (ReplayFast.packedGroup 6 0xfd65a58a890e722cea1e4cad901b22b7a1b8c5170c810cce34b93dd27361aa218dd023088a4072145ce1f1e8a10b47a9415780ea040c2418157004e055444c425384a63fd42198e3c84a710fc306423f826a32f20dac28b0586188c1e441af86362e1c3108625076d06660a482c282c7112480d40f581ea400421f8e5081eb10ec2238e40802b0dc40af8243002a15b407a80ad024b49641c740ad81660d5c26c84db00de477c056930300860dd494f40f587f60fd200ac15f001200548688332802b51ec1b8815f048610541e88231002a02cc13880f50aea19bc9f940f581660d5c82b93132ca20f2c11f82d8802b14b41b88243082a0f442ba801502be002411886b50a5603d40d684e909d61a443688671003e0ef41ce84b90a1a058a07ac371048610541e88575002a057c118947b0a5e05bc0cc80f506960d5c09282530c1241942ee86712c0a06bc87191be835f03c442381b481eb15d400481af09d603d402693f30ce2211c00f82b9136110561b8815f001210549ba84e50ada139c86186e1266e4964aec882306ae0b1c5a4847b1cc9139e1638f3889cb0fd420ad37502be002400a93d70d450cce20186e124b257642dd81ad0666141a1fdc43f1c3d0fd67a290d124b23da41cdc4491c3d090e121837103220b5c2b6838f9e8a109c7a9424386e206442b6815f0012136426d824325aa0d1461f838f1dc63cd40d28e1e871f0b5c13881ee848706441b8856d02be0d5c1c7806f23f202c401f81270912015c1218748871f0d5c0c8837105ae15b4094848900ae18240f7cf45087a3da20c8c15f06e200542ba81ef03220b5c118838f1e2e3ce421f84271c263d1ca41837b083e1f047528eef00760e6c1ab832f09ea1db48328f030ca63d5c7ac82c908290e6ea62929f0c0e0dd413890c8871f057c163800885af4cdc92c812a83df0dc49ba947b02be0054295852d09ce13a434893f3071e122440480f726ea00241fa8149001207bc16383a9119a3ce423b82d7161507be1de839b03de1c6c3ae8dbe87eb0fd416383532c810fd65188a78871f4dd49f9857520ae04a4337925904610cde35184be82bf0dc428b83592596062c0ea815f03ae028c38285750206415c832823084fb15e47d2843f1c45057e1b88517031614b429584e906b2075427392cb03ae4314037815f286a09f419b82318d6a08c219bc35924c632e465a95fb1b6109f617985330a620ec411c8d35071e0cdc65c827c86e300542a541258a5614b4092432d865a3cec2138f48865b10f42188f36862311b4a6642f187c60064791836f0b8500562a4821d26ea0dc41ab87610a461b4c00a86090e2d00562a4831126ea0dc410e87610a460bcc27784e505e21b4c7df83570a660054196869d0d360cc427c83f507f513e607388c10ad100561b8854906224dd410e852306960ecc295852d09d206640c88335001a005437e44e58da64002129c52b0a5a094c2d992cd09c913be1d98d550dc2569a259cfff10d23fe21b8c54926ea0874194c46d0ec2148c44443118a92019a178c0870e8900e6169803900ce0cd42f242c1a2ee0ccc63240158da60bcc2b087610a463f8c1ab8015024b452427240159f7e107c00a8907024a39443878489087e20248004015808a219c8009181087a406a006d3750da60b042e38561001a005406e8471020604942478417231e1d8405883571fc50b062e3937508d903e607c80fe83ff0fec27940bb80ce0f440f581ff01a208dc160889f05e2127c05d868285e30ef41ce83d10d421f24455802107a908de00c81ff059603441de82370d4220b464b9238846f00648b382e3096602ec40e40d180ce0b2c1de8019046e0e6cb1e80d101fe51043ae83d506960bc444f94f3093d08de00c82cb03fe19ec350856100ce41148208ca1285a03dc31c823685e33494a20875d2bc213e20ffc019077a0a540648067022211b419440fba7c2578207cc84b0c66170c7e44019803217d41ce82cb0f5203e41e581ff09dd03e603380fb0586044400c82cb0b221374375857d004e1ea435985f5073a0bc403380fb058600642fa87b901f258642d087250f120c42178c2f90dfa00e4236855929360dc43ad8691208a231c9108349194220d464a42cbab16019a0f9c63302f3212c7e440fb80320a5407d821503e616f207dc01901f616842fa87a902f20b8c277872d0b2105e600c925281f700642fa834f003217d41de83990dc60f5207cc2ff003217d43dc807b11ae1aca00cc067021603e416180190b7903e61338590803330bc3d490df11f24dd42d083c5185e1ea442984ef07820a1c31282950d0e1a4c86f86950fca253c82290410ea618f417782f10b220d6c9b780fb01f20b2c0bc801881a71474069476382ce3b1a3afc0750a990e4633283908eaf0a241e5906111d51d2e1ba91ce819303243a2471d8cca1672351c087157110a670884291c1d1a66acf85288c1f001468386a50d463d52108c211049d0bae1b382eb109d18362138e4885d70a143f482ea88573d047a7842b1ec917462ae85d1248649aa2e8d26922510fde1aa886b07ee31f21dcc3470771087e10f874a824b04940334579888e10ec71042cf8c1a15e42e882cf0f9d128e209911d09410ee63f483448607447425142c58db23e0a118cf3b08763d52064c101046203242de82c52102))))) (q (q (q (ReplayFast.packedGroup 6 0x240ed82150e41076e1f4898881f74dd412780ed0c3e194c03393b706ba261c83f869701e218cc2cb8105051e39fa019c03301db03b44e584cb03b625ec10b898f01da272c4d0872d06de26fc07d89b083b703b44e58067287e00241a9821710de263a076c1db00ce0bfc4bd826b0012275410b898f0776235c12780ed06d50bfe0ed953913a9076e0ed800906a2130c1ad89a083b7019c0ed823312f5076e03383a306ba1aec3f5878b0fca41041e282ff042e263c0f588bb049e145c0c590c503ae324c020869103b5085ea3d824f042e272c263883b0011085e10b84cba6ea2752263d3b700cd12f6025812a872f0ae4161c133135a0e7403386bb20920e5c4ad826b0586019c1de91672a6a26ac9db8997130a1cb43e189a8872f1aec3f886f311c90dae2868353098e17c41cb413386d6093ca3d898502660b0c38682c300ce51ec4c283c30ab212f43f290410d8e1a441e289ab29ba256c28b818b06ba21143e9413386d6093c033947b130a0f0c2ac84bd0fca4104363869126ca4e4c02393751bce0f14099835b132d12f684a937513550dae06c89ad00ce1d1c1b583c30dce1cac4c244b9a4b21b0224ccfa306b25602220c49d0da6087c7d1888b1d3110a629187610da610a4800443781ce0ed447685b91b0e07e2214c0870b0d0f668be90cd01710e961bb8802873f1c8c3414399a7ae1d52149c51b0011031630a8293018a49221b9c8130ac90d3e21f8e1284af110492e840082f741940649264820b26dc3198f6c81bb0eac1b0903d047257ec26593a2805b044c1a7817b07b2157c2a48373020a433c0fe80e301ba095c016417b869e05ec033434f8596058400481130c6e0da4185cd771e610c1e8f78fe485d30da427342e39026041a02acc390e5e015216ac121091219cc184405980b24d0c46e42cd8ce603ac07f4229805e0212103c207087a109c8084207a00610c47f941f1803e0402030c42900c210dc79b41dd9e5238340308f2482e717542e685d31f3905461638804819316b42d785fb0bfa160401480c901fe0edc11e8151087611dc21f842719d23d2c0b982791c9a396c2b6812909ba15320b9c0ff047a10ec23b84271e9605cc138901d22fa0d1c1a2417399d210fc21d80291c9a396c405856d0aa204a20a8c5b10b5e3d020a6ce0f08663cda07ec43f1c2d00de1e18036817b199432b80bc819317f41d085ad0bf603f40a6874501921b64174414d829a16b42d78f6a829b03f40b985fd074216c42d685af0c42199408093db11ea2ae40a693d7001105369ed8ab90146300413e8bc30a2e05441838be2820304045c040fd82e617f41d080290b6616c42d685af0bf603f40ee814d0cca195c2848fcf1f7a35ac7d68fcb0ada109c2408fb6829b0b441ad8c0d03e2028c28b814c83e300240b384fd1d990776a0283ab093103f62fe83a101fa077416885bc83bb03f40b985fd074216c42d685fb0b02161434f81dd097a081c0f8810b0c21081e10386970045081e34b8ac881fb05cc2fe83a10b6216bc07e84dd0fc6081c00480a304a5081ea6e9375179d03f62c0858501f907769c580a306ce202c09487e902e20b5430841738bfa0e842d985af0bde05cc168897b03ba093c1d483a50e7e05040a8800913960d9c19041dd8a1248e43f287eb20821bb435886a906961a44a3d898f285e50b429b89be82e70e844ea80670a122c9c3f586ed0d620d2c25c834f0012272c13583212b8225ea0b8c0690cca195c7d5843f1c4902f67d584271f6901a60348427086638ea034cff3087e391a011c0bd05c6042c0348c2f0a9234240118b8f16f22bb4a888b6c804702f40858069185e0b44011415b849232c4a248487020d008e56f8b5916822cdc1cf8022817b0774034c549017a36bc0a08415073201a4684937517062f8c28694850fd61e2c25f8539010d02f61cc815b00d206742a48d0904524ee45c18bc5050e13b41b484ef0fca4114820958b229a2c34a16863d017a081c07b95bf0a4102f61cc85491a122e0c1cf84ef0fca4104ac58b0d19261a54349914d09e21fac3c587510fda01a41a8819d02e205cc290814b11520b34adf85110616149c07b80cb017a1d9a277c5491a121d32276c39900d2056c9dc86ad178913ae0908e968453056c1cc822927722ea2114c0690a1a0e640ad85491a1218c410a8b83178a2c341cf814b06a252143f287eb20821d44376942d06161ac431c8b4b045217bc377946904b209fc1bc812126c50e661e7806885c701a40ce841509d645320c4c489020d05de05394d482b715246848b9702b62c8c0898beb042a2ef417183bd00d205dc477825082ef056c0b08b2282b715246848b9700d2056c0bb8bea82b715640ce8399072e0d4c12894bf082a18e48a681090e5101a600480690a92508417a86d1044613b484f40698c321524684818902aa056c31b806901ba13b4382812909de01d428d87a0831315240fe8377219e037430c863709f2048438280a5011a45340e1818889f31524684808309df04a416b825300ea122440b842280d3055409587d1024e01a438281c90c2e0b5c32644eb8a721482272c4e51c6610cc2248fdd23723f9a23dc47b1c1e10f470a447b889211ea274ce0708623812273c4e7087e10f471744e79c5611247e944e59c6610fc7ec447b887e3cea20ac54901a9) (ReplayFast.packedGroup 6 0xabc11d812311ce0be4784420d801a5054a5c81ff8c2a1bba0efc091016e16d400686d500ce063c0ef93f7043e07b4088846c83db3fac7d182c91f2d077e048800d01fe170c906418f816e019c0c78ded0255063e05b85ad001a024431982cb093e13cc1dd861b001a019c0978019267631d406589070e1d04be00680670c5a0a3404540d1801a1b3a062c00d01fe187c2c340bb801a1b6424e94e91fdd02de00680910db2003407f8f230cca3dba030c0611c263d1c2168f38812300349ac407d801a143a01cc00d003b209c942401780da40c2006c00d26ea003400b801d0032019c085821f07820244410401d802e003401c82cb00ce042c1e290ab1bce0b4403e866d001200740ef87e50c9224e41a583af043e0f041d382870ea60bbc30d8053073e150c2b080c5072500e600680670216087c1e080170072006405b809185965374004835d012202eca7687be817702ec6928dfb0f6502ee6fd87c88123024403340b7802e00e44104091899a034201cc2cb001a019c085821f078a005c0f189391bce0b4403e8009069619fc00e87e5208241141e0839f0ab250b464986390d220b342a185ef041a054200ed09505b5003600b81a9292a019c369801d05961dec820942d0c7219d433b85ad0bde186c649869107861b24822809103c600e43aa846d0ab2005ca338543041a0b1c05d86fb001a02da05dd38321dd02de1d985e505a646442c44091803a00e43aa846d002e1b4c165877b00ce0064a6e8f351e4648fc37d83570f62230c0ff4039802e0074165877b035200e405b87b08073034400e85e909e5005e00b937500ce1bac00b8205003a0b2c3bd8755073248fc00c87b101ce0b844608039001602442058428802f081405d80d3075a0f140338205052a194c49c8d0901ce0b440fc812b002e002429691f90c6e04bc20b82c11cd63d3c22d80031e8102ee102801d08da1d54369801d0df6537400c83b500ce039c32981f90c6e050428688a91d0217e4402401d87a21b4c00e86790c3602ec236839d077a210c1ea40bb87a2019c0c782cb01760062010c67902520dcc095401d83da00741e882cb00421efca0782430fee510400c402183da0f441de821d004208dc121c067031f171c0c7421d8ab20f441ce86d3077a0f54a5f875d0c7241249e6867483db00741e8839d077a019c23683d50eb6411482081ed194250b407b86392b8e12420f6c39d059620cc27d87be822f07b491c401d87a20e7436983bd00ce194c1238d711ae609ac10e811708da0f4c3ad90410576090c17f8fb9083e46e4303801d0b5a3efc240867485ff109c2198faf196638a215dc4c1082e12847dc877f21f2103c2e785d30d89045e03380d103160d6408b426b87a21b4cac0424787a2019c36988c30c86044406885e903fd087603385ff06ae026419441f180ce1b5410583b501ce10dc23a8fea83b7170c79141d58fc6002c92541b1a496069e02284bc834b30fcb1884908323382468d81a6809b09ec141804d289105ae03f81a7034a06c20afc3030825050e73584791e8104b62db9134823f100c083403d823e04b40a186d1002a062c01e819501524bdc8e6414386ba1b42096c6cf023f005428c811f0aea55a40c581170f260d2c3878498823f005403385190ae9027e1d0823c803b10ec7d7401581a2145c00e943d002a099c319818b042e0264874815f0c6e26dc18d401d802a03441b8809f0a2e0d7c8628093013251ec135857521d204b40af814302d60074a5e811f20ae18447b24143888a034421e818b0a2e00541af81d51e7104b6068851721d2057c31b401581a204b400a93be825b034428b8099031604b40eb90c504665922096c0d10a2e062c0e081d10dc206541ef8cb902590266068851703164efc3c9819105ae18dc04c81c1025b076c1ef85ef0c6e12cc21f8e4e81331584068851703164efc0a181910f260bd4322857503ae431404c816b003a04dc09641438dbe042ca0c93f2825b0b5c322880306ea0e041e293f3025a03cc15d8230825b0dd416b8451048e040433882308203211c0f840fb853e24d408040d181a208740e0812d0146044407d86d311860a3a07dc0d1043a0bfc0e0812d014602340c58803070203ec0a193f881f71c1496580fa828703440e0821d025a0444051828f0da60bfc04c808d02421e7c81883130186050c0794313831603440e08345043a0bfc096808d0146200c1c180290ac2123c2708347032203ea17fc1c1025a028c088856105e60be438284710206123c1479419187e1102147c6d503e7082c0f9421d81a207040c583c5051e019a096c12d2999034603380d12c7e0d740c5932d2526073c471812a81a3019c088818f043a034418942178c120d7c064821683db42240f640fb8382019c07d8322851f0234051810b074a4a4a130c60724e6098210bc1eb04c218020f5c609019242320edc447087638f207dc0a3093900ce019823d00ce1b340f583e30f1e201a019c3a901da187c6dd87e5208200cc4a780fb28f6076c4c3898328f64dd44c480ed0056437416141db81da0ea430f8033129e36ec3f2904101f651ec3f687430f1a0b0c133898281f71e6c1274033806618ec31c80ed075236ec3f586ed03d6019c07d947b130e4dd42df89890be20544004818b06aa260a0a8c35102a103ee127937501f6)) (q (ReplayFast.packedGroup 6 0x34e06982ba81f70ae407d4015802a105c0c54101857204020e3c847058506f62318060831704bc0c582212c15065636d8976825b04bc07f8195059604b415f82c0832b04b415f812f07be071c0de8195242204bc845412d825e03fc0e882cb025a04bc0e881c12422183a096c1d1038204bc0e9812d01fe0b2c16284610c990b2e3388827250a02a401c42c589c614a20e8c12f03160742160c6710b5a209c9508600857f013c86042bb9e72109c7a340238bce1a62006c02300190ad620a800c85270a4c00642af898a003214cc68d00190a3e1c4800c851b1cec00642878ba20032139c56f001909be31f800c84d7142c0064249a29e0032123d1290019090e32c800c84771fec0064195832a00320b0c161001908de322800c84672124006422b8dfe0032110d3c10019087e36f800c843b4fcc006420f8d7e0032106c4c90019082e2df800c840b129400640c181820032041c083001907fe1f2800c83f3197400641f3a87a00320f8c703001907b6451800c83bf4ee400641dba84200320d4c80d001906469c9800c831f44040064179a6c600320b5d3db0019057682b800c828b1f8400641378ab60032098c56b001904be28b800c8247145400641178aba0032088c51b00190416366800c81ff15d400640f98ae60032074c5710019039e2b6800c81a3152400640a581a202940738f4705ae109c79c40e781a2029416b80d3885e10ec79b40d1814a034400a925681a3029416b8230818b0e4429240bb888e405a05bcf1b0cc23c62057d125020d027e14c882a812b025421f843d1cad025680384491c7d019679e8065096a3d5a032cf3d0076050478d8f610b4601943b782211c2e196c1978f0680cb00342d1843d007e11547a588371d1a048438086dd00ca450c8aa86f91db501de00f84fc80e70d84368403d883a041200dc0730a8d00660068549076a07f4006801900ee0ed414483cb104a194200cc00d012a4f6c119801906d20f5c01e807722c2006c1c583851ad20d0a03bc00d27b608cc3cb8076807b00341da854903fa00349ed82330f2e0034328800d012a006c00c93db04660ed40f1800f29b604dc09a83cb2afa0cc404f85150079027e0148756812b096400d4091a1d2003201ec00d27b608cc01e800881174f940064089a2e6003203ed14d001901de00683b527c9019e32785ec803700341da8549003607f202ac09f01d900f60b5819080571bc4006401b8056003400d80e90de1006e00693db04664564006801927b608cc1b481e307960ed419f838b0ead006600683b50512078c9c99365078e03840748851003655344418013090a0064911834905f2089a00dc00d0c620ed414482d10f2a41fc0f18cf3064d006600693db046615240f1855b0d4e12ac2a3400d8032003407f86cf0261006600c801b007a09bc0484019803600f41378019062100f600686cf0036177c006928506ca00f46ed800d0036177c9428179007a003407f844b028a019c085821e807b0064006803d00aa09cc36b4055807a006400d85df001a11b430186d91f461abc105403d80aa00f4006801b0da6177c1b292851e4636cc10540558036003499c86d30e1e3f3a01ec3690033006c2ef800d00ce00e400c810b04b200f41ac8111001a1b641059580807b003400d85df0072006412c860300ce042c01e86af051d00f600680670036177c01c80190216096405d40398c1203243004019816e006c2ef8077265a379c1ae801904ca46d425b401980ce01dc6f3801906ba0f141f0932d001a00f400d8365016e177c12f807d1dd256fc3e883f101960f643b286371f5a00e47d08e2700aa3eda03ec21f2c7e003407f82e50f921cdc115842480ef003407f8077040a170a03bc01b00ee09bc00686d906ca02dc0ce85df058a38a47d180890dee42ec7e7807d1f5e1d947df8cb90d4a3f4203ec00d057e0a5407c4077801a1b6400d85df250a1c3c0628fc88073045c00c401b803600e404a9375001a01f401c85b30db201dc87f954d056900e603e8077011600e403b808b2c7e4dd4069408b801a019c1da80e70ca901f600d827700ce029c0518279019201dc00680ff0c0207ac2ec86cf015e48dc04582f1043e07b405a846c80ef0034367807d00ee02be00d800d00ce032413c80a70c0207ac057407780ee00340f940b7801a019c051820e80fb01dc00680f880ef0f8c03b405d878a40fc94940398032003407f82cb0d7200e4aa8849e8073003407f82cb093e1a2c02e8662803702dc00d835b069617bc00680ff0b0e00e430f807d06c60574004407d801a53a47b5401b81a2003407f86d303b602dc068834b001a03fc165807d0c36048c00c8c550fca410400d87090915006e165801b0e69048e2d68067076a039c097930f03f101f63698123001a03fc7b78f2305ce01f2091c00d01fe375c3a240d1816e019c091818f04ea034462b940881a302dc068834b00ce042c16586a10352204434740d1816e048c00680ff0c4203447b7418f8596127c05b834b0bde003407f818f285a1fdc82480d1018a19a462a8019166a07c2091c34b0bde003407f82cb00ce186c2d68123093e063c334942d0fee412462a8019086e18b40f891e70c2a50ea0c7c8cb00cd048e2d6800d0246479c0ff862e82470a2444d8066816f019c05b818f04f609240ef820d0562) (q (ReplayFast.packedGroup 6 0xee15481110ca600ec0aa812b02520a4c05f819f089a11640d386790ce604c407381050c6e068caf981770102097c197802703ce12140dd81cb99e6006a0ddc1bb00b606d425185c91de106d601788c90e5e08a20d1c63729c20da450e8fdb060e3e120cfc29302aa194c1548111033e16740d1818f143a3c920d1c12b06d204141e281f907ce42ac471889d0c6e3b020cfc7af0251055631b8e1a8077382c01d811102ce076c08286530552055422c85ff06d228742ce8f9e82ab00ec0888167025204ac0ed8131008e03440f186530ce6122424295f300363ba46ad91ef1ac500ee32982a9007638042ce8eb3089a116475a8eb723de57cc774403b8ca60aa40aa867908b200ec2ce8f128077388423b85a70076095a0aace0b052604143298111033e06ac7688f110b3a0da41978f13265e02020a7c6670bf102ee087915c80d3053c05d90d100d1053e05d814f1c8e10c4729414f889210cc80840fd892a11f205dc0fd1e7a1c1c0aa814f083e02ecb1586e1027e4344764819f1dc902ee86880ba82ab053c71d90d11ca5053e2248e3b029e1114726414f8e0e136c370876f027f0024097870680cb18cc00481670ede3aa476d81a3058213f47ab845f08b6019400f413d88b6496209ac7d506d1026616b823101a60264086c5dd007101b60369278821311dc0f040998462034c0e8810901320022084c2c701fe19c4084834f1e71042610f80ff020a19bc124806f0bba0decb02807d067203ea061cc8f151102c62ec803880ef01fc22487d8808328741744013802604a40938491007e4ccc020860901920bea020c013092204a403781310926049c061803f004e14d4046804101e601dc004812f0392028c0e18423027e56a441c858106ee092a03bc491025201bc093803f033a02c413386d0808302340098491025201bc0988493024e030c01f8027068e0ad41118637039247ec09a838d0a4209042e084b904d20d12009c041002601ce16b832c802706c400982230072177c3048103021e01cc020810d011a01dc0da810901960484079817103a6012413d834b06c206bc43193ca8213007c05e83b680ef004c111810300e60104098848d0a7a0424004808d00d2048465a84f510b20c8403b8ecc8213042438281c324c1042616b812b020e18240e9885904464a240794041802601cc08181090262039c01484830082121c0f380cf00a6140401380dd025e1fa40fd832b10c903763ba80088083004c039810301ce023401485410ebe08842c08041001e102411180f305aa04aa020c0e70052150408483da8027042409880e70052004c29e854102721cf424640138dc201cc081813101ce023401480dd0082033c09081c90026121c09e830881bb1b84081810902561174023802701e6079c0aa84870a42041c0f5857a80e7040c08480e7011a00a400880dd004e072c03986e10272121c08380392b3e094a09ec1eb21e101ce046810901ba01cc0818027002204c40738029027a0c5c246853d24c104f604681cb01ba00440738029033a04bc0e784050546053c62b8213020e1fa424384df027a0d22109c609215a1b420a7c14f04ea18220a7c12b055a0a9c0b580e7011a00a40758107076e1fa4243813d07260f74355814f010e084c2248e0e842738e48028f9b0c0a3e9a0e5c12105724cbc1a6830881bb003c28940738212004408180e7011a00a400980270276121c06e81cb0c12492c0e980731165074e30582528397134408340dd82420ae496d932f0659023606e8671011a430c196418d879a0634372412d83a604b4290408d83a60234096921682db20ec4e3415792de1c7c4ce412d8c36014c3388105011a074c0738029025a070c0e290c3020e1fa48bf828309aa121c09480ad852e093a046c1d301ba19c486180ad0012023409681cd01cb0ee4196408d81ba074c0568009025a023412790c30ce204140838157039e03941ac863682af1fa40e58283052d0396338826b1e8102360e980ad001203740968671020a04c40738029011a1fa417a84230b16567c2f3816b02da04ac094854f0196039415982b102ae09fcadc82af07e905b60e68344811b074c056800901ba430c3388029020e10ac051808d039a186c02992110c6e4644acf933f068902b605680dd020a074c073867121860b14196861b00a613c401484d909ae11ac23884210a8a107c09381290576032c24d816d02d608941c682fd02824eec109933b0d6e1fac3c58353066d084e795843d1e4905b60948127007e032c30d919101e60c640b683cf04d6084a0b6c08702d909ae21e8f6484272f0c0a588a882db11fc3be87ed09761af2056c19d218603743368671020a074c09882cb0a4223ec196819d08f602cca3480ad02da084a056c421033a4c7c8f084d3187e09b4056926104d60fb43fa4213930e084c4dd42cb8052074c07380dd0ce2186c02990c3065a1514162d1ed03a5037686180dd104e00e419642bfa05e24f408340dd904e0374319422180ea141206ec6d10072074c09880e70c3600a49bb8055021608840b58053086a0afc0948493061e005415d831d001203740b382c11d4e10f476042c188860e8427e42bf8212141215dc06f061e0054058854524f9074e86181d3046108860d3920083a719c4413803883a3495c0fb81288317492c659804f03b1) (ReplayFast.packedGroup 6 0x1ee05480230fa2032c14780150106034403d83f481bf4cbc1ef40838106008a054c0230fa2044405289450bfe02a41ef8489102619ca06cc0d91315034e07680d301be0054108802307864e242ca86c305861edc4ba40df81a6005410880df288225ba069c023051e15548298697023102a6011811101521cc2049c2b90261018607686250585008e0118093027a03fc06981c100c2095433890bd01f9034e0498023002a03ec0e080d281f703fc0fb817b02b9034e00a80930e0e0f7a011c18f002a008c06980fb0fd242f40ea9241050103ee069809301f60954022801502d103f604c83f9072d03ee0a680d380460054049813d01a603ec1ef830f0b1a16042f18817062a04b433b40fb8132093c92b80f50132023407684ff1269008e049809901fa04f400a815b049e13fc07d83df00460c3a07dd2570bba03d4303808d0b6603ea0adc0d301fb056c049801502e232cc07e417184aa01140b4c4090b76064c294415b802a1c1a069c09301a50536049818a827f041433b413984a6492c09c413d812604f401f8015013208446858339050d04f609e80612602095209ec0150132084404c8d0b08461f8c2c0840707be0ce401f828682630a7c16141199316592c08c4093812604bc010821102220674098805b21a20392098c13f08f61f8c0fb847b022e342c076801f011a19ac1158492812704f40a680210222056c1a3832d025e414c1a38111026207340e1817b0be60fdc04980c682b7008409784a8829b0734088812f029a0d1c187925710bd0536088813d071d0396072843308923d220a4ce41089240220a3c4771f263f541678e948117050404540c58456031204ac095243e053426d86e1028e03ac0a0815b0292052c4b7820d1335056e0a6812f0011051e274814708663b0a0a6c15b012a0534075921f049e1c4485e8169092e18dc09c416982de166c4ce415b81d60254861856682ab045c246414d837e14820a3c44909d104e63a08f4f0872386a075c095243e4cdc095409581d6041c26d809500421482075c0950386461401f830d03860d0426d832c812b435c08384db049e1f0434b8094806f00dc4c140e59c2a10c470840c98252049c03788da80b70534213805a817b19cc00940bb96922d6448b8adc8173184c31a402fa48604e405e4021817200bc064812f022202ec07580e502220082075c1a7081102ee05c80c9022202ec16b80208177160405c8111025e0c3c92c832c817300bc064818f017604bc08881b101d607240e180a304c216bca6285b3028e0abc04585f30171051e7608f891fae0c1459d40eb822204bc0e881b1028d0326017811101d6182410b80c90146061c0be81e5025604a4024887481d7044416b802f025e044407580e583860392075c12f022204ac09481070fd201d414184230bce0d143f3882710ca01a2017c12f022207340e2812b0252032c16b835d02aa085c1ac810700ea122408b801308460214413802f01d5055608881cd05ae04bc01081d1028f02ec0a640218252041c01084890273023433940eb825e01ec10782510e722faa05dc111025e02ec075843d084e3d240888427017604bc075805b027216bc7a741398222073405181c304c103ae0e882f5248619cc0758087076d03160908246817b495c921867681770444046843d087e0ff409780bb1cb2074414540bb8222023409780bb017a0c3c12d8826817b10f421390148177044404680a3025e074460c823a810b034407c405b887e3842017c02f00b603ac0948489020e003416b405b801a00bc32980b1007217740d88170805f016c0178ce9001a021410380eb00de490c06280e700521202042c05b005e194c00680b100721774a3c80851f66109c7d440858cbe40aa017c02f00b7003492c402f801a00bc07586650cc2358c7d380c51ac2109c0738fb1007701bc2409242805f194c05880390bba02f2006c2a9005e117c00686370cc219947e1400d805e116c22f8455014e04440068679020a18dc1b48a1d1f423f5c7f28fdb0bf220dc2758e78801b0a4c128835109e20444091802f00fe029c149803b0c6e116c04e82a9076e00340b581670886016a006c3b7078a18dc128814b001a42ac0b3805b88ee3b02006c4f10262016c176923f001a051c568405b831a55aa01dc369143a00ec01686cb0d5500ee128814b00762fac1bf81b70e2641a201dc251029600ec621800d0d962b4201dc0d9164500be088803b055200bc02d816702d6219202dc02f0256032c01d82a90246016c128817715261ce45b0405b805e04a401d82a90cca198418f80bb1e3100be095803b033e0aa401d802f00b6044400484431bfd016e3328e0a805f044401d8009055200bc180808500b6055422c866502710556088802f0602021402d8129007657cc08880090552113424480eb0273110c31b871d1d810216094816702d204e48b180d102d6056a02dc02f022200ec0048e9f03563c4413a80b7088500be088803b00120aa40aa8ee9034600bc2218e9e805f16a40178129063e122478a805b010a1bdc85390bb21ee188c20080b708b23c4a0d1c12b0076067a0aac12b007605540cfc11102ce05ac091800d03ea0aa406c9405035d0556088803b00120aa40aa86650c6e3bd42ce81b51d82016c2268ec482ef00340c8816b01b206ba0aac6650885)))) (q (q (ReplayFast.packedGroup 6 0x1a7c0bf80e70b62452c283402f805e00860038123082e0a6410f802104de027437e402f804a002408b8051007e0214094812b020600f4026802f0afe03cc1508096805f001c08b803f010a04ac0948103005e043c0448533035203fc012800900c6059c006809705660aac01a406386ae369a017c00704fe01240178052809b014401f80ff000e114c22c804d0087387c7918f450e3a3dba01ec051007e04a4087958b025600f40658117010a0094004804307921d64208874e80a31b449ba806f0c66099c31b8063004a0144004406f800e00949ba863700c60024006806f02a60d6c0284073987e005c0aa406f82164dd4003800d043e01bc0538637004a0024ac58043016e3daa037c007014e115c8ae815480c7001c29c811701a205ac11b80d50c660032021cae3247e2d8201dc03f000e11342298564805f3f840794021837a001c0d387a08027164c33940118252001c399815c800f02640038043002200fc04780e70052008424d81e70076018c0e8802f0025018e008803f0052001c010849b03ce009404c80df011a039c031854708de010c18b81270076026c03780f3002619cc138837b04f217dc62b825c80df004401f8029000e008424d81e7004a026406f808d01ce018c2a3846f008600ec1a3808f01aa18dc009838d0bee19ca010c011007e00a404c80e70086018c0f4810308e200ec249401180860264012801103c6034401483170251004600880430252122404c80210112023405e4021802204ac04c802501ce020c0104011808604a4014809900221d7c073806e8023010c0948075013204ac01280110afe0372037c043013201b68be80208087026402180730162018c2bb801301f1010e16b832d00da010c062806d000e09dc02181050ce20b5c080406d85ae016a021c03f05ae0a2a003c06d0c12001c037803f00860316090960c808701b4304806f007e0414338802505ae221c021810080df0b5c02d800780520264036860900ba018c01285dd01924bd403a84890b5a040c241867501ce1f5c3af8027000e033c02380dc80db0264036803f01ce00a402e82d7004a0cb406484d3019e121a036c2d708f5018e012813701a500fe07f803f08aa031401f845b08be3da47378f45029e3c8a01fc021024a009426d80d2804303ac0108009007e03ac07a8ee301fe0e3c0f7806f22f2478479a81a11d6100fe0758ee3013203ec01f8489024201b432986770cea17741bd85ad25ea09c47918f731e1e39bc77c806305361ba2036c0fb01ea03f201fc0eb01f603d4093803f00da03f608681ee80db07bc1468653004a0dec036866b1e8a3c3c7b78e931e46042477c40fb871e03d692c80ea812f025c77140eb873601dc72c90d107f6390203bc07721a210fc7a24077887e03ac00e814900121b8403b40eb81ea43440758445088e3962075c0f521a2058c728405f8bae017c0af404fab0634f2022c045009e31440d640b78cca02da06dc05d037902fe34b86e705ee06848e340a5877a008c2cc959c8147216c049d3d7157648fc53c4065879604d202ec01d0a4101460b3889d1d5900f604480d1067203fc00a80bf2ace0eac1d688e32c3e03cc007804b007a01440cd403d9d62022406880ff002a00240cc84fd0c4a1dbc032803d040a015a028c23309b6016a026c117057d00f606d8188804b009400ec111007a008c8688021003900f60888021025e00e6072870708f5009601180150439008600a80230da2009401080a4804b008c01c80fe802b005401e401d80b6043423d401586ba0074088804d002a008c05a802501460bac3088012804b014400e81110046182407591cd039e013497b802480a302d400e8111004607240df812900a24734952801280a300740e4812b008e04a4088801500460bac0fb885902710136085803d8046007401cc11100a9007600a801d014a0844011824f00724a4c1d68133047a03b431980f1136e13dc7328fbb05ca1c2a01cc215007a0f1c00e81c107c20de416c874b20fe0054052824f0422008c02e82910326424c1138043007100f600e80a50382532c00a824f042209644c1896f1bf6266a01cc0f10125007600e835d26ea379c0ec823f03ad00761ef8039009a005400e836701f5007607e80230c1200e402680ff002a00743d08197034e012c02882b9007903f601180390c1216c4231404d802a008c0f5819306ba118c29d81d8807300540118039089e03f41ae819303b2075c19e81972c7e4dd402640fd802a0d7407dc0fb0951024e27b8092807317740118038806700cc4b740fb8486026201ec1050079006618c801881c714fc0e340df895a1482069c521013102a6628840a8107148426d9337020d016670a805902ce078c068812b0252117408b80910106003424182e280b304ac029828504fe0cbc3b44053849a003406f4031801200c403e8167113a3a9a018c12b001a204c08384890062059c0298f3a806304ac00688131e7604ac0068813020e34ac2448053113a00c4703405387fa0f7c0958293020e34ac006861b00a601d4068816b066a01640a0819103fa0da450e837d0b260efc731405980623084add8e06806300c47828f6300b23c62041c2930106059c3b4408381a2038c673801b0ed101ee00480238106008c00a824f04860d6403d408381a601ec01183590485) (q (ReplayFast.packedGroup 6 0x57200bc0050c96005c07b815c802f000401180b30026003400480ff020a105c127850300fe260c005804e801b0004002864b00460032009c0050c96092400080230026115c05940138002008c07f86712372002400380130c0e0b1c034827d0b660b0c076829d08ee3e1a009c001004603fc33891b90012105c12785030026000449a80ec800f03fc002864b000e17741244007800200143258023000e179c006c255092216940594007800a001c1318066800f000408280070b02163400280230bd6106420f80b307be02a4ad780650a51001e10a8005800200140168023000e030408280b500120d2ca3d824f0e460fca005c0012c05001e03d800528f600040168157049d0016002810504360032002c00d0046001c0048017003602841d8800500160084000801b002e008c004800d000e0094050824f02460af423d40218002045c33785b501f2455c915845300d9002e000802300161e4468588c101da102c08385b5003d006e000801709e200140118009001a001c068802b0ef2076c07081410cde006c1a5836906321e440728123049e0db4010401b800a076c336866f001a00ac07080d10ef20ed400b80230012001c00d83190f22041c9978831056d006e31b830a802f001400380ff0cde00341ef84d10002001400380ff0cde54ec05640058002008c00380170036082c048824902ba0344ae1957502ca0012012c001052d006e000801b002e048c05640218002036200dc017020a04fc0f984530475005e00080210036005c006811701fe181c04685b30572087c4ef40218002006c0d280170046002400680070ca6460402e8607236e16cc3158069004245f43c884d309b2009401480eb01ce213462b857b026a2ee46bb814701d90096000800d020a0eb48ab879e8043005c00d91b7000e016a00dc00d000e006c23d8095027e008c00486e1057a1e6200dc00707be101400095c302b9005e00385810c8e006c00b811f083e00e200dc0010c8e1604003935d299e570c20540178002045c2ed85dd091a1244063853d2b8601c492580da8023191c082858b0ce90036000800d03be00ca006c001000e045c0088017011a19c4336800d07be16dc05c840b2b86124a006c001004600244cc80e7001a048c127801b0e3203b416f81948037000408b820d07663fb41c3400d86d2003200bc0011332018478d401380fa03c2008c0010046266400481db01e21c6472f80ed0586035c0ca400f822e164c2d6820325ea40ba006c6371aee3e82003c001004602cc98a800f08aa004c0068007049e002403f8491048e11c43238017002254a48b7801b02ea0f2200dc001076a13c44c18001049e008c00483c30aae006c000824f0aae08243938715036606e40a08a1d27ea47a41a2401b80120d2c28f40118002008c98a80b3001e115422d8001092248ac00880888027000401193150166003c22a81172456041407c400f8002008c059800f0dea106c99580ff262a0574000801181da19b400f400f8002008c98a8144801b000401194db016601ac11780ab082e09cc0918880800f048ca61400580f211a2001c0012bee012c2f04001800200d40178003007e03fc0948565008600ec335857680070084017800101a20094004958b020a024c012800906a6028a000c0070a72045c074802f000203e4338800d056a117c09580cb025203dc2ff85ef09e204140f680250012562c1e483c319421c9438d80c32bda0ccc5474001822e03a4001802f000e07b401a8025001214e4000800f013a0a842a7812b015e009c0098049008e19cc258822d2322151c0318ce68007045c003810308e245040944001805e045c07c80e9000e006c01380a708aa23c400180110cda005c0178653000e12843bf90f9006a00047458f611e763c147a4847700bd000600280011d0a187478a400180023a246ba8f00800320dc00084771d19001679b8f13106e3a1a001c02f0ca6001c08b80e90036009c22a84a10efe413c47880a703da00d424281210ce600c4acf919123d2591c14a800502e6000c79b8f131e7e3bfc1648d14800700bc3298035000e12843c090a700061e143de85a3094d000e79d8e67000648a47a44031805e045c00380a701f204140f68035004a0024ac581430175009e01a80070252120c232401b800e14e401381e7005e045c07c810501d200d40128009283200f400881550ce6115420c812b009a03cc8c880d50036167c2c1805104ca35dc1b480311fae3e8471884cf1f29014608b80e9000e055422a812b00a600bc339919100260094004808107de016419781cb005e194c012800900a2001a00dc11701d2001c0aa84550256014c0178673083201348c881e701f2041401280090aa6151c00d813b0f32016401a8063805e194c0128009000e16ac028c4670b8a129c3dd8783094101360f382250c5618a404f403d822e00bca0c80070a72009c07c810501d207b401a80250012562c336800d056a254c05780a700e600f4079801f017500f633681e7020a045c01289410762151cafa813b095e1a048d68235048a315c09a4035805e001c08b8539034e4cbc8a5840b0b6203342db8673006a03a422d800d025204ac15a8103090a009c0798941242a4e9a01ac02f034e001c205817f0a5e039c01a8417053209bc37e4035805e069c20585850b02) (ReplayFast.packedGroup 5 0x51ec1e683eb02de166c1274003800a192c0018007079642ba003c001000a000c14481ff0046002408a811b001600340038671237e0282003c005000e192c08b805701f1003600280d10031002e000800502360454001884d03fe008c00480070c9619dc91680e70c560064002802303060ec405040038002008c004800709e2001400180f7023a0034007834b001601fc0598123049e013c38c400b800a001c325800b027e000c08e800d000203c401180110011003e000800500060474325800b027e008c00680f10012001c007801198d600447338dfd02461122008c001049e48fc1e4400f8002008c00480050c96002c09f8003001a003c08d957723b60c848c88672801f008c050400d800a000c08d8115023a192c005813f000e00342f281db0ce600040118009011a048c010400d8002003406881e3000a000c08a811d0c96002c09f80230012001c23991552abe4274083800f000257dc10c81812961003606880050006046c08a864b001604fc011831906d1000e002864b000e045c01192310922003400180f8801b000422a80b2800700040028007042a008c32584910f22045c2498471001604fc004800d213a03c40778003041a003e02080110f31003600280070c96124400080ed00c20034226801f2322050a006c08d00d1002e0008007000a192c00592310922114c2ee86070b6616b41e582dd054a03c4071400b8002001c002800d02360454011800f0c960b0c076800b06d2004c11d8e1f08a645f403b4013800200140738671063203c44238cb7003d002e011800d0012001c0058005023a003c66a801301ce005c01490d10ebe0ffa00bc0010046001c00585ef024600dc12740138046001c00780050c9608ec22984e48023048c628400f80020c92006c105000a192c33a80070022003a003c005042a000407f8105000e00143258023001a0a240098c6f2aee02ac995930505720da43388225211619f4307401381fe004c00b887d0119005e0098005001a192c9168249000203fc0828005109a192c2a18023081a001c8dc84170c0e07746cf83688027000407f80130ce2093c01180090a06005c00682010009005e00080ff020a0014006884d1282008c20682890c96057479491bf06d1004e002864b004619cc1ef8009008a4302006c0010026005c1ef80050c96045c01180090036003431393368037000416385032a76093a006c0050d0a008c00480170026003407f81050036105c21080250bca009a012c02306d235dc7ef84491c59006e00286850046002407f81050036046c01385e50049009e0008c6b1cc9009600080218ac6093a00dc0050c96))) (q (ReplayFast.packedGroup 3 0x1fc4379839d001a2394004400d80060f44005c01d0439001e00181f0800b02fc17b83950115000e00080030046081400280a512c24f5c4bb4005822e00040018205000a02944c5802312c2034407484f1247e093c0f68007138e052c0a8843d1151001e08b800101a2000c1028023000a03a40528961131648fc12781ed09e208340a0800b0fd61e2c003400b80020ecc0bc820d02b2000c1ab82f3251e08140688023000a02944b0898b247e093ca4286b70586186c0708239030a1bf462b825f26ad001e25f808701d9001608b800100060814a3d83cd07d605bc1278023000a25840b681610d1225da002c1170002) (q (ReplayFast.packedGroup 2 0x5400480d1022606449ba81410d6e1fac37680910246093c1f4833a800f001400a8762800b0004002824f000e003a002c001001a002c0048011000a25da008c003000215540058009001a03b411e85cb07521f94ac490451376163c10a898a8017000c005400f8006000402a400d8006000411e80ed124a) (ReplayFast.packedGroup 1 0x1400a80090a1a0004002800f002a000c9ba8637186a001c17b8123049d000e001800101da08f430f8005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36004 : (runProg 6 (evenMask 217) (s36004,get4 s36004 0) p36004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h42 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3975 u8 8),(R Z7753 u64 64),(R u1 Z3 1)⟩,⟨Z722,Z4916,Z722,Z722⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R Z2675 u124 124),(R Z6752 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4151,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1039,Z5068,Z1039,Z1039⟩,⟨(R u103 Z2015 103),Z6146,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2933 113),(R (R Z7035 u58 58) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,Z4402,Z329,Z329⟩,⟨Z1309,(R Z5238 u102 102),Z1309,Z1309⟩,⟨Z2251,(R Z6354 u88 88),Z2251,Z2251⟩,⟨Z3372,(R (R Z7414 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z543,(R Z4764 u8 8),Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z5455 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6518,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3690,(R (R Z7509 u58 58) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u8 8),Z7833,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4942 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1809 103),Z6008,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2749 62),(R Z6819 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z183,Z4200,Z183,Z183⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6206,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R u60 Z3060 60),(R (R Z7191 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z380,Z4531,Z380,Z380⟩,⟨Z1357,Z5298,Z1357,Z1357⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6390 u58 58),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3458,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z568,(R (R (R Z4790 u8 8) u20 20) u102 102),Z568,Z568⟩,⟨(R u29 Z1506 29),Z5515,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),Z6556,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3739,(R (R Z7640 u58 58) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4061,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z925,(R Z4970 u102 102),Z925,Z925⟩,⟨Z1833,Z6048,Z1833,Z1833⟩,⟨(R Z2810 u39 39),(R Z6847 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4256 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R Z5148 u102 102),Z1148,Z1148⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u63 Z3229 63),(R Z7254 u58 58),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R u91 Z1408 91),(R Z5346 u20 20),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2324 109),Z6430,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3527,(R (R (R Z7450 u16 16) u58 58) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z599,(R Z4820 u8 8),Z599,Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5598,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2574,(R Z6592 u58 58),Z2574,Z2574⟩,⟨Z3811,(R Z7674 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4105,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z5016,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1865 u104 104),Z6088,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u40 Z2852 40),(R (R Z6936 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z281,Z4330,Z281,Z281⟩,⟨Z1200,(R Z5203 u20 20),Z1200,Z1200⟩,⟨Z2232,(R (R Z6322 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3320,(R (R Z7305 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z502,(R Z4740 u8 8),Z502,Z502⟩,⟨Z1450,(R Z5404 u20 20),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6470 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3618,(R (R Z7474 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4863 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5713,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3866,(R Z7715 u58 58),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u8 8),(R Z7758 u64 64),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),Z4923,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1762 u106 106),Z5974,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2679 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4166,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),(R Z5077 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),(R Z6158 u58 58),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7073 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4426,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1330 u58 58),Z5258,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6362,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3384,(R (R Z7419 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z4771 u8 8),Z547,Z547⟩,⟨(R u93 Z1494 93),(R Z5464 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6528,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3708,(R Z7528 u58 58),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R Z4029 u8 8),(R (R Z7841 u58 58) u64 64),Z35⟩,⟨Z883,(R Z4948 u20 20),Z883,Z883⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨Z2764,(R (R Z6828 u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z187,Z4211,Z187,Z187⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z6224 u58 58),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4539,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1389 91),(R Z5314 u20 20),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6398 u64 64),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3465,(R (R Z7437 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z575,(R Z4799 u8 8),Z575,Z575⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5536,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2529 49),Z6564,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3759,(R Z7647 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4980,Z932,Z932⟩,⟨(R u40 Z1837 40),(R Z6056 u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2820,(R Z6853 u58 58),Z2820,Z2820⟩⟩,⟨⟨Z244,(R (R Z4277 u20 20) u102 102),Z244,Z244⟩,⟨Z1155,(R Z5159 u102 102),Z1155,Z1155⟩,⟨Z2205,(R (R Z6294 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7278,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4608 u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u91 Z1412 91),(R (R Z5364 u20 20) u102 102),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2359 109),(R Z6440 u58 58),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3546,(R (R Z7455 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z606,(R Z4828 u8 8),Z606,Z606⟩,⟨(R u93 Z1582 93),Z5604,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R Z6600 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3821,(R (R Z7681 u64 64) u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R Z5025 u102 102),Z1018,Z1018⟩,⟨(R Z1870 u104 104),Z6096,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2862 u64 64),(R (R Z6941 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z290,(R Z4336 u102 102),Z290,Z290⟩,⟨Z1216,Z5212,Z1216,Z1216⟩,⟨Z2238,(R (R Z6330 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3328,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z509 u106 106),(R Z4746 u8 8),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1465 u124 124),Z5421,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6480 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3633,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4872 u8 8) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5738,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3875,(R Z7724 u58 58),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u8 8),Z7782,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R Z4928 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1787 u39 39),(R Z5982 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z174,Z4172,Z174,Z174⟩,⟨(R u93 Z1083 93),(R Z5083 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6174 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2999,(R (R Z7080 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z340,Z4446,Z340,Z340⟩,⟨Z1344,Z5264,Z1344,Z1344⟩,⟨Z2260,Z6374,Z2260,Z2260⟩,⟨Z3427,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u91 Z554 91),(R Z4778 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1498 93),(R Z5476 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z6536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3715,(R (R Z7565 u58 58) u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4035 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u20 20),Z4956,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u40 Z1824 40),(R Z6026 u64 64),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2783 u102 102),(R Z6836 u58 58),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z191,(R Z4219 u102 102),Z191,Z191⟩,⟨Z1140,Z5121,Z1140,Z1140⟩,⟨(R Z2133 u106 106),Z6238,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4556 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1395 91),(R Z5323 u20 20),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2316 109),Z6410,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3491,(R (R (R Z7441 u16 16) u58 58) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z585,(R (R Z4804 u8 8) u102 102),Z585,Z585⟩,⟨(R u93 Z1531 93),Z5546,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6576,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3764,(R Z7654 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z957 u20 20) u27 27),Z4986,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R Z2835 u127 127),(R Z6868 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z264,(R Z4295 u20 20),Z264,Z264⟩,⟨Z1170,Z5179,Z1170,Z1170⟩,⟨Z2212,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2212,Z2212⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4694,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u60 Z1429 60),(R (R Z5373 u20 20) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6448 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3566,(R (R Z7459 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z613 u80 80),(R Z4834 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1606,(R Z5620 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2588 49),Z6638,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3829,(R (R Z7687 u64 64) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,(R Z5057 u20 20),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6112 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2877,Z6952,Z2877,Z2877⟩⟩,⟨⟨(R Z297 u102 102),Z4354,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1260 29),Z5218,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2242,(R (R (R Z6338 u16 16) u58 58) u80 80),Z2242,Z2242⟩,⟨Z3337,(R (R Z7405 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z513,(R Z4753 u8 8),Z513,Z513⟩,⟨(R u29 Z1475 29),Z5427,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6490 u64 64) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3642,(R (R Z7484 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4904,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5756 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),Z6694,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3879,Z7734,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3998 u8 8),(R Z7820 u58 58),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4937 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1797 103),Z5996,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2731,(R (R Z6789 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z178,(R Z4190 u20 20),Z178,Z178⟩,⟨Z1106,Z5091,Z1106,Z1106⟩,⟨(R u40 Z2041 40),Z6190,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u63 Z3016 63),(R Z7127 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4454,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,Z5273,Z1353,Z1353⟩,⟨Z2277,Z6382,Z2277,Z2277⟩,⟨Z3451,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4785 u8 8) u20 20),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1502 29),Z5499,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),Z6548,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3722,Z7590,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4962,Z920,Z920⟩,⟨Z1828,Z6038,Z1828,Z1828⟩,⟨Z2787,Z6842,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z4235,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R Z5139 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6256,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7235 u58 58) u88 88),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4572,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1403 91),(R Z5335 u20 20),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2320 109),Z6422,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,(R (R Z7446 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z590 u16 16),(R Z4813 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5555 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3794,(R (R Z7659 u64 64) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z5006,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1858,Z6080,Z1858,Z1858⟩,⟨Z2844,(R Z6873 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z268 u8 8),Z4316,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1196 u88 88),(R Z5197 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,(R (R Z6310 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7301 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z491,(R (R Z4735 u8 8) u20 20),Z491,Z491⟩,⟨(R u91 Z1442 91),(R (R Z5384 u20 20) u102 102),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6458 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3613,(R (R Z7470 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z617 u80 80),(R Z4854 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5643,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6648,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3859,(R Z7696 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z5062,Z1035,Z1035⟩,⟨(R u40 Z1937 40),Z6130,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6989 u58 58),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z314,Z4382,Z314,Z314⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5230,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u42 Z2246 42),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3353,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z536 u27 27),(R Z4758 u8 8),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1486 93),Z5437,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6498,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3651,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z718 u80 80),Z4908,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5803 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R (R Z6708 u58 58) u64 64),Z2664,Z2664⟩,⟨Z3883,Z7748,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u8 8),Z7754,(R u1 Z8 1)⟩,⟨Z741,Z4917,Z741,Z741⟩,⟨(R (R Z1759 u102 102) u106 106),Z5966,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2676 u124 124),Z6754,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z163 u8 8),Z4152,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1040 u88 88),Z5069,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2016 103),Z6148,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2934 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4403,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1310,Z5241,Z1310,Z1310⟩,⟨(R u60 Z2252 60),(R Z6356 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3373,(R (R Z7416 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4768 u8 8) u20 20),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1491 93),Z5458,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z6520,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3691,(R (R Z7511 u64 64) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u8 8) u102 102),(R Z7834 u58 58),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4943 u20 20) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨Z2750,(R Z6822 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z184,Z4202,Z184,Z184⟩,⟨Z1117,Z5098,Z1117,Z1117⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6210,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u60 Z3061 60),(R (R Z7193 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4535,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5299,Z1358,Z1358⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6392 u58 58),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3460,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z569,(R (R Z4793 u8 8) u20 20),Z569,Z569⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5516,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2525 49),(R Z6558 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3741,(R (R Z7642 u64 64) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z4973,Z926,Z926⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨(R u103 Z2816 103),Z6849,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4258 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,Z5151,Z1149,Z1149⟩,⟨Z2197,(R Z6282 u58 58),Z2197,Z2197⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7259,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z465,(R Z4600 u102 102),Z465,Z465⟩,⟨(R u91 Z1409 91),(R Z5347 u20 20),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2325 109),Z6432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,(R (R Z7451 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z600,(R Z4821 u8 8),Z600,Z600⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5599 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,Z6594,Z2575,Z2575⟩,⟨Z3813,(R (R Z7675 u58 58) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u91 Z980 91),Z5017,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1866 u104 104),(R Z6090 u58 58),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2853,(R (R Z6937 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z284,Z4331,Z284,Z284⟩,⟨Z1203,(R Z5204 u20 20),Z1203,Z1203⟩,⟨Z2235,(R (R Z6324 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3321,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z506,(R Z4741 u8 8),Z506,Z506⟩,⟨Z1451,(R Z5408 u20 20),Z1451,Z1451⟩,⟨(R u109 Z2421 109),(R Z6472 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3619,(R (R Z7475 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4864 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1654 u88 88),(R Z5719 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3868,(R Z7717 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3983 u8 8),Z7776,(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4924,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5976,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2680 u124 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4167,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R Z5078 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2023 103),(R Z6160 u58 58),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7076 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z334,Z4427,Z334,Z334⟩,⟨(R Z1333 u58 58),(R Z5259 u102 102),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u42 Z2257 42),Z6364,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3385,(R (R (R Z7420 u16 16) u58 58) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z548 91),(R Z4773 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1495 93),Z5468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z6530 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3710,Z7547,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4031 u8 8),(R Z7843 u58 58),(R u1 Z36 1)⟩,⟨Z900,Z4952,Z900,Z900⟩,⟨Z1821,(R Z6018 u58 58),Z1821,Z1821⟩,⟨Z2773,Z6829,Z2773,Z2773⟩⟩,⟨⟨Z188,Z4212,Z188,Z188⟩,⟨Z1131,Z5110,Z1131,Z1131⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6230 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z7198 u16 16) u80 80),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4553 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1391 91),(R Z5317 u20 20),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2313 109),(R Z6402 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,(R (R Z7438 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z579,(R Z4800 u8 8),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z6566 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3760,(R Z7648 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z933,Z4981,Z933,Z933⟩,⟨Z1838,Z6058,Z1838,Z1838⟩,⟨(R u103 Z2823 103),Z6863,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z247,(R (R Z4278 u20 20) u102 102),Z247,Z247⟩,⟨Z1158,(R Z5160 u102 102),Z1158,Z1158⟩,⟨Z2209,(R (R Z6296 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7282 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4675,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1413,(R Z5367 u20 20),Z1413,Z1413⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),Z6442,(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3547,(R (R Z7456 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z607,(R (R Z4829 u8 8) u102 102),Z607,Z607⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5608 u102 102),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2579 49),Z6630,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3823,(R (R Z7682 u58 58) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,Z5042,Z1019,Z1019⟩,⟨Z1871,(R Z6098 u64 64),Z1871,Z1871⟩,⟨Z2867,(R (R (R Z6943 u16 16) u58 58) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z294,Z4346,Z294,Z294⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5213 u102 102),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2239,(R (R Z6332 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3331,(R (R Z7401 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z510 u106 106),(R Z4747 u8 8),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1468 29),(R Z5422 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2467,(R (R Z6482 u58 58) u88 88),Z2467,Z2467⟩,⟨Z3635,(R (R (R Z7480 u16 16) u58 58) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z671,(R Z4889 u8 8),Z671,Z671⟩,⟨(R (R Z1658 u80 80) u88 88),Z5739,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6680 u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3876,(R Z7729 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u8 8),(R Z7784 u58 58),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4931,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1788 u39 39),Z5986,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z175,Z4174,Z175,Z175⟩,⟨Z1091,(R Z5084 u20 20),Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),Z6178,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4450,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,(R Z5268 u102 102),Z1347,Z1347⟩,⟨(R u60 Z2261 60),Z6376,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3433,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z555 91),(R Z4779 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1499 93),(R Z5477 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6542,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3716,Z7578,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4036 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u20 20),(R Z4957 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1825 40),Z6030,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6838 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z192,(R Z4220 u102 102),Z192,Z192⟩,⟨Z1141,Z5122,Z1141,Z1141⟩,⟨(R u42 Z2138 42),Z6242,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7228 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z421 1),Z4567,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1396 91),(R Z5330 u20 20),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2317 109),Z6412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R (R Z7442 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z587 u16 16),(R Z4807 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1532 93),Z5547,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3765,(R Z7655 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨(R (R Z958 u20 20) u27 27),Z4987,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1852,Z6068,Z1852,Z1852⟩,⟨Z2840,Z6869,Z2840,Z2840⟩⟩,⟨⟨Z265,(R Z4296 u20 20),Z265,Z265⟩,⟨Z1186,Z5183,Z1186,Z1186⟩,⟨Z2217,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2217,Z2217⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7296 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z479 42),Z4696,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u60 Z1432 60),(R Z5376 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2386 45),(R Z6452 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z614 u80 80),(R Z4849 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5621 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),Z6640,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3830,Z7691,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z5058,Z1029,Z1029⟩,⟨(R u40 Z1925 40),Z6114,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6956 u58 58),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z298 u102 102),Z4355,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5222,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u42 Z2243 42),(R (R (R Z6340 u16 16) u58 58) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3339,(R (R Z7406 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z517,(R Z4754 u8 8),Z517,Z517⟩,⟨(R (R u29 Z1483 29) u61 61),Z5432,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6492 u64 64) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3644,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z696 u46 46),(R Z4905 u20 20),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5757 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2651 u20 20),Z6696,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3880,Z7736,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4000 u8 8),(R Z7822 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4938 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1798 103),Z6002,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2734,(R (R (R Z6790 u16 16) u58 58) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z179,Z4194,Z179,Z179⟩,⟨Z1107,Z5092,Z1107,Z1107⟩,⟨(R u40 Z2042 40),Z6194,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u91 Z3041 91),(R (R Z7173 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u103 Z345 103),Z4513,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1354,(R Z5279 u102 102),Z1354,Z1354⟩,⟨Z2286,Z6384,Z2286,Z2286⟩,⟨Z3452,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z560,(R (R Z4786 u8 8) u20 20),Z560,Z560⟩,⟨(R u29 Z1503 29),Z5510,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z6550,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3733,Z7591,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4966,Z921,Z921⟩,⟨(R u40 Z1829 40),(R (R Z6042 u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2796 63),Z6843,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4236,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1145 u88 88),Z5142,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6258,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7245 u58 58),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4573,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1404 91),(R Z5341 u20 20),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2321 109),Z6424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R (R Z7447 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z591 u16 16),(R Z4815 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1556 29),Z5572,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3795,(R Z7668 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4102,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z968,Z5007,Z968,Z968⟩,⟨Z1859,Z6082,Z1859,Z1859⟩,⟨(R u40 Z2846 40),(R Z6877 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z270 u8 8),Z4318,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1197 u88 88),(R Z5198 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,(R (R Z6312 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3317,(R (R Z7302 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z496,(R Z4736 u8 8),Z496,Z496⟩,⟨(R u91 Z1444 91),(R (R Z5385 u20 20) u102 102),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2409 109),(R Z6460 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3614,(R (R (R Z7471 u16 16) u58 58) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z618,(R Z4855 u8 8),Z618,Z618⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5708 u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6650 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3860,(R Z7702 u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z5063,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1940 40),Z6132,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2893,Z6994,Z2893,Z2893⟩⟩,⟨⟨Z317,Z4384,Z317,Z317⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5231,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u60 Z2248 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3357,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z539,(R (R Z4759 u8 8) u102 102),Z539,Z539⟩,⟨(R u93 Z1487 93),Z5438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),Z6500,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3668,Z7497,Z3668,Z3668⟩⟩,⟨⟨(R Z719 u80 80),Z4910,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R Z6710 u64 64),Z2667,Z2667⟩,⟨Z3884,Z7749,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3978 u8 8),Z7755,(R u1 Z9 1)⟩,⟨Z742,(R Z4921 u20 20),Z742,Z742⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5970 u16 16) u80 80),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2677,Z6755,Z2677,Z2677⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4155 u102 102),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1041 u88 88),(R Z5074 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2019 103),Z6154,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2942,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z331,Z4406,Z331,Z331⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6358,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3375,(R (R Z7417 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z545,(R Z4769 u8 8),Z545,Z545⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z6522 u58 58),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3694,(R Z7519 u58 58),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4027 u8 8),(R Z7836 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4946 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z6012,Z1818,Z1818⟩,⟨(R u62 Z2754 62),(R Z6825 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z185,Z4203,Z185,Z185⟩,⟨Z1119,Z5104,Z1119,Z1119⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z6218,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u60 Z3062 60),(R (R Z7195 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4536,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1359,Z5303,Z1359,Z1359⟩,⟨(R u45 Z2302 45),Z6394,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3462,(R (R Z7434 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z573,(R (R Z4794 u8 8) u20 20),Z573,Z573⟩,⟨(R u29 Z1508 29),Z5532,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R Z6560 u58 58),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3756,(R Z7645 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z4974,Z927,Z927⟩,⟨(R u40 Z1835 40),Z6052,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2817,Z6850,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z232 65),(R Z4262 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1152,Z5152,Z1152,Z1152⟩,⟨Z2198,(R Z6284 u58 58),Z2198,Z2198⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7262 u58 58),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4604 u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u91 Z1410 91),(R Z5348 u20 20),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z601,(R Z4822 u8 8),Z601,Z601⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5602,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2576 49),Z6596,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3816,(R (R Z7677 u64 64) u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,(R Z5023 u102 102),Z985,Z985⟩,⟨(R Z1867 u104 104),(R Z6092 u58 58),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u40 Z2856 40),(R (R Z6939 u16 16) u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z285,Z4332,Z285,Z285⟩,⟨Z1205,Z5209,Z1205,Z1205⟩,⟨Z2236,(R (R Z6326 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3323,Z7383,Z3323,Z3323⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4742 u8 8) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1453,Z5418,Z1453,Z1453⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6474 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3620,(R (R (R Z7476 u16 16) u58 58) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4870 u8 8) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1655 u80 80),(R Z5720 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),(R Z6664 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3873,(R Z7720 u58 58),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u8 8),(R Z7779 u58 58),(R u65 Z20 65)⟩,⟨Z750,Z4926,Z750,Z750⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z172,Z4170,Z172,Z172⟩,⟨(R u93 Z1077 93),(R (R Z5079 u20 20) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6162,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7077 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4430,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1335,Z5262,Z1335,Z1335⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6366,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3422,(R (R Z7421 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u91 Z550 91),(R Z4774 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1496 93),Z5469,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z6532 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3712,Z7552,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4032 u8 8),(R (R Z7852 u58 58) u64 64),(R u1 Z37 1)⟩,⟨Z901,Z4953,Z901,Z901⟩,⟨Z1822,(R Z6020 u58 58),Z1822,Z1822⟩,⟨(R (R Z2781 u102 102) u126 126),Z6832,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z189,Z4215,Z189,Z189⟩,⟨Z1138,Z5117,Z1138,Z1138⟩,⟨(R u109 Z2122 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R (R Z7199 u16 16) u58 58) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z406,(R Z4554 u102 102),Z406,Z406⟩,⟨(R u91 Z1393 91),(R (R Z5318 u20 20) u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2314 109),(R Z6404 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R (R Z7439 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z580,(R Z4802 u8 8),Z580,Z580⟩,⟨(R u93 Z1528 93),Z5538,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6568 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3762,(R (R Z7649 u58 58) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R Z4982 u102 102),Z934,Z934⟩,⟨Z1846,Z6060,Z1846,Z1846⟩,⟨(R u103 Z2829 103),Z6864,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z255,(R (R Z4280 u20 20) u102 102),Z255,Z255⟩,⟨Z1164,(R Z5161 u102 102),Z1164,Z1164⟩,⟨Z2210,(R (R Z6298 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3310,(R Z7284 u58 58),Z3310,Z3310⟩⟩,⟨⟨Z476,Z4676,Z476,Z476⟩,⟨Z1425,(R Z5368 u20 20),Z1425,Z1425⟩,⟨Z2382,Z6444,Z2382,Z2382⟩,⟨Z3550,(R (R Z7457 u16 16) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z611,(R Z4832 u8 8),Z611,Z611⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5612,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2586 49),Z6632,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3824,(R Z7683 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨(R Z1894 u39 39),Z6106,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2868,(R (R Z6944 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z295 u102 102),Z4350,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5216,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2240,(R (R Z6334 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3333,(R (R Z7402 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z511 u106 106),(R Z4751 u8 8),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2473,(R (R Z6484 u58 58) u88 88),Z2473,Z2473⟩,⟨Z3639,(R (R Z7481 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4890 u8 8),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5743,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,(R Z6690 u58 58),Z2626,Z2626⟩,⟨Z3877,(R Z7730 u58 58),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u8 8),(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4932,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1789,Z5990,Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z176,Z4175,Z176,Z176⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨(R (R u103 Z2028 103) u104 104),Z6180,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7118,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u103 Z342 103),Z4451,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2273,Z6378,Z2273,Z2273⟩,⟨Z3434,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z556,(R Z4780 u8 8),Z556,Z556⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R u113 Z2516 113),Z6544,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3718,(R Z7585 u58 58),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4050,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z907 u20 20),Z4960,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1826,Z6034,Z1826,Z1826⟩,⟨(R (R Z2785 u102 102) u126 126),Z6839,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z193,Z4231,Z193,Z193⟩,⟨(R Z1142 u88 88),Z5123,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u42 Z2151 42),(R Z6246 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7229 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1400 91),(R (R Z5331 u20 20) u102 102),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2318 109),Z6414,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3496,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z588 u16 16),(R Z4808 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5553 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3773,(R Z7656 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4085 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),Z5002,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,Z6074,Z1853,Z1853⟩,⟨Z2841,(R Z6871 u58 58),Z2841,Z2841⟩⟩,⟨⟨Z266,(R Z4298 u20 20),Z266,Z266⟩,⟨Z1193,(R Z5193 u20 20),Z1193,Z1193⟩,⟨Z2219,(R (R Z6306 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7298 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z486,(R Z4733 u8 8),Z486,Z486⟩,⟨(R u91 Z1440 91),(R Z5377 u20 20),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6454 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3591,(R (R Z7468 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z615,(R (R Z4850 u8 8) u102 102),Z615,Z615⟩,⟨(R (R Z1629 u16 16) u64 64),Z5638,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6644 u58 58),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3854,Z7693,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,Z5059,Z1030,Z1030⟩,⟨(R u40 Z1928 40),Z6118,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6975 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z299 u102 102),Z4378,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2244 42),(R (R Z6342 u16 16) u80 80),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3351,(R (R (R Z7408 u16 16) u58 58) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4755 u8 8),Z519,Z519⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6494,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3645,(R (R (R Z7486 u16 16) u58 58) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z714,Z4906,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,(R Z6704 u58 58),Z2660,Z2660⟩,⟨Z3881,(R Z7738 u58 58),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u8 8),(R Z7824 u58 58),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4939 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1799,Z6004,Z1799,Z1799⟩,⟨(R u62 Z2736 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z180,Z4195,Z180,Z180⟩,⟨Z1108,(R Z5093 u102 102),Z1108,Z1108⟩,⟨(R u40 Z2044 40),Z6196,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u91 Z3045 91),(R (R Z7188 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u103 Z346 103),Z4515,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1355,(R Z5280 u102 102),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u124 124),Z6386,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3454,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z565,(R (R Z4788 u8 8) u20 20),Z565,Z565⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5511,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3735,Z7601,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,Z4968,Z922,Z922⟩,⟨(R u40 Z1830 40),(R (R Z6044 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2802 63),(R Z6845 u58 58),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z218,Z4239,Z218,Z218⟩,⟨Z1146,Z5143,Z1146,Z1146⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6266,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7248,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4574,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u91 Z1406 91),(R Z5342 u20 20),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3505,(R (R Z7448 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z593,(R Z4816 u8 8),Z593,Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5573,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3799,(R (R Z7670 u58 58) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4103,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z969,Z5008,Z969,Z969⟩,⟨Z1860,Z6084,Z1860,Z1860⟩,⟨Z2847,(R (R Z6932 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z275,Z4319,Z275,Z275⟩,⟨(R Z1198 u88 88),(R (R Z5199 u20 20) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,(R (R Z6314 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3318,(R (R Z7303 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z497,(R Z4737 u8 8),Z497,Z497⟩,⟨(R u91 Z1445 91),(R (R Z5386 u20 20) u102 102),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6466 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3615,(R (R Z7472 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4859 u8 8) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1639,Z5711,Z1639,Z1639⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3861,(R Z7704 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,⟨(R Z1037 u88 88),(R Z5064 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z6134,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z7017,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4386 u102 102),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),Z5236,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨Z3359,(R (R Z7412 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z541 91),(R Z4762 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1488 93),Z5439,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),Z6506,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3675,(R Z7500 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z720 u80 80),Z4911,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨Z2670,(R (R Z6716 u16 16) u80 80),Z2670,Z2670⟩,⟨Z3885,Z7750,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3979 u8 8),Z7757,(R u1 Z11 1)⟩,⟨(R Z746 u16 16),Z4922,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1761 u102 102),(R (R Z5972 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2678 u124 124),Z6758,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4156 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),(R Z5075 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2021 103),Z6156,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7072 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z332,Z4408,Z332,Z332⟩,⟨(R Z1329 u58 58),Z5243,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u42 Z2255 42),Z6360,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3382,(R (R Z7418 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z546 91),(R Z4770 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1493 93),Z5460,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z6524 u58 58),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3707,Z7524,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u8 8),(R Z7840 u58 58),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4947 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1819 40),Z6014,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2757,(R (R Z6826 u58 58) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z186,Z4210,Z186,Z186⟩,⟨Z1127,Z5105,Z1127,Z1127⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z6222 u58 58),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u60 Z3072 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4538,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1388 91),(R Z5313 u20 20),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2306 45),Z6396,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3463,(R (R Z7435 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z574,(R (R Z4795 u8 8) u20 20),Z574,Z574⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5533 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2528 49),Z6562,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3758,(R Z7646 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,Z4975,Z930,Z930⟩,⟨(R u40 Z1836 40),(R Z6054 u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u103 Z2819 103),Z6851,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4270 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z5153,Z1154,Z1154⟩,⟨Z2199,Z6286,Z2199,Z2199⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7275 u58 58),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z471,(R Z4607 u102 102),Z471,Z471⟩,⟨(R u91 Z1411 91),(R Z5363 u20 20),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2328 109),(R Z6438 u58 58),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3545,(R (R Z7454 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z605,(R Z4827 u8 8),Z605,Z605⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R Z6598 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3818,(R (R Z7679 u58 58) u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,(R Z5024 u102 102),Z1017,Z1017⟩,⟨(R Z1869 u104 104),Z6094,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u40 Z2859 40),(R (R Z6940 u16 16) u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z287,(R Z4334 u102 102),Z287,Z287⟩,⟨Z1210,Z5211,Z1210,Z1210⟩,⟨Z2237,(R (R Z6328 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3325,(R Z7387 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z508 u106 106),(R Z4745 u8 8),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1456,Z5420,Z1456,Z1456⟩,⟨Z2435,(R Z6476 u88 88),Z2435,Z2435⟩,⟨Z3632,(R (R Z7477 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4871 u8 8) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5721 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3874,(R Z7722 u64 64),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u8 8) u20 20),(R Z7781 u64 64),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4927,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1786 u39 39),Z5980,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2693 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z173,Z4171,Z173,Z173⟩,⟨(R u93 Z1082 93),(R Z5082 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6170,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7078 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4436 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1342,Z5263,Z1342,Z1342⟩,⟨(R u60 Z2259 60),Z6368,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3424,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z551,(R (R Z4775 u8 8) u102 102),Z551,Z551⟩,⟨(R u93 Z1497 93),(R Z5475 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z6534,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3713,Z7553,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u20 20),Z4955,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u40 Z1823 40),Z6022,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2782 u126 126),Z6833,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z190,Z4216,Z190,Z190⟩,⟨Z1139,(R Z5118 u102 102),Z1139,Z1139⟩,⟨(R u109 Z2128 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4555 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1394 91),(R Z5322 u20 20),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2315 109),Z6408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R (R Z7440 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z581,(R Z4803 u8 8),Z581,Z581⟩,⟨(R u93 Z1529 93),(R Z5542 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6574,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3763,(R (R Z7651 u64 64) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,Z4985,Z936,Z936⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u103 Z2832 103),(R Z6866 u58 58),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z256,(R Z4293 u20 20),Z256,Z256⟩,⟨Z1167,Z5178,Z1167,Z1167⟩,⟨Z2211,(R (R Z6300 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7291 u58 58) u64 64),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z477 42),Z4680,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u60 Z1426 60),(R Z5369 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),(R Z6446 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3564,(R (R (R Z7458 u16 16) u58 58) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z612 u80 80),(R Z4833 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5619 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6636,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3825,(R (R (R Z7686 u58 58) u64 64) u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,Z5047,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2871,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z296 u102 102),Z4352,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨Z2241,(R (R Z6336 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3335,(R (R Z7404 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z512,(R (R Z4752 u8 8) u20 20),Z512,Z512⟩,⟨(R u29 Z1473 29),Z5426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2482 u104 104),(R Z6488 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3641,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4894 u8 8),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5755 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6692 u58 58),Z2628,Z2628⟩,⟨Z3878,(R (R Z7731 u58 58) u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u8 8),Z7818,(R u65 Z25 65)⟩,⟨Z776,Z4933,Z776,Z776⟩,⟨(R u103 Z1796 103),Z5992,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2719 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z177,Z4176,Z177,Z177⟩,⟨Z1096,Z5089,Z1096,Z1096⟩,⟨(R u103 Z2029 103),Z6182,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7125 u58 58),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z343,Z4452,Z343,Z343⟩,⟨Z1349,Z5272,Z1349,Z1349⟩,⟨Z2275,Z6380,Z2275,Z2275⟩,⟨Z3437,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4784 u8 8) u20 20),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1501 29),Z5495,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z6546,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3719,(R Z7587 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4051,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4961,Z908,Z908⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨(R (R Z2786 u102 102) u126 126),Z6841,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨(R Z1143 u88 88),Z5138,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6254,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7232 u88 88),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4571,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1401 91),(R Z5334 u20 20),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R (R Z7444 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z589,(R Z4809 u8 8),Z589,Z589⟩,⟨Z1553,(R Z5554 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3793,(R (R Z7657 u58 58) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4088 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5003 u102 102),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1854,Z6078,Z1854,Z1854⟩,⟨(R u40 Z2843 40),Z6872,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨(R Z1195 u88 88),(R Z5195 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,(R (R Z6308 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7300 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z488,(R Z4734 u8 8),Z488,Z488⟩,⟨(R u91 Z1441 91),(R Z5378 u20 20),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2395 45),(R Z6456 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3595,(R (R Z7469 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z616 u80 80),(R Z4853 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5639,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6646,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3858,(R Z7694 u58 58),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z5060,Z1031,Z1031⟩,⟨(R u40 Z1936 40),(R Z6122 u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6979 u58 58) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z4379,Z300,Z300⟩,⟨(R u93 Z1287 93),Z5225,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z6344 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3352,(R (R Z7409 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z530,(R Z4757 u8 8),Z530,Z530⟩,⟨(R u93 Z1485 93),(R Z5434 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6496,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3649,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z715,Z4907,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,(R (R Z6706 u58 58) u64 64),Z2661,Z2661⟩,⟨Z3882,(R Z7740 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4011 u8 8),(R Z7830 u58 58),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4941 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1808 103),Z6006,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2748 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z181,Z4196,Z181,Z181⟩,⟨Z1111,Z5096,Z1111,Z1111⟩,⟨(R u40 Z2047 40),Z6198,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z347,Z4516,Z347,Z347⟩,⟨Z1356,(R Z5281 u102 102),Z1356,Z1356⟩,⟨(R (R Z2291 u106 106) u124 124),Z6388,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3456,(R (R (R (R Z7431 u16 16) u58 58) u80 80) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z567,(R (R Z4789 u8 8) u20 20),Z567,Z567⟩,⟨(R u29 Z1505 29),(R Z5512 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z6554,Z2522,Z2522⟩,⟨Z3737,(R Z7633 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,Z4969,Z923,Z923⟩,⟨(R u40 Z1831 40),Z6046,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2805 63),Z6846,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4254 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5144,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6270,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7251,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z455,Z4575,Z455,Z455⟩,⟨(R u91 Z1407 91),(R (R Z5343 u20 20) u102 102),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3506,(R (R Z7449 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z595,(R (R Z4817 u8 8) u102 102),Z595,Z595⟩,⟨(R u29 Z1567 29),Z5577,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R Z6590 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3800,(R (R Z7672 u64 64) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z970 91),(R Z5012 u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1864,Z6086,Z1864,Z1864⟩,⟨(R u40 Z2850 40),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z276,Z4326,Z276,Z276⟩,⟨(R Z1199 u88 88),(R Z5202 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,(R (R Z6316 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3319,(R (R (R Z7304 u16 16) u58 58) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z499,(R Z4738 u8 8),Z499,Z499⟩,⟨(R u91 Z1447 91),(R Z5403 u20 20),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2412 109),(R Z6468 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3616,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4862 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1645,Z5712,Z1645,Z1645⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3864,Z7712,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,⟨(R Z1038 u88 88),Z5067,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1949 u46 46),Z6142,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2927 113),(R Z7028 u58 58),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z328,(R Z4388 u102 102),Z328,Z328⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨(R u60 Z2250 60),Z6352,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3366,(R (R Z7413 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z542,(R Z4763 u8 8),Z542,Z542⟩,⟨(R u93 Z1489 93),Z5454,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6508,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3689,(R Z7505 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R Z721 u80 80),(R Z4912 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u42 Z1723 42),Z5956,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2673,(R (R Z6749 u16 16) u80 80),Z2673,Z2673⟩,⟨Z3886,(R Z7751 u58 58),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36004 ok36004)
