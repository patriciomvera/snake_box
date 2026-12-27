import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s25584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954868679756505152) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1008911876090331200) (lf 303139) (lf 303139)) (node (lf 52232104501263) (lf 8707800033984021921814) (lf 52232104501263) (lf 52232104501263)) (lf 1657385143260479568)) (node (node (lf 110510650499207) (lf 7822203192758487072784) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 15570526312) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 15973679214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 44533509398543) (lf 7822284261949826400280) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362575901) (lf 14496628744) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1071984262045827120) (lf 6241820749) (lf 6241820749)) (lf 3490125)) (node (node (lf 100615985488019) (lf 7896026205547059920926) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466154191170060422) (lf 127552744914956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 8781695128555888640080) (lf 7315693637) (lf 7315693637)) (lf 107212048023568))) (node (node (node (lf 4630585349) (lf 13086867532) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 116553870327884) (lf 11745419399) (lf 11745419399)) (node (lf 53331750412305) (lf 14496874534) (lf 53331750412305) (lf 53331750412305)) (lf 7986667575)) (node (node (lf 9597722763) (lf 900799095412162576) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1044926383417786406) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 17181884534) (lf 135804250415303) (lf 135804250415303)) (lf 3490079)) (node (node (lf 1543675923) (lf 711654508132024348) (lf 1543675923) (lf 1543675923)) (node (lf 12819226783) (lf 1153012773199069192) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1071975470918910008) (lf 6375989279) (lf 6375989279)) (lf 3473751)) (node (node (lf 31337759301641) (lf 8265105202209998159902) (lf 31337759301641) (lf 31337759301641)) (node (lf 119310502125765) (lf 127552879132686) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 140753998905462) (lf 7449927751) (lf 7449927751)) (lf 83568118751256))) (node (node (node (lf 1543577607) (lf 1008923970718318659) (lf 1543577607) (lf 1543577607)) (node (lf 1433771) (lf 698140415144149006) (lf 1433771) (lf 1433771)) (node (lf 5839167571) (lf 114361557975096) (lf 5839167571) (lf 5839167571)) (lf 208914457788476)) (node (node (lf 86321394720901) (lf 7379400274593406222360) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925158) (lf 936857584546742342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 972891879862042662) (lf 119311441666201) (lf 119311441666201)) (lf 3359031)) (node (node (lf 117108257235091) (lf 819740899323330588) (lf 117108257235091) (lf 117108257235091)) (node (lf 581699) (lf 9002893888271801679880) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 1153035866970128452) (lf 141302345490641) (lf 141302345490641)) (lf 3195235)) (node (node (lf 972878684850667668) (lf 7822320302841473335342) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 119311039013001) (lf 1153052356020912142) (lf 119311039013001) (lf 119311039013001)) (lf 860263) (lf 107212853313564))) (node (node (node (lf 13355901063) (lf 702640711941718032) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 118757658886164) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771155) (lf 14497136710) (lf 134704738771155) (lf 134704738771155)) (lf 3350935)) (node (node (lf 96216999387271) (lf 7379481339386699038744) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515673) (lf 6124958618387998687240) (lf 1515673) (lf 1515673)) (node (lf 1827037) (lf 140750642249776) (lf 1827037) (lf 1827037)) (lf 3195205)) (node (node (lf 30238650343447) (lf 954848888547278876) (lf 30238650343447) (lf 30238650343447)) (node (lf 954873085387358340) (lf 1044953869933412360) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990885) (lf 1044953874094161990) (lf 1990885) (lf 1990885)) (lf 3391869)) (node (node (lf 990878240020267148) (lf 8265006136212335362102) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 42336231399437) (lf 8707800032884510294036) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 864786790463569966)))) (node (node (node (node (lf 1204357) (lf 1008913531800387648) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 7896161332227578953792) (lf 1368227) (lf 1368227)) (node (lf 100949364581849158054887438) (lf 393252) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16577896691)) (node (node (lf 9731907717) (lf 7379517363785671557136) (lf 9731907717) (lf 9731907717)) (node (lf 1990835) (lf 16509747227) (lf 1990835) (lf 1990835)) (node (lf 65426780905495) (lf 129757942218856) (lf 65426780905495) (lf 65426780905495)) (lf 3211543)) (node (node (lf 44533509398537) (lf 8265042148516679974936) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362592311) (lf 135249057988616) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 140753461166128) (lf 6241755165) (lf 6241755165)) (lf 3440975)) (node (node (lf 118208171532423) (lf 864777995108745246) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 8707691942095406694412) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 9003074071839315427408) (lf 6778560549) (lf 6778560549)) (lf 1008885487811190800))) (node (node (node (lf 2483200005) (lf 117653516156995) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1008922871206674508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223437) (lf 17181229094) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 13624270987) (lf 79170072313872) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 114359611818032) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1098987168514752548) (lf 135804653068487) (lf 135804653068487)) (lf 3260709)) (node (node (lf 14161191059) (lf 8264852999531353325596) (lf 14161191059) (lf 14161191059)) (node (lf 11806208975238779568176) (lf 118756382998536) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 7674737355146901635140) (lf 1827031) (lf 1827031)) (lf 3473755)) (node (node (lf 84122774184073) (lf 819750794927980590) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107132035271) (lf 17181032462) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 1153052362329145452) (lf 6912794663) (lf 6912794663)) (lf 1008889885857701912))) (node (node (node (lf 2617368583) (lf 6715299469142098378768) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 85221681004558) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 130854232637496) (lf 16309199059) (lf 16309199059)) (lf 140753999085790)) (node (node (lf 702640716170477700) (lf 8264843990133075312664) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515577) (lf 118761215713360) (lf 1515577) (lf 1515577)) (node (lf 123709622395033) (lf 9076734924254977064998) (lf 123709622395033) (lf 123709622395033)) (lf 3359035)) (node (node (lf 86321931657349) (lf 7379562406379015110684) (lf 86321931657349) (lf 86321931657349)) (node (lf 1630403) (lf 972886380290555912) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 140751985475652) (lf 141302345441489) (lf 141302345441489)) (lf 3408241)) (node (node (lf 1269787) (lf 954858784151928878) (lf 1269787) (lf 1269787)) (node (lf 7969930299079227113608) (lf 108861583835156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108541542600) (lf 954870333855924252))) (node (node (node (lf 13745036271623) (lf 6715326490739862650896) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218744414351) (lf 85222217875478) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 134153707094086) (lf 134704470319253) (lf 134704470319253)) (lf 3547567)) (node (node (lf 6420178585566483398790) (lf 7895990173451506008088) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499755) (lf 6124985639985762959368) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1071965570347876400) (lf 1827027) (lf 1827027)) (lf 3342661)) (node (node (lf 30238650327047) (lf 1008892084881047580) (lf 30238650327047) (lf 30238650327047)) (node (lf 1630279) (lf 8707908112678497615880) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 140751985492038) (lf 1990887) (lf 1990887)) (lf 3506557)) (node (node (lf 1302559) (lf 100060793241654) (lf 1302559) (lf 1302559)) (node (lf 51132458639373) (lf 108861718052886) (lf 51132458639373) (lf 51132458639373)) (lf 16040911023) (lf 954858784151855150)))) (node (node (node (node (lf 1597575) (lf 109956397858883) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 954873077803089992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1712209) (lf 1769508) (lf 1712209) (lf 1712209)) (lf 958579)) (node (node (lf 10268844169) (lf 7896026197850478526480) (lf 10268844169) (lf 10268844169)) (node (lf 16443138197) (lf 107762541953060) (lf 16443138197) (lf 16443138197)) (node (lf 12618104419007622332438) (lf 130857722298476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440925)) (node (node (lf 114908697059469) (lf 1008889885857775640) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228243487) (lf 118756382900232) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 8707746009480191049784) (lf 14832803997) (lf 14832803997)) (lf 3342675)) (node (node (lf 7895918115861830975622) (lf 900806791993557022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259986953) (lf 8781325797102559870990) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1062977069904658536) (lf 16443613413) (lf 16443613413)) (lf 711652308504789016))) (node (node (node (lf 10000343173) (lf 116553870327875) (lf 10000343173) (lf 10000343173)) (node (lf 15637880969) (lf 85221278351368) (lf 15637880969) (lf 15637880969)) (node (lf 5436416017) (lf 13959299120) (lf 5436416017) (lf 5436416017)) (lf 7986913337)) (node (node (lf 15944059559947) (lf 1008885487811280912) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104703966975552176150) (lf 891813891691561016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 936839987327270950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 1220629) (lf 783712102170083356) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 7305739390291907379208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 9076689904751377694788) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375457)) (node (node (lf 119307280507017) (lf 7379562416274619760686) (lf 119307280507017) (lf 119307280507017)) (node (lf 128106595147913) (lf 7674674275065304383502) (lf 128106595147913) (lf 128106595147913)) (lf 15638257831) (lf 878297595318222876))) (node (node (node (lf 9597689991) (lf 7895891089861657165840) (lf 9597689991) (lf 9597689991)) (node (lf 15839084684) (lf 936833944174329870) (lf 15839084684) (lf 15839084684)) (node (lf 1744981) (lf 114362363281476) (lf 1744981) (lf 1744981)) (lf 17248821441)) (node (node (lf 43432789811215) (lf 7379409281792660979736) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543129) (lf 127557845606504) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627771322520) (lf 1153052357631524902) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3375425)) (node (node (lf 117108257235077) (lf 7896071240443822080028) (lf 117108257235077) (lf 117108257235077)) (node (lf 46734412161093) (lf 1153030365385375752) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 1153052359644790852) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3252619)) (node (node (lf 1286299) (lf 963865983540903982) (lf 1286299) (lf 1286299)) (node (lf 8560262142083443753096) (lf 129752305074196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819) (lf 1008913529384468508))) (node (node (node (lf 9739988966106397196292) (lf 711647911196475408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071952929991475342) (lf 11141341222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307415701) (lf 127557308317776) (lf 119311307415701) (lf 119311307415701)) (lf 3522827)) (node (node (lf 783713206245908614) (lf 819738700165857304) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417835) (lf 8781316786604770230280) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1062963868517138480) (lf 1728667) (lf 1728667)) (lf 3342663)) (node (node (lf 100615582834835) (lf 783713201681711134) (lf 100615582834835) (lf 100615582834835)) (node (lf 98531217821732469624815622) (lf 9003083039456151584776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1153052359779008582) (lf 1925315) (lf 1925315)) (lf 878285499884830736)) (node (node (lf 10551960982613777399822) (lf 8265105215404137693238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947084) (lf 129752439291926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976881) (lf 100060793167926)))) (node (node (node (node (lf 7158066364012550996100) (lf 963880284506996808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 963880277192065096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535523155985) (lf 11140464678) (lf 44535523155985) (lf 44535523155985)) (lf 16443547861)) (node (node (lf 7379382255801213173892) (lf 864770298527350800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134152768077972) (lf 91269867372582) (lf 134152768077972) (lf 134152768077972)) (node (lf 135804250415315) (lf 135255903092846) (lf 135804250415315) (lf 135804250415315)) (lf 3359007)) (node (node (lf 114358941237388) (lf 8265105198911463276568) (lf 114358941237388) (lf 114358941237388)) (node (lf 1581247) (lf 140746615455752) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 1153030368606601272) (lf 6510338127) (lf 6510338127)) (lf 3539285)) (node (node (lf 7896026205551422750854) (lf 954849988058906654) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874249) (lf 107761669537806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 140753327816812) (lf 7449944167) (lf 7449944167)) (lf 864774695835664408))) (node (node (node (lf 13221666949) (lf 123158389325902) (lf 13221666949) (lf 13221666949)) (node (lf 15570763912) (lf 118757658787848) (lf 15570763912) (lf 15570763912)) (node (lf 14027391120) (lf 15972810800) (lf 14027391120) (lf 14027391120)) (lf 206716105719864)) (node (node (lf 9887797105876965343236) (lf 5829873772398985314328) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669479) (lf 936856485035114564) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 972885282792177702) (lf 123709622509781) (lf 123709622509781)) (lf 3359023)) (node (node (lf 10182981044251920580612) (lf 8264925057125391384604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140750441922744) (lf 7305793433487435923464) (lf 140750441922744) (lf 140750441922744)) (node (lf 193520556818512) (lf 8707800059272789360708) (lf 193520556818512) (lf 193520556818512)) (lf 3490145)) (node (node (lf 119309428007061) (lf 7896071250339426730030) (lf 119309428007061) (lf 119309428007061)) (node (lf 128107668906181) (lf 140751985033230) (lf 128107668906181) (lf 128107668906181)) (lf 16577781959) (lf 878307490923020316))) (node (node (node (lf 10134610055) (lf 6715317483540607893520) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 10403086356) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308438262509879364) (lf 130855037943876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3195139)) (node (node (lf 81604190059559036492267526) (lf 7895918115857467949080) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106115288719513) (lf 76974940848136) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 936856480001851440) (lf 778315) (lf 778315)) (lf 3506497)) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 14295474325) (lf 14295474325)) (node (lf 97926681115943859833552900) (lf 8781587002582412951560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 8781587036667273412678) (lf 843843) (lf 843843)) (lf 3539321)) (node (node (lf 1286173) (lf 864791189114060854) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 7674593213570546450452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 893035) (lf 107212987547678))) (node (node (node (lf 9740205143287027277830) (lf 6715398548333900709904) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416622097) (lf 13959299099) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406084) (lf 135253889826896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375377)) (node (node (lf 26939175854093) (lf 8264961083723387158552) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564827) (lf 9127198728) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 140751447654448) (lf 6510321749) (lf 6510321749)) (lf 3375437)) (node (node (lf 118208171548823) (lf 8264925058224903012382) (lf 118208171548823) (lf 118208171548823)) (node (lf 127008023044231) (lf 107761535320076) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 1098997070293794896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 864770297789153296)) (node (node (lf 999886538786652302) (lf 8265042170506912530496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 61028331806735) (lf 7674593214670058078230) (lf 61028331806735) (lf 61028331806735)) (lf 7315726417) (lf 900827140743299136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963875879145463872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 954868679756595264) (lf 319523) (lf 319523)) (node (lf 61028197523471) (lf 9002947939163911618582) (lf 61028197523471) (lf 61028197523471)) (lf 1657385143260282928)) (node (node (lf 10268778631) (lf 7895990169053459496976) (lf 10268778631) (lf 10268778631)) (node (lf 11289920813158002606098) (lf 15838961772) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834291348) (lf 16376332404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277077)) (node (node (lf 26939175837705) (lf 7896071238244798824472) (lf 26939175837705) (lf 26939175837705)) (node (lf 532541) (lf 127552476479496) (lf 532541) (lf 532541)) (node (lf 761941) (lf 140753058463792) (lf 761941) (lf 761941)) (lf 3539277)) (node (node (lf 118208171532435) (lf 8264961087021922041886) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575395639430) (lf 135249326424076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 9003056057440805912656) (lf 7315693605) (lf 7315693605)) (lf 954842291477438480))) (node (node (node (lf 1409392645) (lf 116553870311491) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 117653516173388) (lf 15503581351) (lf 15503581351)) (node (lf 5436465169) (lf 129753513033766) (lf 5436465169) (lf 5436465169)) (lf 16577880279)) (node (node (lf 11476770955) (lf 900799095546380304) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796951) (lf 1071947981182058534) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 118760409694244) (lf 119311441649815) (lf 119311441649815)) (lf 3522847)) (node (node (lf 5570207763) (lf 711654508266242076) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 882780298319101960) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 1098997068683182136) (lf 15101321431) (lf 15101321431)) (lf 3359067)) (node (node (lf 31337759285257) (lf 7084369475098456277038) (lf 31337759285257) (lf 31337759285257)) (node (lf 128106595147973) (lf 129751902421006) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 8781713156148537688168) (lf 7449927719) (lf 7449927719)) (lf 107212584894488))) (node (node (node (lf 2617319431) (lf 5756068777307456864272) (lf 2617319431) (lf 2617319431)) (node (lf 1400971) (lf 10403037198) (lf 1400971) (lf 1400971)) (node (lf 5839151123) (lf 14497022008) (lf 5839151123) (lf 5839151123)) (lf 17249001711)) (node (node (lf 9731940485) (lf 702645109854011416) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925142) (lf 118760544624710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 8707800042780114944038) (lf 123709622493385) (lf 123709622493385)) (lf 3408183)) (node (node (lf 10537312403) (lf 7822239228152575868956) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 9076680864566774104072) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 1044953873959944260) (lf 123709890961617) (lf 123709890961617)) (lf 3309923)) (node (node (lf 7969822186296669536392) (lf 7896107279136445759534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128107132035209) (lf 7674521155976508391444) (lf 128107132035209) (lf 128107132035209)) (lf 860233) (lf 85767142006812))) (node (node (node (lf 13356032135) (lf 7895909104260166680592) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 1044920335634071572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307530389) (lf 127556637229126) (lf 119311307530389) (lf 119311307530389)) (lf 3449251)) (node (node (lf 96217938927759) (lf 783709903146827800) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953526425) (lf 972855593964519432) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 936857579513495600) (lf 1810643) (lf 1810643)) (lf 3227973)) (node (node (lf 47830836387863) (lf 963856087936237596) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026930679425286276) (lf 1062968268442927112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 1062968272603676742) (lf 1876163) (lf 1876163)) (lf 3416479)) (node (node (lf 120956816408724) (lf 900819986133090358) (lf 120956816408724) (lf 120956816408724)) (node (lf 59928820162629) (lf 9076734914359372414996) (lf 59928820162629) (lf 59928820162629)) (lf 7449960527) (lf 900815593925050414)))) (node (node (node (node (lf 1597573) (lf 109956263641155) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 8265096213702441074752) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 13153894436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880275)) (node (node (lf 110510650499205) (lf 819734302119346192) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282388627) (lf 16510050422) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 130857453863016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424537)) (node (node (lf 10035389090457605750796) (lf 83568118824984) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362592303) (lf 17180983304) (lf 4362592303) (lf 4362592303)) (node (lf 761885) (lf 7305793459875714990136) (lf 761885) (lf 761885)) (lf 3457359)) (node (node (lf 118209782210711) (lf 7822284265248361283614) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 1153049057351761932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1153051260938453072) (lf 15906709733) (lf 15906709733)) (lf 1008913528579162128))) (node (node (node (lf 4630683653) (lf 123156241842252) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 1008923970718318668) (lf 12416508041) (lf 12416508041)) (node (lf 53331750395921) (lf 12348489776) (lf 53331750395921) (lf 53331750395921)) (lf 16577650871)) (node (node (lf 13624500363) (lf 954842291477512208) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 14496784432) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 129756868476964) (lf 135804116066455) (lf 135804116066455)) (lf 3309861)) (node (node (lf 12013723795) (lf 6715398554930970476572) (lf 12013723795) (lf 12013723795)) (node (lf 11806208975238779568176) (lf 1044909887320358920) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 972886384317087812) (lf 14967038111) (lf 14967038111)) (lf 3490139)) (node (node (lf 101715094462613) (lf 7822239238048180518958) (lf 101715094462613) (lf 101715094462613)) (node (lf 114912455614601) (lf 1071934784022020110) (lf 114912455614601) (lf 114912455614601)) (lf 16040927463) (lf 1008913529116033048))) (node (node (node (lf 4764852231) (lf 7084234350616960499728) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 828747553117241358) (lf 15771984011) (lf 15771984011)) (node (lf 14295916691) (lf 135252279214136) (lf 14295916691) (lf 14295916691)) (lf 140753998954686)) (node (node (lf 1171471) (lf 6420178589958019465240) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 1044949473161969744) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627905638552) (lf 1153035864956862502) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3391803)) (node (node (lf 10537345173) (lf 864776895462899740) (lf 10537345173) (lf 10537345173)) (node (lf 1663171) (lf 8560181037701221892104) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 8707908145663846449220) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457393)) (node (node (lf 237595) (lf 963865983540887598) (lf 237595) (lf 237595)) (node (lf 8560226109437932765320) (lf 114359142055956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235) (lf 963856087936163868))) (node (node (node (lf 40133852209159) (lf 7084261372214724771856) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384938639) (lf 1044920335768289302) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007239381) (lf 135253218738246) (lf 134705007239381) (lf 134705007239381)) (lf 3178761)) (node (node (lf 711647915559436422) (lf 8264925054926368129048) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 499739) (lf 7305577260705321746440) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 140750776483888) (lf 1827019) (lf 1827019)) (lf 3162439)) (node (node (lf 47832447049751) (lf 6715398556030482104350) (lf 47832447049751) (lf 47832447049751)) (node (lf 47834058006599) (lf 1153049057083326472) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 8707908146763358076998) (lf 1892547) (lf 1892547)) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 954863182198439990) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 59928551661581) (lf 114359276273686) (lf 59928551661581) (lf 59928551661581)) (lf 131407344877742) (lf 1008901980485607470)))) (node (node (node (node (lf 1204363) (lf 109964249645128) (lf 1204363) (lf 1204363)) (node (lf 1315106069256880132) (lf 963880277192048712) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523156041) (lf 15838576676) (lf 44535523156041) (lf 44535523156041)) (lf 958565)) (node (node (lf 110511187435657) (lf 8264961079325340647440) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443187349) (lf 108862053597220) (lf 16443187349) (lf 16443187349)) (node (lf 12618104422856248573974) (lf 134156257230956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3473693)) (node (node (lf 114908697059465) (lf 954846689524039704) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953575607) (lf 1062924286098178056) (lf 12953575607) (lf 12953575607)) (node (lf 123160135106716) (lf 1153029269094957112) (lf 123160135106716) (lf 123160135106716)) (lf 3375445)) (node (node (lf 7896026205551489900690) (lf 7896107270340352737310) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57729796874309) (lf 91268994875406) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1099005866923688040) (lf 15906676933) (lf 15906676933)) (lf 878288798956634136))) (node (node (node (lf 13221568645) (lf 117653516173379) (lf 13221568645) (lf 13221568645)) (node (lf 12349390984) (lf 882790748243132424) (lf 12349390984) (lf 12349390984)) (node (lf 6510223377) (lf 1769520) (lf 6510223377) (lf 6510223377)) (lf 7986815033)) (node (node (lf 15944059559941) (lf 7896161305839299887120) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407757334) (lf 118759605100600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 140748628820006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863)) (node (node (lf 15944596496403) (lf 783712102304301084) (lf 15944596496403) (lf 15944596496403)) (node (lf 1441187618913452080) (lf 7674674271766769500168) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348688) (lf 1153030369411907652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408225)) (node (node (lf 119309428007063) (lf 864786791067549742) (lf 119309428007063) (lf 119309428007063)) (node (lf 119311039013061) (lf 972891878251429902) (lf 119311039013061) (lf 119311039013061)) (lf 16577847527) (lf 819740898585133084))) (node (node (node (lf 10134560903) (lf 8264825971336519286800) (lf 10134560903) (lf 10134560903)) (node (lf 15839084684) (lf 118757658837006) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158341) (lf 14497120324) (lf 64327135158341) (lf 64327135158341)) (lf 17248813248)) (node (node (lf 43433863553039) (lf 711652309108768792) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953526455) (lf 130856380489838) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 936849882931986480) (lf 778333) (lf 778333)) (lf 3408193)) (node (node (lf 14295441557) (lf 8265006121918684200988) (lf 14295441557) (lf 14295441557)) (node (lf 97926090784102505085681668) (lf 972891877848776712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564909264) (lf 972891882009526342) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408249)) (node (node (lf 1302683) (lf 7896161322331974303790) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 130851816718356) (lf 1663051) (lf 1663051)) (lf 15772246187) (lf 864777994370547742))) (node (node (node (lf 79791760533807327459983364) (lf 7822131135164449013776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071961176664260750) (lf 1269808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 129756331606096) (lf 134704738771093) (lf 134704738771093)) (lf 3244301)) (node (node (lf 783713206178758790) (lf 819738700300075032) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11584834534455200006170) (lf 8707538817509052563464) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 1071971067906097200) (lf 1663131) (lf 1663131)) (lf 3375433)) (node (node (lf 118207768879251) (lf 783713201815928862) (lf 118207768879251) (lf 118207768879251)) (node (lf 98531217821735768159698950) (lf 1153052355618258952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 1044953874765250640) (lf 1925283) (lf 1925283)) (lf 878287698908119056)) (node (node (lf 105014031999119) (lf 900825483691229248) (lf 105014031999119) (lf 105014031999119)) (node (lf 52232238784583) (lf 130851950936086) (lf 52232238784583) (lf 52232238784583)) (lf 7449944145) (lf 954863182198366262)))) (node (node (node (node (lf 1089541) (lf 1008916280780783688) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1008916274136858696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465225) (lf 107763280150566) (lf 5436465225) (lf 5436465225)) (lf 134706416615636)) (node (node (lf 1006739467) (lf 7822284257551779889168) (lf 1006739467) (lf 1006739467)) (node (lf 16376021140) (lf 882796796832153638) (lf 16376021140) (lf 16376021140)) (node (lf 119311441748119) (lf 17181818990) (lf 119311441748119) (lf 119311441748119)) (lf 3408159)) (node (node (lf 114358941237384) (lf 6420178592157042720796) (lf 114358941237384) (lf 114358941237384)) (node (lf 12819292335) (lf 7674593206973476683784) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 8707800052675719594040) (lf 6510338079) (lf 6510338079)) (lf 3359063)) (node (node (lf 1253401) (lf 963857187447865374) (lf 1253401) (lf 1253401)) (node (lf 12101532530700077023300) (lf 108861181181966) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274567) (lf 140753462034542) (lf 7047274567) (lf 7047274567)) (lf 900827138058944536))) (node (node (node (lf 882786900221427845) (lf 963886874261880899) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 1071941932593037320) (lf 1400875) (lf 1400875)) (node (lf 15034097808) (lf 16509747248) (lf 15034097808) (lf 15034097808)) (lf 206715971502136)) (node (node (lf 86321394720907) (lf 6420169582758764707864) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669463) (lf 118760410406980) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 1153029267886997542) (lf 119311441764553) (lf 119311441764553)) (lf 3457327)) (node (node (lf 10182981046450943836164) (lf 7084369465202851627036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17181450430) (lf 7674728314962298044424) (lf 17181450430) (lf 17181450430)) (node (lf 193520556802128) (lf 8781587035567761784900) (lf 193520556802128) (lf 193520556802128)) (lf 3514795)) (node (node (lf 119309428007049) (lf 8265006131814288850990) (lf 119309428007049) (lf 119309428007049)) (node (lf 119310502109321) (lf 1153049057485979662) (lf 119310502109321) (lf 119310502109321)) (lf 16577781927) (lf 900805692213452828))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 85222083559444) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544200348022960848916) (lf 135253084520516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3219847)) (node (node (lf 87420906365067) (lf 8264852997332330070040) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639129) (lf 5460875831733246869512) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 118760409694256) (lf 778267) (lf 778267)) (lf 3522881)) (node (node (lf 14295408773) (lf 7896107269240841109532) (lf 14295408773) (lf 14295408773)) (node (lf 125908377215173) (lf 9002947931467330224136) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 9002947965552190685254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 10478164998020038606868) (lf 864791189248278582) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15772246155) (lf 7674728321559367811092) (lf 15772246155) (lf 15772246155)) (lf 893029) (lf 954849988058832926))) (node (node (node (lf 9740205143287027277828) (lf 7084333429808762830864) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4362477615) (lf 13959913552) (lf 4362477615) (lf 4362477615)) (node (lf 8117540287063797563540) (lf 17181573200) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3408145)) (node (node (lf 44531361898509) (lf 7379562404179991855128) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466539) (lf 107761266884616) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 127557845188656) (lf 6510321741) (lf 6510321741)) (lf 3391821)) (node (node (lf 100615582834823) (lf 7084369466302363254814) (lf 100615582834823) (lf 100615582834823)) (node (lf 1035945575462789314) (lf 108861046964236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 1108004269548552272) (lf 1876069) (lf 1876069)) (lf 878307490117713936)) (node (node (lf 999903581552459926) (lf 105558351380544) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 61028197556295) (lf 936831191234248726) (lf 61028197556295) (lf 61028197556295)) (lf 7315726385) (lf 105558217064483))))) (node (node (node (node (node (lf 1106053) (lf 1008911880586788928) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 963875879145553984) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465414) (lf 1062968269382451222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657385142991847472)) (node (node (lf 13490004103) (lf 8264925050528321617936) (lf 13490004103) (lf 13490004103)) (node (lf 1499315) (lf 15973179502) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 16510550134) (lf 1761367) (lf 1761367)) (lf 3326229)) (node (node (lf 44531361882121) (lf 8265006119719660945432) (lf 44531361882121) (lf 44531361882121)) (node (lf 499741) (lf 129751499767816) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 1071986461069115440) (lf 6241820701) (lf 6241820701)) (lf 3359055)) (node (node (lf 118209782145171) (lf 7379562407478526738462) (lf 118209782145171) (lf 118209782145171)) (node (lf 1646665) (lf 7231952416195958210572) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1153049061915164752) (lf 7852564549) (lf 7852564549)) (lf 954870333050617872))) (node (node (node (lf 2483134469) (lf 116561319460940) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 123151745400908) (lf 12282290311) (lf 12282290311)) (node (lf 5436448841) (lf 130853024677926) (lf 5436448841) (lf 5436448841)) (lf 16577880247)) (node (node (lf 13624254603) (lf 7822320286348798918672) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 107762541953072) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 140750642249764) (lf 135804250415255) (lf 135804250415255)) (lf 3178789)) (node (node (lf 3422740499) (lf 7822131141761518780444) (lf 3422740499) (lf 3422740499)) (node (lf 1564831) (lf 891787497708060680) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 1108004267937939512) (lf 1843423) (lf 1843423)) (lf 3391835)) (node (node (lf 1261038683667218452) (lf 7379517380278345973806) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 110514274869385) (lf 130851414065166) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1153051262549065832) (lf 7986798663) (lf 7986798663)) (lf 954846689523949592))) (node (node (node (lf 4764803079) (lf 5829855753602429288464) (lf 4764803079) (lf 4764803079)) (node (lf 1925291) (lf 85221680906254) (lf 1925291) (lf 1925291)) (node (lf 102158438002440724053245970) (lf 127555697705016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17249001695)) (node (node (lf 10537279629) (lf 702645109988229144) (lf 10537279629) (lf 10537279629)) (node (lf 9076626847213796245654) (lf 1044943975603830854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493337) (lf 8781587019075087368230) (lf 123709622493337) (lf 123709622493337)) (lf 3424567)) (node (node (lf 117108525670547) (lf 7896026204447548293148) (lf 117108525670547) (lf 117108525670547)) (node (lf 680003) (lf 1153029265873731592) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 1062968272469459012) (lf 141302345474265) (lf 141302345474265)) (lf 3285391)) (node (node (lf 972878684850667656) (lf 8265042160611307880494) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128107668906121) (lf 8707538824106122330132) (lf 128107668906121) (lf 128107668906121)) (lf 15638257865) (lf 107212853329948))) (node (node (node (lf 7305658333200028598407) (lf 8264843985735028801552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 1071941933398343700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470319301) (lf 129755660517446) (lf 134704470319301) (lf 134704470319301)) (lf 3482023)) (node (node (lf 96217938911371) (lf 783709903281045528) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 9002650693891923230728) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 118760543928368) (lf 1810635) (lf 1810635)) (lf 3260741)) (node (node (lf 47832447000599) (lf 1008892084881031196) (lf 47832447000599) (lf 47832447000599)) (node (lf 8412670170696942895236) (lf 1071975467697684488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 1071975471858434118) (lf 1876131) (lf 1876131)) (lf 3441021)) (node (node (lf 120956816408716) (lf 900819986267308086) (lf 120956816408716) (lf 120956816408716)) (node (lf 44535388872717) (lf 140751985082388) (lf 44535388872717) (lf 44535388872717)) (lf 7449731119) (lf 95662612439086)))) (node (node (node (node (lf 1138823) (lf 109964249628744) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 8265105220901695832128) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 13288128548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1108019665060905138)) (node (node (lf 10268778629) (lf 819734302253563920) (lf 10268778629) (lf 10268778629)) (node (lf 16308953267) (lf 2097307) (lf 16308953267) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 135255500439656) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3375389)) (node (node (lf 10035389090457605750792) (lf 954846689524023320) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362592287) (lf 747672307484622856) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 7674728341350577111096) (lf 15101305045) (lf 15101305045)) (lf 3490127)) (node (node (lf 118209782145159) (lf 7896071241543333707806) (lf 118209782145159) (lf 118209782145159)) (node (lf 57729796874311) (lf 82472901722126) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 9076870055333542608976) (lf 16443580645) (lf 16443580645)) (lf 702645109250031640))) (node (node (node (lf 4630814725) (lf 123151745384515) (lf 4630814725) (lf 4630814725)) (node (lf 15637880999) (lf 10402988040) (lf 15637880999) (lf 15637880999)) (node (lf 5436448785) (lf 13153894448) (lf 5436448785) (lf 5436448785)) (lf 1112522164304265398)) (node (node (lf 7453250302387237781643) (lf 963849490866470928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 127553751547952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 17181638692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326245)) (node (node (lf 14161207443) (lf 7084333436405832597532) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702584) (lf 140746615554056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 8560181070686570725444) (lf 1826975) (lf 1826975)) (lf 3539291)) (node (node (lf 119307280507029) (lf 7896026214343152943150) (lf 119307280507029) (lf 119307280507029)) (node (lf 128107668906183) (lf 1153012773601722382) (lf 128107668906183) (lf 128107668906183)) (lf 16577798375) (lf 711654507528044572))) (node (node (node (lf 2617434119) (lf 7379382255796850196496) (lf 2617434119) (lf 2617434119)) (node (lf 1392780) (lf 882790748645785614) (lf 1392780) (lf 1392780)) (node (lf 14430134419) (lf 17181376568) (lf 14430134419) (lf 14430134419)) (lf 140753462083774)) (node (node (lf 25839664226315) (lf 6715326495137909162008) (lf 25839664226315) (lf 25839664226315)) (node (lf 4362543159) (lf 1062963868517138459) (lf 4362543159) (lf 4362543159)) (node (lf 977398781112287384) (lf 1044953871946678310) (lf 977398781112287384) (lf 977398781112287384)) (lf 3522875)) (node (node (lf 117108525703317) (lf 864776895597117468) (lf 117108525703317) (lf 117108525703317)) (node (lf 1728707) (lf 9002902895471056437256) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 1153049061109858372) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3482023)) (node (node (lf 253979) (lf 1008901980485681198) (lf 253979) (lf 253979)) (node (lf 8560262138234951729288) (lf 14496727060) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 963877533110681628))) (node (node (node (lf 13745036271621) (lf 7379409277394614468624) (lf 13745036271621) (lf 13745036271621)) (node (lf 855780147877691534) (lf 1071941933532561430) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 17181491270) (lf 121510599237781) (lf 121510599237781)) (lf 3211529)) (node (node (lf 783705509597364358) (lf 7084369463003828371480) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 516147) (lf 7674512142180183867400) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 118761215098928) (lf 1826971) (lf 1826971)) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 7084333437505344225310) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98530627489893313900199942) (lf 9003074032256896827400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 1153049061244076102) (lf 1892515) (lf 1892515)) (lf 3383707)) (node (node (lf 10551960965571011592206) (lf 963870381587398710) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114947140) (lf 14496743446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976937) (lf 864791188510081078)))) (node (node (node (node (lf 1597579) (lf 954873085252239432) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1008916274136842312) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 16509747236) (lf 53331750412365) (lf 53331750412365)) (lf 958549)) (node (node (lf 13490069641) (lf 7379562399781945344016) (lf 13490069641) (lf 13490069641)) (node (lf 12349489300) (lf 14496784420) (lf 12349489300) (lf 12349489300)) (node (lf 103367511432038389123694614) (lf 135255768875116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490077)) (node (node (lf 114908697043081) (lf 963853888912998424) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953575599) (lf 1071931485487136776) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 7674737348549831868472) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 7896026202252887867526) (lf 8265042151815214858270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535120437257) (lf 9529851918) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1108013066178445416) (lf 16443547845) (lf 16443547845)) (lf 819738698689306648))) (node (node (node (lf 10000375941) (lf 117660831105102) (lf 10000375941) (lf 10000375941)) (node (lf 15570763942) (lf 891797947497889800) (lf 15570763942) (lf 15570763942)) (node (lf 123709085524113) (lf 15570108464) (lf 123709085524113) (lf 123709085524113)) (lf 7852597305)) (node (node (lf 42333143965709) (lf 8265096187314162008080) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957911) (lf 1071957876786708536) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7674674288259443916838) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326247)) (node (node (lf 15944596496389) (lf 7822203199355556839452) (lf 15944596496389) (lf 15944596496389)) (node (lf 141300197744825) (lf 972878683709046792) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818524) (lf 972891881875308612) (lf 193520556818524) (lf 193520556818524)) (lf 3440993)) (node (node (lf 101715094446217) (lf 864786791201767470) (lf 101715094446217) (lf 101715094446217)) (node (lf 128107132035269) (lf 8707800029585975410702) (lf 128107132035269) (lf 128107132035269)) (lf 16040911047) (lf 878301993364799516))) (node (node (node (lf 11208302727) (lf 5829873768000938803216) (lf 11208302727) (lf 11208302727)) (node (lf 1933452) (lf 1044920335231418382) (lf 1933452) (lf 1933452)) (node (lf 46734814781461) (lf 127556503011396) (lf 46734814781461) (lf 46734814781461)) (lf 3162371)) (node (node (lf 25840603750407) (lf 711652309242986520) (lf 25840603750407) (lf 25840603750407)) (node (lf 1515703) (lf 1071984265065775208) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 140749836845104) (lf 761931) (lf 761931)) (lf 3440961)) (node (node (lf 10537312389) (lf 900805692481929244) (lf 10537312389) (lf 10537312389)) (node (lf 97926681079912863791333380) (lf 8560226073697495678984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214430691536) (lf 8560226107782356140102) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424633)) (node (node (lf 1269907) (lf 8265105211006091182126) (lf 1269907) (lf 1269907)) (node (lf 5302231115) (lf 135249863294996) (lf 5302231115) (lf 5302231115)) (lf 1071986469458493610) (lf 86866519416862))) (node (node (node (lf 9740205138888510980100) (lf 7895918111459421437968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664227982) (lf 13154607172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 130855843250256) (lf 134705007206597) (lf 134705007206597)) (lf 3293453)) (node (node (lf 1187857) (lf 7822239225953552613400) (lf 1187857) (lf 1187857)) (node (lf 1564851) (lf 9127100424) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 1098992666072973360) (lf 999920077649821850) (lf 999920077649821850)) (lf 3457353)) (node (node (lf 87421443301511) (lf 7822203200455068467230) (lf 87421443301511) (lf 87421443301511)) (node (lf 127008023060679) (lf 78074720927756) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 1062968273274765392) (lf 1990851) (lf 1990851)) (lf 711647910458277904)) (node (node (lf 122606218043535) (lf 900825483825446976) (lf 122606218043535) (lf 122606218043535)) (node (lf 61028331806791) (lf 135249997512726) (lf 61028331806791) (lf 61028331806791)) (lf 7449944113) (lf 1008906378532118582)))) (node (node (node (node (lf 1409359877) (lf 5235114019) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 8265096218100487585864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523123217) (lf 108862791794726) (lf 44535523123217) (lf 44535523123217)) (lf 2023543)) (node (node (lf 2885787659) (lf 7896071233846752313360) (lf 2885787659) (lf 2885787659)) (node (lf 16376070292) (lf 891803996086911014) (lf 16376070292) (lf 16376070292)) (node (lf 122610110881991) (lf 135256305746036) (lf 122610110881991) (lf 122610110881991)) (lf 3440927)) (node (node (lf 114358941221000) (lf 7084261378811794538524) (lf 114358941221000) (lf 114358941221000)) (node (lf 12819292319) (lf 972868788104249352) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 8781587028970692018232) (lf 6376054863) (lf 6376054863)) (lf 3408215)) (node (node (lf 13745439023113) (lf 963857187447881758) (lf 13745439023113) (lf 13745439023113)) (node (lf 12101532530700077023240) (lf 114358739402766) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274535) (lf 1108019663248212084) (lf 7047274535) (lf 7047274535)) (lf 83567984533528))) (node (node (node (lf 1105927) (lf 1008922871206674499) (lf 1105927) (lf 1105927)) (node (lf 3154468875) (lf 10403020812) (lf 3154468875) (lf 3154468875)) (node (lf 123159329702032) (lf 2097200) (lf 123159329702032) (lf 123159329702032)) (lf 208914994790492)) (node (node (lf 9731940491) (lf 6715317487938654404632) (lf 9731940491) (lf 9731940491)) (node (lf 135801968320663) (lf 1044942876092203076) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 7674737338654227218470) (lf 123709622509769) (lf 123709622509769)) (lf 3522863)) (node (node (lf 86321931657363) (lf 7379517370382741323804) (lf 86321931657363) (lf 86321931657363)) (node (lf 1597507) (lf 972885280778911752) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 9002947964452679057476) (lf 123710025179345) (lf 123710025179345)) (lf 3539297)) (node (node (lf 828746454143238280) (lf 900815588086579246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128106595131529) (lf 1153051256509267982) (lf 128106595131529) (lf 128106595131529)) (lf 15503777959) (lf 900827138327379996))) (node (node (node (lf 13355835527) (lf 7379400270195359711248) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 85222083657748) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509879316) (lf 17181474884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260675)) (node (node (lf 96216999387275) (lf 6715398552731947221016) (lf 96216999387275) (lf 96216999387275)) (node (lf 1581241) (lf 78074452492296) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 1044942872669356080) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 8265042150715703230492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 117111478853765) (lf 9076734907762302648328) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 9076734941847163109446) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 7822284278442500816950) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128656485138570) (lf 7674737328758622568468) (lf 128656485138570) (lf 128656485138570)) (lf 893005) (lf 963857187447791646))) (node (node (node (lf 84122371432583) (lf 7379481334988652527632) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719377) (lf 1769499) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 15571026024) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)) (node (node (lf 26939175854089) (lf 864774696439644184) (lf 26939175854089) (lf 26939175854089)) (node (lf 1400987) (lf 108860778528776) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 17181638704) (lf 794717) (lf 794717)) (lf 3440973)) (node (node (lf 118207768879239) (lf 7379517371482252951582) (lf 118207768879239) (lf 118207768879239)) (node (lf 963880284776317062) (lf 114358605185036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 140751985573968) (lf 7047258181) (lf 7047258181)) (lf 79169938022416)) (node (node (lf 999903581552459918) (lf 954868679756578880) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 43435743043599) (lf 972878684648570902) (lf 43435743043599) (lf 43435743043599)) (lf 7315529777) (lf 105558217089088))))) (node (node (node (node (node (lf 1138821) (lf 1008911876090257472) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 1008911876090347584) (lf 417827) (lf 417827)) (node (lf 100948774286038799349235726) (lf 1153051257046138902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657384043480219696)) (node (node (lf 84122371432581) (lf 7084369458605781860368) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466515) (lf 16375832692) (lf 1466515) (lf 1466515)) (node (lf 65427317907479) (lf 2097368) (lf 65427317907479) (lf 65427317907479)) (lf 3162391)) (node (node (lf 44533509398541) (lf 900803493592891416) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564735) (lf 130851011411976) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 140753326932016) (lf 761933) (lf 761933)) (lf 3408207)) (node (node (lf 100615985488007) (lf 864777994974527518) (lf 100615985488007) (lf 100615985488007)) (node (lf 44535120453701) (lf 7674674273965792755724) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 8781713142954398154832) (lf 7852564517) (lf 7852564517)) (lf 963877532305375248))) (node (node (node (lf 4630618117) (lf 117653516156963) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 963886874261880908) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388905489) (lf 135251071254566) (lf 44535388905489) (lf 44535388905489)) (lf 16577781975)) (node (node (lf 11476787339) (lf 8265042144118633463824) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 108862053597232) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 118760543928356) (lf 135804116164807) (lf 135804116164807)) (lf 3195173)) (node (node (lf 10134659219) (lf 7895918118056491204636) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 936823494652854280) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 140751985377336) (lf 15101321375) (lf 15101321375)) (lf 3440987)) (node (node (lf 1261038683667218440) (lf 819750794793762862) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 119311039013063) (lf 135249460641806) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 1153052362060709992) (lf 7986798631) (lf 7986798631)) (lf 963853888912908312))) (node (node (node (lf 1543626759) (lf 6420151563962208682000) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 747682759824424974) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 129754720993336) (lf 14430150867) (lf 14430150867)) (lf 17248936127)) (node (node (lf 10537246853) (lf 7895909108658213191704) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651826838) (lf 1071965573368102982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307448473) (lf 9002947947960004640806) (lf 119311307448473) (lf 119311307448473)) (lf 3506487)) (node (node (lf 14295408787) (lf 8264961085922410414108) (lf 14295408787) (lf 14295408787)) (node (lf 1614019) (lf 7674737322161552801800) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 1071975471724216388) (lf 141302345474257) (lf 141302345474257)) (lf 3375473)) (node (node (lf 972878684850651272) (lf 95662746730542) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8560262142083443769540) (lf 107762072190996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241481) (lf 954848888547205148))) (node (node (node (lf 1122313) (lf 6420178585559972954128) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 10403102742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 130855172161606) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 96217938911367) (lf 7822203197156533583896) (lf 96217938911367) (lf 96217938911367)) (node (lf 499763) (lf 666607514057605128) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1044943972181000240) (lf 1810587) (lf 1810587)) (lf 3293509)) (node (node (lf 30238650327059) (lf 954848888547295260) (lf 30238650327059) (lf 30238650327059)) (node (lf 1026937276495052932) (lf 140751984984072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 1108004268877463622) (lf 1925351) (lf 1925351)) (lf 3473789)) (node (node (lf 990878240020267148) (lf 8265042165009354391606) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928820162573) (lf 10066722838) (lf 59928820162573) (lf 59928820162573)) (lf 16040943791) (lf 107214061289518)))) (node (node (node (node (lf 1204359) (lf 109962102161480) (lf 1204359) (lf 1204359)) (node (lf 160535408844834) (lf 109956397891656) (lf 160535408844834) (lf 160535408844834)) (node (lf 100949364644899552838074382) (lf 13959299108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007157)) (node (node (lf 13490004101) (lf 7822239221555506102288) (lf 13490004101) (lf 13490004101)) (node (lf 12416606357) (lf 10402267172) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248672278) (lf 17181769832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391773)) (node (node (lf 79724190736521) (lf 963853888912982040) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 891787497707962376) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 972885284000137272) (lf 15101304989) (lf 15101304989)) (lf 3539279)) (node (node (lf 6715326495144419672198) (lf 8265006123018195828766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 44535120453641) (lf 7674521152677973508110) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1153052360450097232) (lf 15638241477) (lf 15638241477)) (lf 878287699444989976))) (node (node (node (lf 9463472261) (lf 123158389325900) (lf 9463472261) (lf 9463472261)) (node (lf 15637733513) (lf 747682759421771784) (lf 15637733513) (lf 15637733513)) (node (lf 6510223433) (lf 13288128560) (lf 6510223433) (lf 6510223433)) (lf 7986913385)) (node (node (lf 1155085) (lf 963849490866487312) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 130852286480432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 140753461166116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 7379481341585722294300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047702576) (lf 7231952413996934955016) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 9002902928456405270596) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 101715094462601) (lf 8264961095818015064110) (lf 101715094462601) (lf 101715094462601)) (node (lf 119310502125705) (lf 140747018207246) (lf 119310502125705) (lf 119310502125705)) (lf 15638257863) (lf 878288799225069596))) (node (node (node (lf 4765048839) (lf 684626313297985552) (lf 4765048839) (lf 4765048839)) (node (lf 1933482) (lf 891797947900542990) (lf 1933482) (lf 1933482)) (node (lf 8929188018558074372242) (lf 108864805060676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135255903944894)) (node (node (lf 25840603766799) (lf 7084261376612771282968) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 1071971070926241872) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 1153051258119880742) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3350935)) (node (node (lf 10268876933) (lf 7822284264148849655836) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 9076689871766028861448) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1153051260133146692) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506545)) (node (node (lf 221195) (lf 954858784151945262) (lf 221195) (lf 221195)) (node (lf 8560262142083443769480) (lf 127553281785876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 1008892084880957468))) (node (node (node (lf 40133852274697) (lf 711647911062257680) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664260774) (lf 1269796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 14497218640) (lf 134704738771141) (lf 134704738771141)) (lf 3293449)) (node (node (lf 783713206245908618) (lf 7379517368183718068248) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516123) (lf 8707529810309797806088) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 1044949469739221040) (lf 1728715) (lf 1728715)) (lf 3293511)) (node (node (lf 87421443301523) (lf 7379481342685233922078) (lf 87421443301523) (lf 87421443301523)) (node (lf 98531217785703672605851654) (lf 1153051256106614792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 1153051260267364422) (lf 1990891) (lf 1990891)) (lf 123158389325859)) (node (node (lf 10551960982613777399830) (lf 1008906378532192310) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344237589254090412032012) (lf 127553416003606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449976913) (lf 100060658950198)))) (node (node (node (node (lf 1597587) (lf 963880277192015939) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 954873077803106376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465229) (lf 2097188) (lf 5436465229) (lf 5436465229)) (lf 16443662549)) (node (node (lf 13490135177) (lf 864770298393133072) (lf 13490135177) (lf 13490135177)) (node (lf 16376070322) (lf 130852286480420) (lf 16376070322) (lf 16376070322)) (node (lf 119311441748167) (lf 17181802604) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 79724123619464) (lf 1008889885857792024) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575583) (lf 1098953083654012936) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 972886383511781432) (lf 6510338135) (lf 6510338135)) (lf 3424597)) (node (node (lf 7896026205551489900678) (lf 86866653708318) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729259970569) (lf 101164599672846) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 140753059381352) (lf 1892455) (lf 1892455)) (lf 819738699561877528))) (node (node (node (lf 13221601413) (lf 123151745400899) (lf 13221601413) (lf 13221601413)) (node (lf 15570616456) (lf 936833943771676680) (lf 15570616456) (lf 15570616456)) (node (lf 15034097864) (lf 15838576688) (lf 15034097864) (lf 15034097864)) (lf 206716105818168)) (node (node (lf 42333143932933) (lf 8265105194513416765456) (lf 42333143932933) (lf 42333143932933)) (node (lf 101717107859607) (lf 891820488761327684) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7674728331454972461094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309867)) (node (node (lf 46731190542357) (lf 7895990175650529263644) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953567416) (lf 1153022668803866632) (lf 12953567416) (lf 12953567416)) (node (lf 1585320401457348688) (lf 8560226106682844512324) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473761)) (node (node (lf 119307280490633) (lf 7822284274044454305838) (lf 119307280490633) (lf 119307280490633)) (node (lf 114912455598217) (lf 8781587005880947834894) (lf 114912455598217) (lf 114912455598217)) (lf 16040911015) (lf 864776894858919964))) (node (node (node (lf 13355786375) (lf 6420169578360718196752) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 1071941932995690510) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 129755526299716) (lf 64327135043605) (lf 64327135043605)) (lf 3187075)) (node (node (lf 43433863667727) (lf 7822131139562495524888) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 1108016360619688046) (lf 12416639129) (lf 12416639129)) (node (lf 778323) (lf 891820483057057840) (lf 778323) (lf 778323)) (lf 3473729)) (node (node (lf 117108525670533) (lf 900805692616146972) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115941660810297348) (lf 8707800026287440527368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 8707800060372300988486) (lf 843877) (lf 843877)) (lf 3449251)) (node (node (lf 1269899) (lf 7379562420672666271798) (lf 1269899) (lf 1269899)) (node (lf 5302214667) (lf 17181081620) (lf 5302214667) (lf 5302214667)) (lf 1941613) (lf 86866653634590))) (node (node (node (lf 9740205143286557491204) (lf 8264852992934283558928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 13288824902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 134154378182736) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 9346855575561) (lf 7896026202248525037592) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 91268592222216) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1107999865461932080) (lf 1810525) (lf 1810525)) (lf 3293515)) (node (node (lf 100615985504407) (lf 7895990176750040891422) (lf 100615985504407) (lf 100615985504407)) (node (lf 118210990497927) (lf 9395634188) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 1071975472529522768) (lf 1990819) (lf 1990819)) (lf 878288798419763216)) (node (node (lf 855771350710796430) (lf 7896107289032050409536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535523106831) (lf 17181098006) (lf 44535523106831) (lf 44535523106831)) (lf 7449747505) (lf 900825483422752832)))) (node (node (node (node (lf 2483101701) (lf 5235114051) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 8265105225299742343240) (lf 12282355879) (lf 12282355879)) (node (lf 6510223439) (lf 114360350015526) (lf 6510223439) (lf 6510223439)) (lf 7986798679)) (node (node (lf 80396297311661228071944203) (lf 8265006115321614434320) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1499191) (lf 936839992360697894) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 17181868148) (lf 122610110881943) (lf 122610110881943)) (lf 3473695)) (node (node (lf 1204243) (lf 7379409283991684235292) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 9002758780282980319240) (lf 1564855) (lf 1564855)) (node (lf 6376054815) (lf 1044953873154637880) (lf 6376054815) (lf 6376054815)) (lf 3424599)) (node (node (lf 31337759301653) (lf 8265096195010743402526) (lf 31337759301653) (lf 31337759301653)) (node (lf 114912455614661) (lf 14496677902) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 140753864687732) (lf 7986864231) (lf 7986864231)) (lf 107212584878104))) (node (node (node (lf 1006706695) (lf 1008922877850550356) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 698139315632504846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 108863999754296) (lf 1728595) (lf 1728595)) (lf 208914994659388)) (node (node (lf 10537246859) (lf 7084252369413516525592) (lf 10537246859) (lf 10537246859)) (node (lf 7010591510958326464662) (lf 1071964473856475204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 972886382303821862) (lf 123709622509721) (lf 123709622509721)) (lf 3195187)) (node (node (lf 10268876947) (lf 819740899189112860) (lf 10268876947) (lf 10268876947)) (node (lf 565315) (lf 8560172030501967134728) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 9076734940747651481668) (lf 141302345490649) (lf 141302345490649)) (lf 3162467)) (node (node (lf 972861642219094152) (lf 900815588220796974) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128107668971721) (lf 9076870019049658892302) (lf 128107668971721) (lf 128107668971721)) (lf 1908841) (lf 85767007789084))) (node (node (node (lf 11208417415) (lf 702640711807500304) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 891797948303196180) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530437) (lf 114362497499206) (lf 119311307530437) (lf 119311307530437)) (lf 3293443)) (node (node (lf 87420906365063) (lf 7084333434206809341976) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526425) (lf 639585916293333000) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287955020955674) (lf 1071964470836232240) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3178821)) (node (node (lf 1237015) (lf 85767142080540) (lf 1237015) (lf 1237015)) (node (lf 1026937276696404162) (lf 1153035862943596552) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925349) (lf 1153035867104346182) (lf 1925349) (lf 1925349)) (lf 3375485)) (node (node (lf 86321998758028) (lf 7896071254737473241142) (lf 86321998758028) (lf 86321998758028)) (node (lf 59928551710789) (lf 972886381095862292) (lf 59928551710789) (lf 59928551710789)) (lf 15906717924) (lf 1008893184392585246))) (node (node (node (lf 9731907719) (lf 783705505234534416) (lf 9731907719) (lf 9731907719)) (node (lf 4362477585) (lf 1769627) (lf 4362477585) (lf 4362477585)) (node (lf 9002984002601856041108) (lf 15839461484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490065)) (node (node (lf 44531361898505) (lf 864774696573861912) (lf 44531361898505) (lf 44531361898505)) (node (lf 104465551409306) (lf 114358336749576) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321693) (lf 1062977062656868400) (lf 6510321693) (lf 6510321693)) (lf 3457357)) (node (node (lf 118209782161559) (lf 819741998700740638) (lf 118209782161559) (lf 118209782161559)) (node (lf 1035937878814244998) (lf 14496661516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 8707908152260916215888) (lf 7047258149) (lf 7047258149)) (lf 79170072240144)) (node (node (lf 8191210140077751713934) (lf 963875879145537600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 61029271330887) (lf 7674728322658879438870) (lf 61029271330887) (lf 61029271330887)) (lf 7047094321) (lf 105558351306816))))))
set_option maxRecDepth 524288 in
private def p25584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3baa78ac5eb0ade18b2789c5a108060dba788c56f0bd53c3e1528ef09e1b06dc01880989e170c646da4483869216bc1d8837e88ff11fc271848286cb0d1c1b241e18a220782784c55f0bd51a1e3ad86869e0f0d1c01b8362851f0a3c17f407b840601ea782c12102d93b762d78349075a3b722b6c56b0ada0062781c25701d9127e24f86ee9e030d242c5803707460d8a77dc58f1df5129e25384f49dff12940ca4efd8a5219323a0c75d0e82156a750c203008601ee2d38ea080f30c8c17f400180f2000403d4efb8746172277cc33f00420d5a77bc5cb0bd539260d58e489ddb0d1c77644b5896a177a747c68f0d351b8674786e09deb080c2d382ab04393bce2d78349075a0dfa776c0391dd93bc610185a904393bbe192852d0c953bb61dc83649dd7096c10d4ee98dde127c10d4ee7864a14b40fd449f8e5e1aca24dc49f093613d2274c25d043512d62b7861a896712cc27484b49dcb018c34c4ee3888e12c22d2c5a509120dc2770c0770cdf1cbc33742c78b72015c1c042c5858a0bd41634edf863237f276ec4a307013b6e0048005031d3b66002819086f70d241bd4ed780ba0dfa76ac15b05393b4e2868ed18a461532767c4a106f53b361da8ecb8b1e1722764c31f0c95065e62181a31799064e0cb800f03253b1e186851b1cc13b1628684c30a99119e23384f49d873ab475f4229863a0c841144ec18a1e3afe292854c9d7b0c6c15f45778aee006275dc12703213ae637d87630e0d3ade2118433085a2892108c201004a084275ac3171b6933ce05080ec99e302840744cef99e233cc2f68cee9bdf074c6f784f49d6708242ddc5bb04513ac632885529c4f0c547134eaf81da090c05082529d5b0d1c28683668aab0c6419d45538aaa13842a946cd85e61b7436646c58eae1b12755c5270a993aa60eb81d101913a9e224860c9d4b02840754ea38416090c00c4e8b808a3a2a750c2a704393a7e18a83369b3b16a41b7c34106dd34966ce86351a493a761a0804f06e13a6e021804f16993a6614282fe9a3f18c468f4e9785fa093274ac6af0cd53a4e096849b089d3a4603a86a78d4e3a3e3ae866c9d1b117c27a4e8b86820dbc03a86eb8dd61d6c3354e89801e004c0754e8788b23a163b287178eae1c5a741c5910bbd3a061dc85c89cff0b3c16889d68427080470a82129cfb0c2c1954e7b86160cb23aac7650c6e198e33187549cf313f431e4355867e0d5273bc75b0dd539d610082109ce7014c04c4e718b561722737c5ff187539b612080a701d12dd65ba810701f22e725bacb7502022df2735c52d064a19326e6c31d1b99398673085349cd314a4315864a9ccf0734187816103dd39960e6831101ae07c26e4c30b1b91398e29b8e61865e397e39c873b0db107ee0e981fa9cbb149472e4dbf8a0e17746df4e5d8ca2396e18c864c9cb3147c0e6816303da395e2478e559c2e1a7232dc03906c11966001865b0cb1394e2e883dc870701841c1468b8eae1a2a1c1c349095616e41c14e518646193a727c58f06bd39362bf82109c770d2471d4e4b88e6132a23ac46508ea13d2146c28d05fd392609381949c8f111c27a4e458b260d9a721ca5709e91b9e39786e69c831d743534e3f875238f62d78e369c77128c1d383808d5b128431646618cc21ab2342c6610d0902b60eb80ac9c7302a4075437d86920df271bc34906fd38d62da8e2d8b7a09ba34cc3491c5919a635185370cd21cf20abc1570d3138ce13482fe9c63199434f4e2f845216dc2dd864e9c5b16f41bf4e2b841208a2714c127031d079628781e49c4f090413941578eda1cc20a2c157028a00620a6c511029938961a483829c47386c29b4e21869216f41c14751841216f411446738ea219ca3a2c1d103c91c163b687048dcb04e437286838e8a1a0a70fc6090c3538763ae86e08e371db438d470b8d1e1cca332c6650e15386e3b087329c331c6c3b6875e9c2f198c38f4e158dce1cbc3554e1382f20712708c1d303ae03aa707c27f04f621f2706cc891c1717c46454e09848209ba703c5ad0b91381663e86351885380e34a87689c0302bc6ffc5d71bf51d2e332874a9bfb0b7c19b420d8416083417f4dfb848209426fcc631188537761848ddc9bef375c1964df58cca19f40854df38da61a3e3b1868e9be3190433fcdd70655199e333867e9bdf04b40fd4ded86960d3427a4deb888211726f4c441091d379e13f832e9bcb18fc098860f08f9378e1968de19bae19026efc2851bb537761968dd70c7d376e12082fe9bb3072c28581da9baf1d843694dd582960cca6e9c30b061226926e8c2db0389373e285863e9b9b074c0bb81fa9b9716342e44dc986060cba6e3c6a50d5f1d6c3574dc581a2148439fc3031b7503c613e8b9481df03bc00680f08db719a436d46bd8cd21af232bc6570e7e156a35dc74d0d751d1e13387470d731db435c4dc3824e00620fec1d303f93706223847c9b7f180c3208dbd8e921d863b187609b77073413f830d065e07c46dcc6d11b6f1db434c46a18e761a826dac2dd066d1a5633386949b67042c34787630cf5078e20f85190a6d05360e8814d03c536c62b7856703a607ec0bc81770c590cce0e881e286630ccc17283309b5f072c27f830103b536b60e6851b061a07ba302c097038d14ee13d85e50c0914e629d84d30a7136ae16583090661) (q (ReplayFast.packedGroup 6 0x362a7dec50d1f79407609881dea03713e4298501987aa0fc280bc6150c6d4056292864ea027177432050118ed63f32807c2870529403618c8336a013030c804500b84820c8c1395009817a0062803c0bd04994016332840aa00719c43b45001844a0afa7ddc5030c6e3eec31f4fff8bba0f547fec6411ff71bfc1f64ff987aa0fb27fbc5dd07d93fd60dc854e9fe716541b14ff1882e14ea097c44b025d3fbe11380e104d91d6636d87589fdb1d8431f4feb8a1e3ec27f4c447095d0a6630782989fcf03140ef4fe58a4612fc2a74fe387aa102a7f0c15305313ea62b08fa89fbf10b46df4fdd8c2a18f27edc5271b993f0e1908fc29fb316e41bd4fd78b16177c2b385c88ba7174c1ee4fd585363f4e17d824e9fa3140c30a863e9f9f13641f84fcd8c2a373a7e5c15906653f2638b845886770c5419d446188c213d27e3c50f06653f160b282ae9f7b148c7de4fc381c61bc27e0c4c50a1a153a7dfc6510aa93ef625c854e8d7b1af43874fbb8cc61d927dcc5b906fd1bfe37f87689f6f1d94331863a9f6b0f7427a4fb38ece1bec1f84fb1818a1d127d7c5931f5b093412285de9f5700e43a14fa98ade177a7d3c21f04d93e9633284069f4701841be4fa18b120842396c3b10e593e7e01f80fd00e100060d18f610d4e00026e1c0591b853e762d4821a9f3708440818e909eab016c7aa4f99803e040c7488f869f2f14943254f9580ba3ca279ec4571e793e4e33286be9f23007c3368e4104013c462b48f109f1f1acc1c2866f00e93e362c38f5700e13d662c48f589f171c742454f89806e0d827c3c57f04213e1624e849709e91a0e3418e749f070e7c7834f818afa3dea7bfc4710cb53df62c783b51e0d3dee1ab83550a0211047bcc3f10df61afa7bbc58704211bae2c786ea89d3168c2744f7580c238f27b9c58906a93da62d78f689ee3161c73a4f6f850a0b0a7b6c5af1dad1a0e34181389ed701d474a821a9ed30ea476b46eb87460d8a039c03f1e261bac0394e73836239ca7b3c3131b693d961c3873a9ec7014408780a11e053d860158e74854b0134152821c9ebf13842584f5d809e16a42744f5b870a162473a8e1506ad1aa602b84828d071a0c3544f59805a39d27abc66d1c8239d219ac653066a193a35ac5a9009e09741fa86b49e0716a402786af1e06086a7aac26b0b6e38aa796c1271e5a3aea231c46d08c53d4e29a8f518cba1cca7a7c2850529092612485789e9b159c2ef4f4b862e0cea7a4c5ab1ded3d1e18f82fe9b5f1a3c6d742b5856a06527a2c5b51c493d0e286847a8e77012439d4f41864a3cfe29681fc828f051c0974f3d8b0a0d5a79dc16506e13ce60198e049e4f0a1414b4f0f93a205ac4d44e838a5a07e2726c4eb0a9938be02b837c8e5b015c3964e058b1e0d8a68fc6d106591db60528e528ec70124793475d8b3a086a3adc5b50701127e24f8ef08e9b162c2e446b58d6a36723a1c59306c502ee05d80188e773cdc2d4825b0d691ce618e86f18a4e07f235ac6f10d6a086a001c68300051cbe2de83808e5b16bc1c045bb8b4216ea395c5cb1d051ca61048e2e8e4f38146414725807e3c9a391c0431dd516961a085a48e23013c78746dd8c5e347a100c2011c99076e0e581da83d707340f541f1839a07c2107c201041d07760e581dc86a70cfc1a94359867e0d620f7c1cd03dd07b60e681ec842f080c10b437186820dc210dc20304350866101821886db0d041b6437386820dca04fc6dd013d1a8e36e86a28d2f1b7434b46718e7619c2386c73b0e711c0639d870c8dff1cec38043d98e5e0f6232fc72f0cbd1bbe39786ee8ceb1cbc33a46fb8e9a1bfa37ac74d0de919f63a6867c8cbb1d8c32e42f38ec60bca37bc7630df51ade3b686b68d831db436042838eba0a0a32ac75b0ca9156e3a1855a89bf1cb426f46cb8e4e137a35fc72909bd1ade39184de8ce31cac26f465d8e4a137a222c71108890f6637b83d885e71b2c17942838d7e0a0a11fc6b7047d027e338809e8007197400146558caa000a32fc65f00053cde2d4804f07ee0dba0f0c1d103c13cd62da837a9e27012c7894f338a1e3aaa769c4b91da53bc60278ef0858f0d241634ed786923b5a114c20904513a4e1a68e929b3b013c6ce4e538696394a732c5211cc9196e1a3865a9c8b0d1c7224e4f868e393a71dc0611c7507960e881e4825f075409743dd86960f720efc1d103bd079e0e881e686c30d1c1b04367868e0d9a1c0c3490701113e1a6844e83f3074c0fc41ff83a607fa0fbc1d303ed373e1828dce86c70d1c1b1435f868e0d7a78ec5b91e3939a618f8e688ea3018c3a84f31888e12b2797c16f00313cb606d80189e57015c794c5b51c6d377e2c98f068d9f0c6c6ef46b58d9e1ad2774c00701d93b3e2dc8ece8e2b1d8c38a4e219be60ca223bc0631c41119e23b84669c3f080c130821a86af0cfc1ab421d840608722ddc2031e26098477442bd80be082415e85ba8eaf164470f44e9840613a238fc4df0e3e1d5c3934f278b3a3baa792c05d1c493c8e2e684f49e43172c2ef44a99d2a01c2253c4a9094d3c7e2d783851c6d3b760308edc88c7118c27a4f1d8692018425583809e3716bc1bfc34900ae0dfa33bc75b0ced3bb62c78eec9e3314942a84eed88e23bb278bc5b10b911b263b686c905e53a062c78e809df716bc77d4eeb8406) (ReplayFast.packedGroup 6 0x3a42cc834907f6156401b909915490fee74b80e906aa16640318a8307f61c9456785f515510fee5528a9b07f6010c5528a4d01fa16ec03a47258b263e0a2ddcaa520de16ea031ca83000a00f4031805d1d521c9407a90dd1f222a42392caa90e4a2a7a569cf81153e010c5694f8185fa0be485790e304d92b4e2ce8ad28e4b294407e90690e492b4e54182fd05f242bc835826c8b331664547c067046d296e07e80748b7719ac357875d21ad0fee06585f507f516661aa80e91d2e16645398a5b00c603f42dd4a5b80c641cc52d8aa914bb03f45284a5ba0fe294c07e8aaa9483297407e8a3e8b3303a474b806306aa2904336866b1c821abc343859914b608046074a5ba0fe080454a459980c60d242ac857d006a019c17e82f914b609cc3a88239056e166473a8a8e8b3316f42cc80630bea2b4c5679097074e12143974a5b81960fec2fa90e3155129062de806300ea00fc2cc90730b7742341fd4599807e425452843fb89e613b427384f11c86438c56743558bfe29ca074ce9700ce2a0c1fd835501d2006c010801f003a16642088a9114b6164c6ef836708e20f3a2ccca83181e2a448428a9481d307440eb80e90b3203d406445998bfe03a42dd804500ea19b47208e1d1506172c05782010b322a442c985de8b772b047548111149e00fc7c88a9281d300d400280c301d239041008a6e81d303a40ea81d30cda1bb403a807701fa066c53b859b06e212147088191147e067452040e983ae074c0228043007e2a74527826b01d116660e480450b3601d4745866b1cee42ec1b84355954e01141aa90e700ea19b47208201151d0d5602281d103ae03d41aa801b01910d5607a81d103ae03242cd80af039200dc8438aa5151e080435286ab1cee1b9c1b7837106aa0f5428e84191f010fee74b859901ea16ec5538aaf008a3aa400d859b015e072401b8aa5151e17cc10086a50d5639dc373836f06e20ffc1fd8f808b7703d427984ed09ce13c407e85f51c863aa40028e108b3316642dd9093008a01d43368e410bea080454b50bb8a3a15f42ff835507aa3dea2ddc01f0bea2a5a2ccc5bb1d2e2a9c557859b2176439c2cc50bb954e082402d90d51d1642ec871c1111c2143560ea81d70036008400c8347154916ee74b82fd05f209bc86a80430b3a438c5538aaf0b7629248728e8b21cf007c54750e583a642ec08880eea1c743542fa8043152e007c7c8cf9100e9435686a8a98a1c315f41aa50b58b521c8a556ca451e262a5a2ccd0b5154e29245568aaf0b32437e2018e8aa1bb0e7c3a150db955a0e5c55250d98b4613a410d82611491435e55090d58bea2a8a711ce230c81434e70890d1821e3a5a787c26108063c3c4b950cf83aa075c2b88573003143362d985eaa1970e1403a46838b0e1a0a748cdc71ce919de17e824e8ab307540eb820900c600620b3c589005a3a4473a40d9840619dc357821b042e03642ac81670ca943262b68e36a18f0fdc53b50c581ea03ba861c00501e5430602d80f2a17f2aa456784e9153d42f628583050c8142ee55483f5154d42e673290b79b720cb285acaad07222a9a1fcd0b107f20fdc56350b38a161902858c4f309da139c2788a511c860fd45274003800604e2857c5b51ded385601685891c2a3e82856c59300660edc1b1507da0fa29d270ace1506a942ae1c68393156d41b617e82f920d942a62c58f2086a71b841a950a795760e5456444a9808612a427450a58b5a193a836c26f20d9428e53a838b14ed42862d08e8aa13f2b0c1c58abaa13b0e141c58f291589426e84d839707322ae284dca37072628ca84cc5f5157d38b617e82f903ae074c0798e2d1dad425e52b8a6514da1c94090819d154605b414f8e2a95a717d45695095807e01045298e3b1481424e2fa8ac68d331a6411b50918766423e237835ea11b17d4539508b808a0dc2844c1d503a6128c0c850878afe2a3a2bbc1d503ae15d42bb50858b260ecc1b1456d83aa075c2b650838b160efc2e450818d4e01c283fc3a71e5103e604d80f9017141f653b8389150141ee2a48436a0f318541ac50778b563b3283ac3550dc201d2839c1d703a609ac07950718a36410232fc1330cbd41be837825f04b62a8a837c4f309da139c2788a4704ba390a836c1d703a603ca835c1d703a603cc708825701ea3daa834ce9500e9419e1809065861a0cb2831c3a5074608da830c16303d9417e2c9859108f1378e27e8de2a0bb174427a505b8416082413650598a2202a427a50578306062400c5055848e09ca829c4fb2031414618e852b031607ea827c3d1079216bc712504d863a05dc0fb41798a5605e40fc504b880e41263328720a08f14ac0bc81faa08b0c740c381f6a08707c40ab853889d713bc27584b0a08307c481fc1570a6934de69b8b5507163552598c387072a2cc281ec5cd07b940ee1108232a0730b6c13ac225046509c613a82f704e140de22086b6a007400c320502d8c5640b281ac6db09bd40ce191864c9bab143c6ea50318a4612fc2a642df8632194416f502f815e077a7facf5502350c5618a8dfc8673143c19983190ca214947fa833885bf0b7c19c502d82fe0b0a815c5250a9d40a60a581de8d7b099c35e840a853304c414c50278a0e1902812c1290c17182c22750238eaa373a810c5e11cb93c663288f18a03b02bc80e501f886e))) (q (q (ReplayFast.packedGroup 6 0x28ce2888fca94630d247674a2f862e1bc2407cd250c5e18cc69147e3877a3ce23aec317208d088e19185e9044638223a6c4fb085214da397c3330e8a02840a24725844a014411b4299860a142c347876103b60a646e746ef8a0604dc18281da8d67087c75e45a58a4a3b22150c5090541166606290288aef194c73545598a2e155e27f853489e70b4419844e79cae07ba25ac2f7049d000e04d8023000512a628f816303dd0bc618d8fa685db0c0c7e842b38a160772150c0b503b9098e178830906520a8413142b185660bb41584229845207ea1ffc51d08820fee825848c87f3010c3ae43f79c823d621fac3bd1e350dce016858906ad0be60298127035206520e4c591096903a62c9909080e7001471b401b80b203ca000c001145a03a486880e900362a0c17c807f070a01cc74b856d0392377c71b8ac315760e1c56442f981d201cc0ea81d700fe3a5c0e48095148629ec17c80190692431c1fd42f994e6290c17c820920b61f8c12d8a7081d33a5c0398ea8803703a400d8057075e01cc8644063813206ec11a401b800228b400d8063150601cc1b983f51d2e377c1fc8a7714f60fec1fb90d314850fee0ea81d7101e204c00c43f9a1562b041c48ab887eb01cc0e881d700fe032474b437380e6072474b401b80362a02031c0e900e6018a1b6c0950f0101ce0178e9680c73a5c04a8ea88037006c00083c51459006e541858b1e2e2a0c2c58e711d2e2a0c03180050002162c039803d01d207246ef805100fe006c27984ed09ce13c45518abf159e2b1c7b28e42803741bc17e82f904de006c1b683731eb21a9435784e9217e0404523437395720404526436d981e040452241c9822a3aa2074c0011459018e0008a830b1601cc74b8ddf01d200bc2cc806281d32a0c2c581c880e70bf417c826f14622a9c54c80e900e63a5c01781c98ada1722039caa7009e2abc0e9805100a6292486c8a690806098435989730dde020c1b9816311c9018e51a8a37147628cc51783870d690006541807303920e1400084a91bbe3a5a00dc1d301de21fc1fc90b108062b02000ca83000201cc0e480630036428a0e4c073070a2a0c03185af0e9901ce54180630b16072403985af07f507260e4807380e629da0e4ce970002018c54183490ab23c041b681c91c2203d41fa872514e90fd60218a7083930d2400085590392010c01f8a4683930be41a480010ab20bf41368a7306da433c74b806315063c042d785eb03910db674b806315063c041a480010ab229cc17e82f9007a017413681c90b5e3bda0e4ca3f039217dc55c90bf004241a20e4ca9702ce2afa039c073003e29ba039c0450002018c5418e9714a601cc00d8ea9022203d403a866b1cee2ab40b38a4d1e262afa039ca531d2e01141b48a730002018c03981c9147e01d43358e7706da42c41fc8f13159d0db6022855700e9072610480af008a07540eb81d300b615dc752801901e603d41a380750cd639dc0e483f51d160db42d084850b49072602280750cd639dc3368e1d03922b3c55c8c0f0b423dcc2c48e8b06e20f541ff8f7a87eb0fd454245a583aa074c3978ad70b4a29b410f81988e5f16c410f862c80e7011417e82f903a609bc39780ef01ea01d433586af00e51cbe0748369147e3a2c85883f90e5e2a7a51fc10914b91c960b38a6e81d316842d48aa280e72a142748a7080370ed43a1400194e63a5c01a80370036018c54180e90e4a294c52a8a61045a00040228a4b147e068c0398077149e19ac73b8aac80e72afc52680fd00e528fe74b8035003629945208a3f0b42437a525cab5149616845284a4f8d32068c77086aa80032adc52f8a93149e2ac42c480fd0001155e336866b1c8239dc1b785570b4239d454b4a61800a3a5c0618e1094af0fd48504a558b623a5c01b909f210612a2529c06321522a0a392c72501d22a0c031858b1e42001474b803715362a741c5801b154641b42d08a4714a303f486f472581d2001474b803700c62a0c10a80430e4a427c854906d20de294433586af09d2086c2d48ac694a3006c03a80fd14a51c960748a8300c6162c39285991e42085400d800520da1cbc5278a510d6a295a397c043042a03f403a866b0d5e39dc27490bf1e6e2b1a2ccce97077e1662392ce97006e0e142548599818610e2254c4a907160e5456044a9956e0e3c55c40e9800a3a5c0318a8301d212a477980370b322aea343c10902cd166601b90a700862b240848167152903a603180051c7e018c2cc80e902122b22074c0631d2e03a45388599006e1a1c1168abb152a2acc391c58900011a662c48f608d0f018c74b803514c216660028ef2895316bc2c583fb87521722074c0051e3e018e0338a831d2e018c1c28ddf21b603a41c8839721362adc1fd80050d310fee1a485591d522a6c088859d149a2a443918355803e371c10040e980c63a5c54183851bbe436c0338abd07162b141a480e90ab208da074cad1072a2b2c1c58ac500420e1417e82f9000a00d4074909d14c62b547168a5504e600fc1aa8071095219ac55086870b7a1cbc3a88e3b090a0a7c7828a6a86ab066c0ce908914d503a607a80fd1c222952031ca811d2e2a0c074835500c6008400f8a910e4a303a031c35501d23a5c541859900c60fec5698063069215648398037149a2a9454885bb807e03f47c843fb9d2e) (ReplayFast.packedGroup 6 0x3aa863c2350466025c2e450bf85c202341194cb382fa01440e2426184c232ca85dc3030c8142c63b08a4c9d1f3a3c54050ab8bc24292263c4c70c0918de3108636a14f175c12a4a69860a29a2852c21f21470c6c70450a18026032279bc3011e6d427e1ea84190815427601780c89bfb0c5c6fe42b581a20ad284dc50914c12af618f8abca0d3179420541ff863a07fa359c2f105f61aca348d0690d2142662d3821aa12f39ac7778db12199089e113826c99e333c43b350958cea08fa7e5c309065929a65498e031499293e1878a4e81ff03fc57c45e78bce29a25bbc00502b909ce139826f00b63a924f0c9e116ee3f2a4f0cb7713c1424e30a8fb6934305940b089a0a12315bc2b3862ca11b14a43274187830e060400c508980be09b2843c30f150142162238194a10700d414e507f806a0a52839c00501d941be40480989f8b18847e2506d889a13d2835c69d20d31a2c0d2482b905620bc00c50618ebe3f427cec31d1f3929461428a50a0b718bc157505986a2116426e83eca0a71474382871b08161374247504b9bae0cba7d3cdd71b9d3bae18b81fc9d6704dc80841ff8a56062c0ff4e4b82be0692700c52d1bd937ce2d590a49bb309fc1984cf39be60cb2615c6210882139e28f84e6972f09041274abb8a0a2aea5c6c50506022aee09b81da80ab014402a826c956304dc6f54aa98016005c0ae4a93860a0a82078c0f101ea0c645494a9f860a3762078c0f120952a6e1c48b4681e30b740784a85860a3802078ce9f01e10afe14282be81e303c4825480980a62a12402c30515751cb6182850b1dd518260fd805903f903c616e80f08553055406381de844b30645ca82611871049e17d824c81e329cc0788609044a0cdc4dd80f515360a1414a829714e60cdc4049051024e392c13e8c32824f074c1428fa681e3182419b89bb024e08e42d88e2b00b6017c0fb80f1131d049e19b89e10c1226ec402880901ea015415489050e5a263c55880cf02c22e34093818e8e5b1cb40fb8cf3153e0932396caa9024e4004295872d03f92aa6018802f1f051cb682b8ea315510aa630480551d660cdc4f089bb01ea1ca44c78ab1019e2e9c5cb82a9171a06c45cf4609866e20144048233046a1cb44f0828505820afc14b82950b5a049c02986090b1a00c400c857903ae3b82396c33713761cb448282cf04fa30aa396c337137608d411980f50106025c4fc872d1537263c55880f1819e03c2396c9bb01ea411c506872d140e1884069841d06d62e6c62f8c6b18c22a6c2d69082a09703d45495011860a376434b9010a073113c27a502d98fe32042f68c7ca04f055414a4fa7827e3e9a800c05303293f2e16789049f7700042eb86769f4f0bfc14a814f1d453ace02a8eb294e70c9c5394f9d830e40022f4c3230bd13e461908dda9f1b031c1264f83849a3e0617d829494d714445354f7b8a0e0f9c3204f7386120b2c1964abb9bb2373c0988aba9ecb194c62647298a5a0c943944127850e049c14a4f6185f60a6a79fc3030c7d2af6315864e86530ba419445e98bd2179c55e4df5884637d2515c42d145537d654080d11be93cf637b8a609e73170c31d4f3796ea0a82747ce8f05413cbe05781dc9e3f108c0854f1b819e36ea789c30105413c260d981fa9e0b0c345404f0186ee12ca097c153050e04ba779c3eb1a193bae3208e03056538063b0868f0a160acc70086409dc3091417f46678cce0432767c1751e5d2ae61818ab9065d3b2619280cb1e7d2b5628f8ad49beb37d434f412f82de04ba75ec31103e13ade0ea82871bb539b628583051cda076a561c0e715853abe0a7829c9d5318547dd4a5d819e0c4452e4e6d9c06373a72bc1fd01422a72721c14b052938fe2968dcc9c2307f40538a9c9bc7050c0aa80189a4b36e40f54cf1816a1bec5304b7785a20b3447c4b759be60cba56bc30d05a242dc2544ad5865e2b4e6dc81f092f30c2c1868978959f172c12747298e52016c79f4acb8aba3c22563c1650349092617d82fd0491246648c816b11b52b1617d82969587039400c49f183f637bc0ca498391f227c40b189829583141c2858964957f0a1c00c4abd9bb6083414485789577183c14d4a638c52298a333c6670db10ab601b83d08493083412482fe84ef0a0417d82ad042a09da557c30b155d2ae6369876105d92ade6f98330956b2dd45bb8c3101f62e52558ce6d19e20932557c309135d2ab60828b76955302841264aa785120bfa552c5610aba18b2551c25305352a8685b8e66953f090c0764a9d83f607f402c80ec953701447574a99806e0d9a54bc01303292a4e539865315252a568668eee9527281c2118a91887631ea542c0511d0529ce3298a729503034429081f094e709fc61e4a719dde43347354a6f88763adc63d4a6d8a5a0c943274a6b82b2079a534c5e90af1299613c8dc894c718942bc472f8a221cba530c4192031297e6e781310c1e11fa52ec51f03e129560b081ea94a71b6c1974a51863a0bfa527c16b0a3e07ba526c5dd204d094e17d8252949700a47c64a4983a24162523c3031bc5291627c845c9487145c6f44a41863e40b251fc083207128ee20a9052856b147c830412b82560ad2222c0491dd5073e1a28444813f073c04f4283840e0a0a11fc205047d0f661a183d885670c141594a37809e3e7251ac02b1e79)) (q (ReplayFast.packedGroup 6 0x3ffc1b6880d107e11ac182850b03b2072c2b88563002e004400580151056144c41c85df07aa29342ee875f0ed22a0c34a8ded153e145422a86b686db0db41f987a3a27629ec4098c7a87e70fcc4128349068e10d43d14825a1b620348678824a1b715d440685630c36185464150cf94d21e12406c3f3219e130c40650cf8016005c00a80111ffe20ac1b683050a1615c42b1883907aa177c52685dd0ece1bec1f880af04a93ffe1b685391ef742cc3994f3b953e0acc417cdcf217a2056098879f815e130630785d7154511ae1b684c10f3e3cec7ff80af1ef60db40ec83470a7220bc3998513102a11ac2368aa29fff0db4260879f1c060aca7bdc3050a16446c52685dd09b23fea79dc571219d20be4178131153e380e34787330a7120be4178835a1b61da2417c305068e0d346e78fd10c1e120441244c189823cec1a385410a8e29d46f6479f86da1e7a3d1c09507911e7e41c83050a16005c008800b002a3ffc41544c1868e31421b6c3f309821e8c417879f06d920be40d87a3105d204e2a2853f1bd91e8e3c587690d2a0acc1f385710ac60d1c2ef8c568f170c1452644c187e6204c260836d103620ba1b6c36d09862092260c81307e6417c399875308a2158c2ba861b0f3e0db42858eb30f1613043d585350a321e8a3c5d01102621854208850b06920d1c41a878b079616fc31d82c9053920d641a85348f3f0db42648eb30f3d1e2e759855701261eaa1b6c36d08220d1c1a483c70792025c11880950aae07642b18017001615d4406815d0c360a722abc0f10f150db61a3836d0aae1ccc3b088151042373c52fc61510490db61a4851908220d1c1e4843306d920d628c851710692086182868f0ec23dec159481b883e10a441048158d1e1d8452f8a9e90270f941f1872c8f37380c85e43f38f360d241a38c5318c20fcc399868f0ec20acc88390bc87e7205440d850b0a7214d41f98812a0bf1a3c3b08a9f08ae373a40ac79b101a205430a879b101a158c2ba861b190520361a3834d0a1a203423d8e6d8c1e04c4736480d868e0d3482f479b901a1e6c18285710ac6177c2ee911b1506206c40c8545192d20662928dec8f37450440c879b227d450628e88128f3712fc25c879b1d66205289dc549151a44ea89fc81b227b1464409513b8a7a150c6f651398bae44de057872c9e770d1c62e42ad88ae0d62153c02f05590866153825d043101de0208076964b1abc73b8f3b043901de00f81a100ed2c8e5928b22a26b0f9470a51338ce61b8c1ac513198fa31bc1c68c609fe711ec7f9847ca25f10a420f8a0ea25b160c73a512b8a1a15326fbc3051bee42f27b5c10300863daa17cc29f090a0be2894c045003a068c03b4ef98afa0e5c77c449f893e195a893c4bf1c5d3e8e2518fa2a24b16a422291239b8e3d62890c00d07b9447e34b8a92a23b150c7c245958b2a3702114c2b70451446e21485dd165544662d585b7046d445e09b869115754456185827b065e0ba413351138866033c8215111861a146c73150438a36410a887c2cd1f953a76293831703f5084e2c4821297cb2d9c0d18be48e3f007c03a44958e3e125232bc5a91d3916862d08656a1fb3f0c2f5505f8a1a11e2109c21306b12dde0078b76a03705841878f469b83143425c8dc09e47417c79185de9fc30a1416b8fe08eab1d5479f43df8c2a141c220851720361cc439987150ec2116431f863d05d60f7c35b5003864214b47a081fb02de2b0a796c32d1cbe14e275ec5af06f5335e28b8534964b2c941cb839119ad38b67ca8e2c9d5f0b847574ac189fa2b02711c0291ee1339e00f8c0e81b3011c06c4cdd8606400a5cac0591e592cae27e8e228f930c043e445598e6615621c0c4a307012b7659e839316c11f2667981dc8c2f18543e4460d861a12a2144c2890c2e18322eac0cf1d790e06030838082032e5429b40ff81fe040456e81091739092e12585d4964b33741c58ce6955b2ab459e90fd16c12c8e5958b2307122c92886c4ef09ca11f2885c2f5052d442629c8e5f0661441e1f5880c828f112c0a3510588960662753c2891d4d440e1cb8d3494a3074c52851019bc60cca87fc30103b92ab65568d4307163582105c20b049d43f61c48b48955b0e441cb8d2a8cd3163c1b24107820e2ab2263c2e102a6131a0f6c51b0cd207b20a3c287028d43ee186832e820303fc07e810115fd3a9e30b8ea688c311ac2304f1d94da0c9478e81fa9de73bcc68d50f985da272287bcd531ae60e445a950f5863e193a879c59306bd43c62c98a98a07f053c01d4b9582ae07ba07fcb9501fe30c27a3c51b207e07ba569c30d15a52df61428f4695b300dc01c8aa2820f041c5be810315fd041e083810915b143be7e982e1052d2ab66188aad15f10afe02c805b057d2afe5278886841b083455f82fea1db015c08d50eb84be096c61250e99bae0cc2873c5690aba186a825c30320963cfa872c2ed060637da871c51b061a437e29b815703e143761889070a083146c1869040a1b71c3429c50d9859a2122333c6670661435e28b848aa1ab0b3c4434a97801a2a5a869c5111f6142ce182868f0ec229be15990b3015e429a4c1c0f514dd246648c8982a1a3020c0be81bc9eaf3d5c03b49a180b2064248cc9a11231433e2b185de8293031c0a481dea0e7001c83941af835e07ea864c007000a) (ReplayFast.packedGroup 6 0x155e0198360885f010c38f435382520cca15fc447097211e2113c27f0866398a0ebc00b0636090414286cf1d6e075c74b907f00320afc11340c18632423205dc00b018202ea19ec02106a601d2025c0091db10046217912e8017012c00580111031002e0058557067a1ddc27f904101961dec0088c1d201629d23bdc33d0016155c27f830d0a360c0413d8e608eef002c2ab833d0eee13f482047778022012c60e80cb20161ebc3d84773861a0c0c196465f8602443a025c7a30095158e38b86fc867b197c008ca3300160044329833c8097012c2b1465f8022197a19bc27f0c0d012e008804b066e1dec3b8c4330a5e194c548434785a2055e21987b48097012c2978337068e2aa429c873d0db6055c3c9827f1535055e1688dd88097012c19b87710ee607443c2882b1bda1ddc55485290a72055c3c3478585a214bc0088c1d09c214443c283031d52187432986488f6b09fc884478f886614e2372cdaf0e65055e0ab860c8dc70c0c763456b8a4a192219bc3370ac7002c2ab43378a5e0cdc00886530dc90cde19b913d00221fe4297856b0ac6172460e86531936323c18185f30bda2caa1a5c5f118e50cde04a8336868f30741a5433780160cdc1a38c8686930c7c3264347870a03d460e8349068e326c62e8c6d1616008452b8c7b077e323c2fa8c3c8ae314a47f444038a5212b21a5ce6b066f004432941ed8196290a008c1ed1dbe00420f6c7d909fa155a008c7d90aae00440f6851b080620620f6c011080620643f387d90aae14dc3988db70632004460e878f20360cdc06581ed0a52193c315804b0f690cde60e8e2714ed07b60f6804b0dc5005e2448c2e80230c5c0088337183a2e6c536852d0f4607ec00b834b080715c42b185df08050d2e60e834b14ea179464044038022005606282548023100c00880151e8230340764403983a005400880eb1c4e1f642ab8aa9069210ec5ce8c750806317a3e2c313103509865d782611a111ebe3d780d70f89290e875822482030584080481b85a63dba3d1cc1d14da14b43d147e790361f6660e8e5c8f030e341cc8b388807100c3ec87e7019e1e02108c0e30421206e40d85568aeb1884521433d8ae2158c2ef85750c36325c19e8c9e983b15c42b585eb0ae2158c2ef8b96981b0b7474f4bef85ca29325e7c7610c792f1e18683011bcd2e6e0718f4097030c0c5264b7b8c1a36e48324b7982c62fda3c7c04b0f1d2aa620f84330f012a6e27e830322212a1e21d8d7c8dcb0d1c3728c5c94ef0d2c7328a7580961ec252fc391167514ce7a88532947b1bec39b483f88a61ada41cce5f065920be20a85368f4737343d1482b83a6380240cc04b0f5d1f4620b83d51f65155e2b8856300961f442ab80c50bbe0952409c41720311f3619386528f8304c419947bd818a09323dcc3231c111eae84982ec802f005c00882bb1dfd1e8e2b585750c5a1e6e19290468edf14b427a474f9fa60a5a3a4d0b10e651c061818f728dcb0d24636883f0712323a371c78f0f9a058c3d74673a13e1c14346465f80961ee2322c7010e9d18d621a83c68c2f09ac076457d8b460a92276c52909e9084e016821286db314c1a6cc6107162c02080c51b061e04021a5c04b0f890cf62ee8a5e84230c840fe400b809615c42b1833d0016143c2ef87c10bba31cc20b87c48017012c108800b10310cf6025821100160cf41a587c0867b012c108800b0ae2158c2ef85dd06790d2e2878818867b15f464b400b8ae2158c0058347002a074453a87bd067a10d406487c10bbe28f41f58a82867b074427685630aea3b1430b861b150d08461a4821080970d241b6804b0423084419e8a7f14ee0e1c3d1433d867a0d2c1a6857d0c6a14fc2a284f48c6b0d2441f91308afb0d2c1a6854108e7151c27a433d95361e8c6434211868e317453a881318a5012e7fd8211009614e4399868f0ec220bc54f40f9826202bc551404b842203e41a38349189e0db47fd883f18aa0e4457d8c51067a1dbc2ab81131732012c04d80910f5615f42398bc70046197a239c36d068e03e41a48c4f107e31541c88afb18a6155c0488211015e076455484730f3515f63558f871815084607c83470692313c1b68ffb107e31541c88afb18a20acc5bc868f022a15f207cc36d1ff620fc108838b071231c458180f9015e0454159868f0afb1ccc29c855681f30db410883891ff620fc1c28c7d07162c0c00b8011001600545c080270afa03e47868e7301322f3c5f7819b024218d43998539105518d682f86e50c6903e61b6821107123fec41f838b160631c40898ba1186a2e042be80270ae215ac07c86730dc618d439987490a7220e42018c8b0c0237fc2f546358ec2417c6e7858506b115f62b8856307d6177c644421186da3fec41f8385069200440058c5f18c60e5c2be8afd18c218d461f81bb01320454089822b185e2dec5cd8c0d183a1d8c6e382108c6b0db41a4883f18c631b4630834720fa158c1a585750c6a186c23086330c8a31aa31ac36d069220fc631863518d13fee1b68ffb06920d1c7ff8c4f071a31527ffc3870726318a7fdc83f06d92a6e1a4834718ba0e1c636483f870a15ac2b185c8904b0e5c54d479b8f361da434a8a9f026220367b0824c8f37429c85e45158f362a7a179c205040e0bca289c311222511ae13d8dc887e7142c7fd90bc86db)))) (q (q (ReplayFast.packedGroup 6 0xf861b98385182a03a46468bd5005216ea1d8c5fb19190dce60a80e9191a0ec4584803f0bf632546ef8b831f320dcc2fa8391000a32647948c6a876300cc1b9c5fb0e8632521aac5fb19290be60128c1481d330540178c270b1e32141dc822d211e0a72031c1210d0500be61d8025804a31ac0178b0900c6316c1fa8c8d054a00bc584802518d6018c62d83f501d1018e03182f918f1018e0318ba7005e2c240128c6b0bee32647ca83b11d950be60318ba7005e2c240128c6b1ed203a61d58c8d01b317d464c4063805e2c240128c6b00ae018c63c85ff09063232031c02f161201240128c6b0756326489184e8805f0094635801f01d2316c06c8c8d0b5e0be41ca8c8518f238ec7b48bf5174e018c07e802f17050be606c8c8d01d2316c2c4801f008600946358abb1706018c5d38f690d0e31e206cc02518d617ec06c85f5192a095c8578c9881d3010c0128c6b01d232341aa84e90ec632645d38f95073e0a962ff8c7881d3009477d8c6a80c7009463580631eb103661aa83f880c7096c0218a8b0d4a1aac357866f09d2086c1418c990b2e0e141ca8c8518f21db41bd911d086d00be016825b1f42026c06c86a4804b013c0178063004a2c241c7838b18f2316c6428f7d170641dc64c84e90be21ac464a8e4101d23ddc64e402580c60e1401785a9009e0be462d838718f2321401282311896448c10d8445054a095c5d38bf500a23ba473942f98fc600ba031c02f00c62c2439d8c7905f2316c8568f7d04a90be6017806316121cec63c83c306d20be48014063805e16a4027801f06e631e40318b831576040c7b585831d2a095c64a8f4919310dce00f802f0b52013c35a8109193210bc2d5866d0cd63904357912d0436325412b8ef680c7007c0178f7d18b6162480585a9009e1abc10d844504ae2e9c08880a101de3c0c02c8ee6805f013c646857f00c600bc58485ff15762c9463c402f991a018c2fa8a890e7631e40178f870d4a1aac2fd86af1cee1b9c64a87631b3a195c856851d18b638541b983e907c23aa42208f9280c732342d48215070a0e441c68389161231e462d8c85004a00bc01980631f0e01443528ba70d5e1112017cc8d042a2e0c592838507220e245848c5b190a009401780631c123e24288847106652c965c1857f0b52013c7b18b09003e406435790b507f22e9c12b8111014203b402c8bf5164a3d5a80cc01f0afe402e3528e749ec73d8c35285fb192a42b47ac8c5a9ec71abc7b18763174d1cee39d8ecb8bfe323239dc73b174e3b2c5c18f630d4a3d6462d83bd1bbe32542c1820e9d971ad464c913518b60ef476550099b963272765c5ff191a16ac89a8ecb18b500962d4811502262e0c5d38025088a44943588c5b1c821f8c1008c8c85f30be45ea86990d4a1aac6428e770dce195c1b9848508a206c426642f98b52013c1fb86b10dda087417c8656a00731ac1188bf51896448c3884e95885e3a547164fff8a0e0f5426f4ffb800a0df20fcc1f909c21d127e2c009000a06527cdc1d50f0a3a5a7c8c24105e13cae1808e60948714b45214c2b861e30aa78fc1d31f210ab601582ac904b0e4c4124f1d8a1a3c7a716c04309d1167e25c859e857f143415f424985ee09224f8c05d1c590eae1d58f2a85eb18244f8427785ea09da131c2e704c52b4e1678fc4958f0b3c5634abb804a3e6a529c52d1e391af63298e6889ab0c2c26984d508161af438782e914a520e641c85348acb2aec398425f84be2f0412d8cd08417159410542258a0e42ea0f6c1ed044a2e9412e8b928ae7033c56945658ae615942ef4eff8c1e3bfa14bd0b30da50a5614b8e6d05291d6630e87588eab140c30a87549f671dac36d910e9f4f12f42a94f5189fa3cfa798cfa7065930ae0b58c2a94ef0c0453b4f1f8a4612e42a54f0d89fa14d277fc1311b811d6619687590c712eb628d85d484bf1784130825f04ba2eb276cc4351d893b3e0688f1e972b147c0b18b949d8f13f466b4ad395a60cc2754c4171fc53a8e2d78f249d3f107c214890a9cbf105c1f94e2781e2229a704c00d000a0322348c691153d380685b81ee9b8700340028dc29bff054c6e04def86d6359a6f6c5030cb9379e19086f08ce719cc1504de586d610326f1c1631e8d07de19080e303ed378628090589baf36e47324dc38a4e1ebc06f81f899e7143c0f28cf306651cbe0fe86090e5d188e31386230af136be057824c99e73a741518a2e993f0c0c6f0832e99170b4488b4c698a4a194418c864a983b28f41f64baf8a5219225cac30d20d607ba59cc2d106062dea561c68f0ec2379454f4abb9b6e3992554c30105a229de6798aba94eb143c8154a5b803e010c748821c8c2f016c30b468980420e5402190748547028401a800a850700fc52d416d80ba0df2092c12505460a0c344816c94c7410c1728b2a89f313e429a4003953e000c1594a43864a37ba415c3031fa2206e6eb87008b3f148c79842198b3e086240ccb7d0c591fe62e687e7814a0f72005c00b1b851f6600590028f6b002c880420d801608323d8c00b1bc5061e00581868f5f002c76745e78016179a3d1c00b158517a600585e88493002c12447938016298a397c00b0e5d1e1e0059056828b002c0a24785801640223bdc00b17291dde0058ea28af3002c2bc4019801600622d0c3410b411c7e71b856707b9) (q (ReplayFast.packedGroup 6 0x147c759883105a20c14798832d1bee183c369868f153e04c46e08bd58bba20a25d3c1cd068a0d0c28f865d16131c7439d47f18ca20c1428581cd068a0d0c3ff85210d6e1d7c52687fc89bf1494084876309be134c290851f16121fc421a87c31513143c2a647f18f861dfc1868787106209fc64f904b0bba183c414879382b237023c3c2d121c9137e32881090ec61fc43c384df1d8228d226fc525039a0c0c26f8ec50f251e1e0e683450686104421a877d0f0e2a223f8c6510fe21044544830d1516034440f8b8384fe2cae2838abb8bba327a544c7a30ff91fc654485250ec60c0c1868a8b01a20b4456b90e51c02057c0b0883110661fc43158ee295170c3418181f11b6e0b4468f4a898ec6154c0e685250ca2153476288010a1e137c1828a348fb31f6420b84230ef91f6640f842d0efd1e8e0e6833f068a0d0c28386b70df23fda3c9c3450686208c3c3c5070bba337226fc3450686140c1cfc6b720c1070e85d86150bba208a084c7a30f0e1d8c1cf87b1021220ec3c987c71062142c1868303039a0d141a1852109be1a8c36d869703de2a048328a9f02be1e0c16481310126070a3c9c50f005e104421a8aba82131e1c3d181090a421d8c3c9883282130e7c084850d0ec63afa084c1cd086a1f64283877d0212207a3ecc303068a0d0c33887691e7e183c5268dff10510e7e0e6834506820d0c1cf87d91512104421a8b2b0ffe1ff43bc850715152cae0a686bf8d7e142c592c5070f7d1afe0e683450686137c35f86970cca2c9440f877f15261f0a592c341068640842024a898a1a3c6476988028fb3148441987ff0ca23ef21cfc1cd073e1f645448411086a2aec3658521161319443ff4abb839a0d141a08343104620c43c185070a422a2e0688fa50d7d2a26544865110012a2619f83450c2a140c22c87170eca373c017850f146b19443db47d98ca2200a1cfc7630aa61d8c19f83411a920e7c6b447a38f0e07343d387a31f7a1e9436585210f411ed62ee83f28f471e1c3d387630ca21e643d187b1867e0d1430a85031d0e0bb23d1c7a50f270cfc1a08c6118a60e7c76947878f0e147c0e6834506820d0c3c9865d0e3a1234245815f0c3a07341a183450ce21da426f86970cba1b4c36587a306060c3479f863106591e8e3b187a318d220043d7c14d0f6d1e8e19f834118c2314c54f83a5026206fa3c9c4f70ec60cfc1a085250a9a31841cf8c528f0f1e1c283879c8f0f073428f834506820d0c32e86710e3a1da4245861d18d21e641818a4d0f391d8e0e684bd098613243b187a70f4a1e1628f86cb8a061b2a3b1c4bd09861d8c38a87850a3e1e1c3c9850710451e4e0e68345068637b23c3c51f039a1ad23c2c33f068a20ec3bdc6150a0611623b1c4c3097a1c743b184d30e76140c41d4763898612f43b185210a3e20ca3b1c71d039a1cec41d86cb867e0d141a186151f921b2a39dc3450682058c246472f8a563fa2391c2ab14b50ae615b82b909d51ad61a183450cb91a1e1828b2a8caf0c0c6ee462381761d1230bc035214205722f3c527030e07ea1a9c1d106a613d22f1ce030ddd16861018585146a1b7c73b85a10bc6367210bc25b0092085a105c20b1f350a8e10582a28b7b082c6e145bb8416188a2cdc20b0e5d160e1058cf283af082c0eb40bb841602ea005c20b001515fe10587d88af3082c3da44d584161ec20c3c20b030d120e10587ae885f082c2f3440184161e8a1fec20b0f250fe61058786828b082c0a243f784161e121fac20b0ef50fa610585788033082c00c404d809a3bd21f0c4e103f5018e01480628783143c81843b78b4e00921d8c62100490dce28684cc86ab375c6e442f9883e179406b84d521c50a967338db91b550a0e2ee8df6841336ac0b08d248213034439f40e99d2613d206cc4fd193d01de22384b9096100be25e8ed0804b00bc646802518b601dc1cb8b09072631e41c48c6b075632642fa8c3a80ef30ec17c8c27005e32342fa8c990b6e03a464a85cb00ee09ac2f54077805e323464280770bfe31e41d38c6b0b3632842a480e9004a316c06c8b0900422a245d3828301fa19b43358e8b1c3a39dc20083fd1df243848458501088210ec7bc80af022d03a601783b081b330ec03b802f191a17fc63c83c1190901de0178c8d054a321483d8ca0805f01dc0178c2680ef009462d85b1045e08b45848c151876312c0108077070a0e2c1ca8c6b190a31e476e8f6917ea2e9c0d08f9f0cda39047b8900880ef03645ea802518b630542c4822f161208b46258c3b04120424635804515762e0c03b866d1c820d5203bc02518b60084141807701d10d560128c5b1eb23052084c02518b6305408483f70cd9042606c8bd5004a316c1178b09004208b46258c3b182a08241418077174e2fd47b482a318f244d45c140d9804a316c1178b09004208b46258c3b182a068c34c86ab0cde3e7c5d3810918d63da463c80d9072a1c8a084c38b2251036663c8b09021230ea012c02501b232347768c8481b3036415283b319090a967378c78805f00bc60a40e997ea0a8c5d340d9990a3dfc012cc3b182a0dcc5d380e9054a0ec464a8b09004a309c64680d918d60e442ff804518f23e642fa8b8319320284088861681b300946138c8d01b216f41358ef6854b32341aa90ad05490dce0748c8d06e60f8458483b70549) (ReplayFast.packedGroup 6 0x10143e587070a1619723c6c1cd0f4e1e3428f850b0d691f1e328850d0a4a154438c856310661f0c2858ba68e3339742f0856302121c6440b87dd145e032c63588328e331044634861d1cba178438c848b868a0d041a1851d080a4124245471998d218743eb8109068a0d0474e815f09221c8437a881108221c6235ac34506821ad23d7c2df0f3a1f1c32881090ac613342a984110e7e208a3cec56302121e743288339099a29d23cec65114ea143c78c84638a7a143c19981e503a2118c72e477b8a0e0e9a2b1cfbf0ac51c6619f83410fe51bce38a8645867e0d143bd45638ac60e6c08487f708361ffa2b1c39b0ffe0e6c32287d30ac604243fb832514a63b9c2528eef0b86316a322c39b0ac612fc3cc81090fee148c290834106862c243798db70e0a399c20287ed0bc22af22b1c645073604243fb85c30ac51b2e40087fd0e7e1eba322c651190d158e19f83410d9514ee0e587c2874f0d141a0871887370e6c2b183a704fe3fac3be43a7874e0e6c2b183310da61d841818fd11466208a1d3c39b0ac60b446ea879c8737158c3df83a70efa09fc1cd8bc70cbe0cc43ea87ef05a23f6c3ce439b8ac60e9c3be880b0862170c19f83410dae1bd41cd43a79016158c1d387d51e823f0c065881f0fca0d041a185c30836179429d864508110e9e2b187bf0a160e9a63ccdf30b91316e292833f068215246948c5b1aa931ae1a0834308362c2420487050de5294e7a08f9514a5316e6f98e80989702bc61dc1531545202e08485631015309e28e8810982b1d843478a9f1dfe373a584c33f0682170c20d839a80ef148c03b4a4182d6293c72a848c946b0dec1be855d000a0d8a418c363057d1ad635a8f8a88c71db423146cb98a631f477d8c608ac71b2c3f0445987da158c22c47e1867e0d0c3f047f38b860e6a3f4c3250b351e967fd83608d97042421286ca8e7f0cfc1a187b48d97105c408467184fe3cda1d3c109074e1774181880b103e0c340e6834506820d0c290841b0ce2197436c8707065e17c420243a7839a0d141a18cdd0a42204440f833f068610941f941c384f60c0c20b8a40821314940e18435074e0424762873f038610d42928ec5042228d43f984c903860e9c7f5834506860c0c36587b10396142c41887e910761e94185827b0a3a0b4481a832a8fe7070c21a8ec50fe529062f28dbe946b070c29284351d8a12f43f9cf33074e1ec419f83430f8e208c41885dd1cbd15e63b181fa838715e420883a7067e0d0c0e1877d0fc30c0c28387f283870e9c0e18a35103d070e1d38a4103a62c2460a87bf0386299432f87e08387142c0e5834506861b4436986b70d1e1d8428e8a9f1b9e20a4098860f1b82070a60ac7a314812c2651a83a68ec7143c3b14a41874e04243ba87d5146b0c0c2838a408b070b9c56945798b0615e426184c9074e1ec41d383030f4a0b4413f83310da61d845268a3494830cfc1a1842d0fe717747fe47e18fde1b3c3f24779850a0b5c52045798b061f843bc81090af21f523bcc5250ef11f8629387e10ef33b143bc47e1874e160c3f081d3146a3c4c34786970da61dac532865f05da1fcc36787e8946b1ec441147e18a4e3b123bcc3a702121b2c799873f8f621f6a365c7b10f8d1afe16690e48b0704243ba8527074e3b143d88782874f0e9c35f8583067e0d0c36584110f6a1df2365c6cb074e1afc29385831d8a1cfc3c147198d6a1c7424646bf8e32160c21a850b0d96149c3bc8ec51d3a057c0e58345068220c43288c691f4e187441d84910a3a1afa38cc6150b06141419f83450e311b2e2c181cb0ef20e9c0848775086a14943288ec51f4e1f6c3ee86cb0a3a1f5a2c1c109074e160c3ba8feb0f59160e3bc8583146a3d2a3bcc3a70ef21f847f587b68fc30e9c3bc843502121f4c2938ec50e7e200238cce871f990e9e1d387190fc21edc2bc87fc8fc304241d387190fa61e8e2878f411dce1d8e19982a303c91c662928109067e0d141a0865118d2187438c8f191d8a154c27b850f0f8e12f43d687cb1d3a057c248871b0c2a1c4c22c471998d21874328852502123b142a984bd0f46057c77387db0faa1d8c88f87188f470d141a087a30ec6208c41d84910e3a1a3c54947a3868a0d0438987190e361a5c2488a9310511d8e285833f068a185422c475d8e2a116a39fc50b067e0d147e686ef8c2a3a1a35fc6b50e3915e619f8343085a1ed21d9c4c30a9d0e9e2088109067e0d0c2bc83a7103e1f5c2ee858307e61f0a1d3ce5d0bc21944208810906820d0c1d387d50b0628bc3df80cb0396142c20487070d1e1ad428e88290eba3ef43ce86ef10450e9e208833f06860e9c28480b507de1bec3b3830520250e9e72e85e10ca2104408486bf0f5a29d419f834107660e9c69946bf867e0d041a18a2f0196141c2ee84091d720fb22bcc525067e0d041a187fd0ffe1f4c28385dd064a0fb437c87030e0a1a5c54987b70a1e18247a080cb081217943f080e50af104265848435082204243b187a3103e1df429080d10e7e1ff453a86be8f472c2421a841102121d8c19f83430a0e1e8c290877f0bba0fb4381869715262fd653a87c2961304243b185528fe3147c0e68345068637b458444df85a21dca084c109039a0d141a184df0a160c143f8830d17ea1adc32e868d0da21a6c54f9065033e07ba5fac30d0a42))) (q (q (ReplayFast.packedGroup 6 0x1adc41b852902120d041a185210fbe08447a0833f0fd50e6e0a28f3b02120514182850b0d2e1dac22d8640867f032c2f28409082e20b2177c65313050786084880703c21f8216cce830e5e0174054840101d9078620b8836828b0e6c16c8144831312dc25d8f94828b04240a288410312200c1f087dd0a5a0e8c41d86450c2a1c5c3b28bd51cf106263d88a33107505161de83e1077a0fec19f8ee71e82051405080c707f105160a280bb031207843c141458a520c943048f41017606243c18447149205120c4cf41019602ec32287130e0a1dfc3ec82ee81773b9c0c481831e8202ec3a2815503bd0cfe27e8775067e0d0c3ea853b0bba0fb437e871721a619143ed43fb877a0fec51987db0c8a185438b87651cf217743ea43fb864a14a427e833f06860fec2cd8433104614e42ee8c1c87f7191438a87330f1d0ef63c68109077a28cc41e43bd8212191430a871709150e6e59281090f9e0e6c3d6851b07790f8628d840e87371f0c1cd8109083e1f3a1cdc1090f9e14e439887051e82032c17787c286330c0c88742ef86820d0c28c840685b30e6c1f082ef0f6e0b646fe87ac85b30f8417787b7063207341fd81090f9e145c1cd842102be05ac3d982d908561ad2210c3e107f604243e78517074d0bbe1f081090f9e145c21086f30f660fec18f830d068a0d047a3853505de057c39882c90e36435c215c61d1edd10861f087ad02120f843e78517068a0d041a18ee71e821f0c0af80cb091a1c84332841f080d0fee59283e187361d743c6814b07c20fec28b842b0efa108419f83430d9510ae28b878d067e0d0c29987fd08561b2e29887330dee40bc1f745338a2e0d141a08f0d05de1cc4399871b0ec2435c3188f5087f70f8408483fb029a20f21f0c14b0f1a042419f834303be02bc1f08789105a14cc3c883ee8a6704240a6877b10790f860a581df029a1e3438c83e10efa0f7c210c4150efd0f863c686cb07c2108440f43e18a2e0d141a183e10a661f521f0c33309c20d041a183e1062e07f40af80cb07fe207a365c5170d96077a38cc517015e0cfc1a2834106861e0c411842b07de1be438d86b7091a07340af87188f23106441b4533839a14ca365c42b067e0d0c05786ca8f1b042427e8507105907e63a281f88f0b1d147a0477b8dfa1c5c322475d8b320e6a3a2c0df01b60062207c1cd081d1bce1a283411481103e1a1834509fa3d4a1cdc39b02121ea427e81090f520d041a2840f0c3a435c70b87350a2e14c420f87a0881f12143ae87970de6057c0c98325081d1bce08487a90a2e0d141a08745091a05ac379475d82121ea428b831f081e0ce41de87908e8b0d141a1871d0cba0734379cee70f21103e08487a90a2e0d141a08343091a0e9c39081cd0cca1e442968a6d03fa1784065840f0f41158e06f9044877b0d141a181cd1ea50e6e2b1816307360ce43d642ef86060bba1cdc563077a0e6c37942ef868a0d0c41c82ef1ea51c661f087da8de7058c28b833f06860ce43ed87d50a2213ec3a280af0a761b2e29a8a3d07dd098e13182ae8ac70ef41a083450a2e123470b87351e190ef61cd81090f9e20f41de87df039a147c0b181090ef620b21dec52d0fd10e960a281e087470c5c2cd43a1877a0e841d283a316c10ef61de8b4907722d2a1dec3bb077a35821f0c31707c20cca29dc1090fbe10543eb448b8eca18f422dc5dd10590e6e3f8810908b60e6c3ef445b8a0611442428109068a0d0c265845b14fa145c7a9445b82120d041a18ee71e8220dc0af882d0196105c1ff439b8a2e0e6c27c43fb82121ec4403439b8de61cca19cc15f1dcd04261cd83fb08a2158c084845b09161f2c19c8718891714ec1cd83fb08a2158c0848e5d18d2178430e848b0d961d7419cc33909991d761cd8e5d0bc214ec634861d0916116c3e146cb88b61b2c5fa471988b61b2c2b18a750f95116e22d878507f6141419f83450eba1c623c2c39b07f6158c09b82df0f4d1c6638c845b0ac60e6c72e85e10a761c1c41983410686102429080cb1e821f7238cc45b0ac60e6c72e85e1039614ec1fd834506820d0c6f68707080a20ca22dc45b0a3e0fec28281cb0f0a0e6a22dc53b07361c641cd8a2f01960fec1a0853b06863a740af83ff0a0a0cfc1a28c690c3a124438e871508b604dc16f87a08e33397463485e10c3a122c3eb46cb8ca20e6a29dc39b082214ec27b8f188a77158c084853b102e10441cd8c691e32187428787bb0396309c35a453b88220e6c78c850f0a760e6c36587190a3a1e16634873b8c3a1ad238cc425103d1b2e2b18829082620ca29dc1cb0f7e104c29d439b87361b2c3cc8719039637543db471987f6140c1cd856310061c643e98ee702be1cec1d3471987f6158c1cd878510051b2e1cd856310061b2c3db81cb07f6141409b833f068a116c38983430e761ada365c71907f6158c1cd8803067e0d141a086cb0fa63b9c0af850308b61c4c38d848d0e7714743ff47198a1e1f02365c3fb0ac60e6c3f8880287f70e6c38c87ff07361c642b1880302121fdc1a283410686147420d86cb0f321cec3e98ee71e82057c06583fa8d971c641cd86ca8e77158c1cd87191006147c08487f70e761c8437a8b090ffd1c663ce87af0a1a158c1a283410686149472e8c690ca2178430e85510a9e10442628719039a1e343e385210916) (ReplayFast.packedGroup 6 0x142c5348c9f2096175c3078615059a289c62587c881670c0c0cd8713065e2e0c36886d312c6272c413899b1b6e1a3c3b0850b019e07ac87f81db05da18fc09080b10166289c30781391fc21a0438a81690ca91bf637e874784c6375407c47158e2a2512343c30b0d0d1cee4cd8bad139514ee28d853a8ab7182c27a43d987b2156a289c34301f1098e0fa8263087630c21a1cee706863d02194c9370a26249a131c4331455082610481eb0c3a1a7c6db856b0d761b442f0832884130c34165816103d61a7c34e8db70d761b143688262821b0c3410440f981f2089c08681f5121e1cec46c873f861a2e0a39dc73b11d21bcc53488c68e77141c1858279157503e608680f903ea09fc181873f061a1cec4cd473f86060cbc36886d31b6e1d84526873e8a670c34299473f94462a044cd40f9844e03e408686f303ea09fc0e982410e7e1d1c18482d106621b4c3478f1316fa27b23a3c303065e1d0654286d28e7f0c0c4b1873b949a0b44874410987fa3bba001c1090005195608486548ab704242ad472f82121d0232cc1090cb103e6086822703ea03e439785270e311cbe389830304fe0cbc36886d31b6e1d8452689631396266c7e880cf1e36289c0f584d302c2412c4f6860f050a056414d4713861a0c2c4bb40f98a1607d413f871314ca0c2c369904b193e0b44347860f0bae1f2407c8a9e8e331c64181827f065e1b4c3b08a4d12c63f443f48a268e330c2c1848937073626b2231c0d30bca180a086c10d121e141c0fa85dd08c6231c05a90bd0ece1bec530891488c7043411384631205043638c810c8ce7148406886728e333efc113471594d227b2389ca691395180e2ee842d04fa36fc30182e905ca1d1a086c10d0dfb25440fa86938d2627fa365cdb305651a4e2858a93016a177434986fb14c22812086c22708c61b2c08681f5131a27fc28385dd140a1bf4526863d05ca18545408a0914d61a6c0578f3c8dfb0344290875f1b6e1c148438ea92156277a33ec6150cf335d40e48d788bab31742a48c52821b27fc4c681f5137209f4283842d0bba042c057810d14d62822085c0cf021619e433d8db70dee3f3c2ea410d8622033c30a863d0ebe1d943b38db70e2e19f42ea81eb021a135c0ce845c8de7379c29383210af11b2e3d18227844e1ad617781f48d0f0c244d646759466289a1f7c0af069e0fba194c32904cd16e675b86cf0329089e6068226862f146448a4227844e3d0429683171dce074c54e80a716fa2a5a1a3caa71031089e0fa80f11e1607d427e83470a3616e41868303044d19161658aa08b7307d478583470a3610cc50280d114c617744ff4347931a0d1c46c453b8a322672299c3091301136e51984ca892b18547db8fcc8917185410944639f8e079428781d10a4a397463486511e3229d43b68463204a13d21fdc3211bce07ec0b784008737143c0f28333006a0c742f380a10de10d0e15490290142120a11fc5210bca035c7328e311d5107d61a18875092a22740fa8851064a0e6c26d84d303a60c0c1fd823f10c50fee24583fa852b0a1414a44b78996321a24acfbf07f70e6c45b8519115d0e6e1a18875073622dc1fd87a310c5122e1a187a310e90fee1a1887503a6072c285830507f6227419281f510a208fe22d888305a21b3c6ed88910502197c18486d10da637dc3e486c90d1e17742ec809d047e2a7c33a80230171116e285830b04f611ac64f904b08571b4c2eb84218c1e1a3c54f80f905650fee1cd8fbf116d0bc612090a505e217840658ea887db0b4488443a385a220e21cdc3fb115e0d0c43a852d09fa0e6c29783a31166078c20f87310e661bdc3b088ad08760f542ee8a7907da20fc73c43e19fa2386c27c43bd84f60c2c731439b89fa218c45781e3083e1ccc343868f0ec2175c54f82b31b9e04c4057860f15450be613d82f886ab09ec198434387360ef445b835506863efc44e435590c60f8444e83551106103e120824d22722e5a1aac27b06a90f8632883e10676220a1f0c86307c242cc34d43bd88420ef443143fb913a0c0c20743bd83a20ef444184fd07f6214480d86cf11211086182840fa23622b21fdc4fd029a22cc30a84f9115a1ccc2ee8bce87c3399445743bd915e0e9e188841f01ae410a1cdc521115d0d0e6ea885106060b441a1906486ab0d5445743438da61d8452688ac83eb0d0c2968dcd11223d040fa8ee68687141c45641f586120b340f981d3068607d444183190da61d8418190e5116628cc43187c9015e19042eb82531bb507d61a181f503e6095c72b839b0cbe40a4431439b86120b3436987610606439432b86411166183c2eb8c3a868b39ac77785b31e290d0e0b78745059a195c3078eae828b16e41cd41098212051427f83450686072c7a981090a32207c084814508521cfa1cdce2507060d0602e8e82867f0c047e54339860205ac28f8e0083c30c7c312864e8213042419c81e11059062653684470a5a3a0c0c484b0867305142858109067e21041a087a9174e1f7c41b851d06720e6a1a0c109067e21041d383410fe90e9e084833f108238fc3ef851f028a142c0e5839b02be1cec3e2439b828a142c0e583a6868318841cd87df0a3e05ac1a0439b82123b9c41b815f0a3a0d060a2850b03960d141a0834309290cfe08481450a16072c1a2834301e21e241cd875f0e0a)) (q (ReplayFast.packedGroup 6 0xc3427e849e83130be40c48355132e09644e3890b05a2146c13d8265066218ac36886d90a5236dc3868dad09f2057c0c58a20893f0c0c41c418985f2096405b852f0312271c48582d10616291c18186531dde17e43ac418985f2096405b81891d3d101618184fd0745062628c840505ca0c2c18489a707c206244e4440589fa146418183a286ab107c05b433f89fe0c0441c42f9885202da152c2cb067d096605b8123883e10a44fd40d5847e23fa05bc123016e035412c830d0e91096628d84fd0a6e1cf436d87330ec20c0c31f860f0ee60b24181910f1e4e237206ac4fd024602dc06a851b0a6e1cf4092c6db09bd035609180b7090a0c3428d85370e6236dc0f7873d0db61ccc3b090e301aa073454d83030c7e1dcc12c86cd0c220492132c51b04f60be415289e8816f048c05b826512e21a144694265824602dc132830322360ba628c897281b3177406c4265824614a405b848506aa2af42e985e1053e1a1427d85370e6e1d2c39887050d720c2c46a83d51fe2101413d83bd0b860ba424f826486ab0d542e9c5190d0a23521aac4fb0d0a0d522b2c2430ba50d5629b873d0db60d544664123816e13f409188df12da146c29b87311b6e399c35e89a285d7177429c87330ec21e2c73c891d0c2a0314535898a82471af427e80b7027214dc3988db702461594733898713120f5429b87330ec21bdc2ee8a4d0f1628ec7fc8e7905d62474057865d14d6114c4c5456592f639944ed41398a32146c4c4412391fa23fc46784fb0622159205bc0b70272048c27e88e3138e146429b87330e7a1d8436d8701134e062487c4123816e04e4342890b09fa146418183bc816f04e409180b70cfe24cc47285e3139e06243db89a905960a0a33fc6850cfd1d2618182d11e5919fe18588c50f62244c0c488f3059a0a0a0e7c78b117502de27d8519105e1cc438281cf0e7a1b6c3998761090a19fc05b878b0e0224aa05bc0b7117519fe34284fb0a3220bc3988705039e1cf436d867e8d0b09ec1f6467f86aa1e7445e4355859a0d5209cc123027227ec4a684bb8a720c143a4413989fa146409c867f129504e627e813883ff030c05e87b2839f14ac55e81ff0bc212ea09cc5190a5e194c735882f0bc21cc43828ec90fc1048e05d8770816f072c1ea851909f61ec441787310e661adc347876105662a7c6e780b7024604e43088685039d1fbe1fc81fa8fdb0fdc12644bb81961f821edcde11361092e1ed824a831712ec7714189831618ac0c447eb8b5e12b23f4c80f1b250d9e01983668fcb01040ce8a4a89c7138c2f5426184c240343b847238b4e1c8a130c2dd0ee1097e12f82608fc314647f147df8b220a6a271c245159d13862c58254895f138c27084ae813314a455e4031888e00c43ef8098815b090c0564031806600c423d47df80a6015c7f447dd856622ea3edc2bd095d1f661e483cf006e171c1b347d79db63824850818e832f065c58047d58aba3d323e9ccef0f9e35fc2fa8d868f9f17c42fd8d808f973eb412a47c7958a09323d7c019018e02b23c4c7af191d159606b878883c715940f147c581de2e743d6c7c50f5a26223e2c0d101a625b23e1c28505aa0b023e0c309061621e23b8c7710a5e194c297843b0f3231ea3dfc5bb175d1eee22384ad00c23b8a3dbc309061626a23d9c3f91dcd12ce2d784b28f6320d47e647af871231b23d6c0cf13691ea601987428f4f075483647a1806600e40df479d86020ef23ccc41f085222a23cbc3cf0792163c1b34079848201e23c8cee519811e3e86c884a8f1b0b4486a47898a36437a3c1c5a70b121c8a3bfc5d10efb02a41ee477b9dc20f723bad0cd0c9906160c6818500311d76167897a8e8f146c4cb46bd8a5e1af239fc4e31ebd1cee120824c8e2b185422e46cb9a6e209452f8d288d6b1c7c27a46939a262cdc1c58d188d0f09047c6444d802611347da453385c2020c81d417d82fa14ca063c0bf018d15ce17b86090eed07f6295832103fa07ec0c184008a6705cc00c44d9885213ec30a85dd1cf21d943b387690e2e1bec386853109b2135c1f8901d1489144e05f90d1003110ae55b8b8c865309e42b940c7818e006218ac1d305aa0a145be8f811f3a409c1218143003103e62f28ea881670c547df8315016603e40fa827f1baa1a4c4a843158d6a02cc07c81f50a261ad407c831503ea02cc07c86b5085637f427e8433065214cc28d867f9ef614da215c42b03ea03e435a80b30a2709f418a89d4885703e435a83150d6a144c07c80b303ea053434384330a66146c29b87310e6636dc3b0873b0bba18f430782e3085514ce13e89768857052c14e42639c123a92059c0b304c6194461e40b384c603e405981f50cfe1b2c38a842b0e2614ca215c50b0606412c64f842b065d1c566ea89270e7e258a365c67f131a37544a88a050d960c3c4ef871385ae075a365c0d108461b2c0578a810d361a3c3b08a9f1b9e42f409884c08cff1d1c7ed857f0cfe142c0ec871506121c4c8258c9f098a054430785d715b211fa33fc67f0de6258a33fcfdb0cfe0c2437989448cff0c0c7ed86f3128a2934166867e8e8f2814379895113fe1c66182850b0bba33c452647138a163cdc8258615144d1bf6262912a8d0f140c2838a2681671d1c13180f90dfa02cc0fa4169859a39ea059c52501663f6c38c86870e2a) (ReplayFast.packedGroup 6 0x74c3674101860609fc8558fde81ab0c0c526876b0db611ac06a8101108e1d6446e4101860629343b486950bba141c12086f30202327c18488491e2622f2080c27f108636bc39640d5908a1d6446640cd860629343b586db08d60c343b98b830592211c7d981d71091029e48288fd0a0e177405388bf0f1629a43af876710961c1437d874b019a233c1928fc30de2237c06588ff0bca0f5420b80f91ff21804204851d069e16fc1b48389120623ec25e8634819b23f428383050f161da434a81db0ece1bec3af85dd0396033409887051b6e23fc29083d5082e3fe435b834f087e1154480850d08f612e44818a4f05e223b2053cfeb11fa1774283884b085a029c1cd88cf01aa237c13e80cf0216180c05785e1013202cc52e869b0ec218f430a8a6b120103560e886ce814f149405388cf064a15e437840a7814e212a066c0d511bd029e476830f014e36dc84388fe814f073421685dd0a0e1be43af863d11fe14841ea8a8114c23fe434d80af0cba29ac229890080eb3fac475406d97022412005c52f002201d41138101014e3c2c005815709fa335c39e86db0e02225c27e8cd70e6a1a2c39e86db0e021fec33187310e361b040b281d90a2e18841678ac705f2185424784930c720ac40d389fd09ba110c022859d00da29ac09d80af0d021abc32a80cd0435055e4ec82d102ad002e08080751e1614bc0088227014e13f466b87310e661cf46db87610db6062c7a08ee7152e3f1400580c9033e1c044a590bd0982373a0cfc4fd13b242ec2608f508317062c0cf8dad0e0225fa03ac0a70202004403a8f0b034a0bac27e8312834b27b44ff882b0ce901d607a80a70202004478582d304b20b3c0b284fd19ae1cf436d87350cc61a2c39987610e621c6c3608517034a069c00e82f907ea18844a587fb092618e415890bd0c22184c03a42598202029c27e8f0b00220b4c189851713b224fc168833f068a0962189c51703160c0c3cc83a285a727b44b189ff059e0c2421d833e80eb16a4027839100ea19b42ec872e82af27640ab888a833f05940b1897e83171dc44c340a7833e062c5198011014e0aa429784cb0ca610cc543418783a201e41458400814f062c0cf81d11e820a141698313014e409c0c3418b9ece067c08087470316261c18183e10d99062e080874700223d9c0cf818b146613f46f182e5061a0f844fe418b831627fa21dc5191445067e080801109fa3d9c0cf8cd70e621cf46db86db0876252c306892103a611ac3678930887713f400881011ece067c66b8733082b0a143ed419f8a5e27fc4b1819f1336074c3678b7d048a1f82202c30f0c42139a18ac9db06d6275a080c31502020c9c008852f0ca61014219843b09b635f2202d0d3096d0bae06282ea87eb0c242c1910e868b0c940e98538862b004408083150a2e1d2218ac0b3062a074c1928539085213ec1a285190d0a27421a2c5370e66101418590b3126d0c5629d8748824714b41928e108203048c08041e785ca0a82091c0f504c1040627d8011062a3c2c09181010166221c28b85350e621ccc39a871b0dee1a2c331842902ca0be43108ac70c1e37a424781311136137421f81e682030044062810105d73b9c7a08fc507ea077a080c011020213ec28b85350e621c6c0628a6b08520d146fd85d70dca0baa1a2c4150fee05942ba4123862a3c2c27d80110246221c80d886b03a60c942968ee70c122a5c2dc8a9c8247048c19281d300220d1429cc24101c61ecc74143458246004429786530689048e008852f03261ddc08081230a721ccc3298b790bd11dde27d81010a2e14d439987610eed12ee1df8436882b268c3d8897a820313ec20a8100862b14bc18a84818d9e2a347b38652862b13ec0088f670976120413a887b0f620c54435448189f607d44dc82a90902263225dcf6700221fd425d47f793161ec44db47f589f6145c29a87330ec20a1418f852f0eee074c3f9cee10fc11fc61ef894e8fc315dc3298a948fb71d8434788048eef13ec3c5892d0f62247225dc4bb12a114461fb820b051601e20c3c1871dcd120686e80d714090fbe2d9834683cf14440f383ef09010aa606282a903be158c0a1877714a1100634384011f2109d606282d5049a3e0412184d500fe09d23e7cdaf03b91ede3b083031ea2190441c874f8c1e175c164874e819b08f4066809e8203263408089de8f6742242dc4415882a28123d8c3111bc51ebe3688db71e0a242a3a3c5190e8d1e7622384ec8f330c24186897e8ee313f480d89d8833f0c0427f851b061a14d441c819f1e8d1d661848b828e930c0c88d4737815e1cea0b3c3511a890046130801102ce3034008470d81ba038400c46e58a361cc46db8e670e661d848698e790c2a27722f4ca851239059e2978653064614a412080f5151a40cc75b85e9049a0fdc1278c17007a01542c585931616323c62e839702cd1b66062873a897710a425d46cd9466266235ec089046d1a0e30c847e8cff186476a40119e16004212ecc3118ea097460f46378fb612b20cfc19f0dc9179e3bb87ae86730c3c19c45e38bfa1f3a219c4330f31174e1708e4286270c4c74c44f9863a179a156c5850559127e1808f3086ab0c3470042f9859e18da014c0290d0509961c78a5684b30c2c18489a683130c2c1868970816f28cc46b4011816e0624008418b85a2))))) (q (q (q (ReplayFast.packedGroup 6 0x66c07240d99dbe07c407180d9027109be2ee898681b3011c06c830b04de038a0bfc17f07e50e7e241801a868b190c258400380061b4a0e7c2e1029e403a071cedf0b32038c0e7891d0a36252c27d84290e9a1cc43998db70dee1d842ee8e790c1e0d1406c8a4f12763f843f84345848225346d78812839f14bc0be40e381c604fc0e7804681c707c4181892101c6446a18bc09105c208e2175c51d073d069628181a4827b04f4175406581c20192179c50515610986061873a83ef03d43e241d583aa11320f8c1f70689078e0f181c6829b05fc6e840038d1e36dc0e681f1040a000a073c5fb191d039628d85350e66073418283e105e60532071c519124502de0d88ee6802303940738404801705ac297848104c205ac36c800b09fa038c0088e9f062e14dc39887331b6e1d8421980b7149e22f43c588f088672a14463441f804a2fac2448c5e87db3a244d043df8bba204a032c07f044201921d3c38f1ac109665eb81a31615038e12c816b0a5e3d04071833388662a42174c5c50b8e0fa2144c42f08920a2212cc52f04b2194a144c643051210ba12ccc0d02d5089e030814482d709647b3800b01b2011c1a284fd016e0c44113845114660ba40b58f46844f13f41138f4702d623d426c88f0816f145c469911b08520c141ef80b685d31e5445e84fd0299089e76384fd1e8e1ccc113816b0ec211ea05bc0b71171096606c8047068a002c12c830b0a2e13f413d845284b3233c1d388fe83df000c0f740d99e160362043c0870665078e15181c482eb1d4431b414d860a146c8388f470a6a1c2c00140d9808e03641a28261029a05d40e7c27b091d05d628d804702ea13fc0f18305223627ea0bac3a7129903661a2804704c205340e7830b04f609640ba80d9132d096606c8920839f247409cc305130e04e488d414d839e146c0a685990016243c481874d04f61cf436d8331059a09d447b41cf829a263413d859911b20fb420f899c829b16640084047839e3b7c0a64003808e000c0ed414d868a073c174814d0a3613f429a87330d1e096418687b684b313f4496830504b10ba62cc8260829b25b40a6891b05d225ac142877905ae25dc14c855885d30b3418482e8829b05344ba84d912e112de14285d2880b053c0e3433f82d6101212cc1db03ba04c412c42e985d20cfa247c4fd0dc5073e00884fd0016238c47483171d3e0f7c29888e70e6628cc3b081ce828b05147a28a6c868b0c946da8345064a36d4008852f0ca60c940e98e6b1dde43342d98245068d11ee7e688f484df09ec28b826e877b0b3423d41758a320c0427f83bc827b3f9c7d88149027a13940ba4259815e09621a2c52f068911f6788877f207106f6044811c82ef413416b81770ac606f218bc517062d051e0c0814688f718843aa43bd883e0ef2229c3031cc1110e2678c8684df13fc7954249849209ba21dc503033d105600480050331102656e8b52880300e41b1408b800e430a040c08b010200621fac0c304a905ee2b284f482e305ec0b883f681af399406b869f1b6e1aec36885e522290fce0488dd087470c24322439f883637920f0cf1103c10b4e04881be83f328fc121814e837b036c048814f037905f60fb834482eb03143a281f902ea179a09fc2e105a604fc807407d817a0fdc0be807d03890bc6170860483ef07dc071816f02ea0fdc17843458ca60be2199c07d00310c4e20b8ff885f314b4192909685a7090416940f98a42035c07c42f18122045a0a7c13f029e0062169c5330fd909661708f82840f0b3419c4205840a081c3644227917205ac45e41a588821c520cfc441073d062e28e82ed1c3237a20abc77f14d9050e28e9036827714ac3f7410b8a1a11f2080c3051585035612687c71cda3e02066c3330286188a053c3fd0c9d01de71b8ed721d901d647982cd11fd00ee785803a80db1f2c17d87de8077029c01d891100da1d7c3b587050db611ac4758075122e0bbc42980771736236a03bc46b11d61484178407588d623ac2ee88f906122e0c42982410db2093489b88c88077029c03b803b00ea03344698fc311c611ac08586d2819b3fac4618285019a238c23586d305aa0a62001c1210005033654281d70da60b243b940759fd6230c4788303052e443a01dc0a700ee01d406a831f019a3fac28383030bba29343b4876b0d2a1b6c23588bb11961f740ed88e5015e04c437883d5082e036c1f984f9069e022401d40d580ee3fac066830d0a0e0c0c2ee8a4d193e1da43b5827b0d2a1b6c45d81db065a04c41648f4e819b177400086ce80eb029c03b8507060629343b4876b0d2a1b6c2358075019a443c46e40cd9f863fac39d8f2f117101d63b586db08d61da434a83030ee60b24066807511761f740ed80af02623e0a066c3030ed61b6c3b987690d2a3fac12082cd0f9e22f203bc303019a213c08080d511c611ac18586d10da636dc3b08fd1121a01dc469810b86061d847e8890d063e14942cd8415118501de0678a5d03d6243c0af862b00ed03560668101109e035408588d281ab09fc181830d01a90406066884f0202234c192830304fe23c4184832f0da61d8434785251fa224342cd8a6f11850406181827f11e20c2406ac7af065d01e60e88078819b0c0c52687690ed61a5436d846b019a035408088cb108e3c4c1cd88ba8203033408088450217) (q (ReplayFast.packedGroup 6 0x1032179d05102ce03a40a58ee702be3f0c0c580bb125e24ac2e182cb0f55062e1808c8a8297038c7e18435029600bc25e850f00763acc22889331262105c2ee867c8297149c192860901c63f0c47482ed0ed21a545c680cd926e143c06640e982ce038c7e180e911ca120c17686150eca0e6c38b82f3126503a60b38ee702be03a42f0818a81d3059c0a58ee71e82038c7e180cb0a3a114401d80e91d52156417686150eca0e6c38b82f3126103a60af851d08a21c1c384868f0ec2385c5c68de90c3a29b4788877f01d22e0449840e98a4e074c28780e91e650bae0cf89bc82973b9c0af8f41019614740a5818b0bc2067e75483330e0d062e536861d0315052e071803b086a1044773815f1e82032c24284511f86149c0e989bd083a052c1ff871d0e420f4c3478665171a0bac49885e10a1e0d4c2ad8a6c82cf3f0c0b389b520a226e428e831d09ee143c4d9892d07aa072c182819e863b059c293831d03f6060482884511f8626e44da81e1089e1bc406d81d309ea26cc1ee877f0b9a39ac1d9854908b1059e7738fc307b626cc2ee84511cd63bbc538855f0b9611842a9843513620d7c0b34461894a42421edcfc31346038c46f8527064a26d430482cf0c2a0ecc2a280cd125a408c24a86210b8626e425e89b087673f0c30a850308a226cc2ee84170c7a19e43b28767086a1c5c37d83da81c716f47e1879b1e823b9c06d816f073e021c07184350992413c01c82f081c73f0c07183b31dce05bc7a080db010e0e7c293853913810ece7e182f90ca211441d980e30f363f6c2938601086a11842ac460193620ef44d244618906118422cc5dd0a06110422c875f1fb9116628e841707aa2b3435b43b381c63b9c0b78f4101b6021c3cd85bd1fb63f0c29389d1138610d476284c91d62413c4e589d313720d3c20b83b281c71e6c22c841d01c5120e4da83bd135110767e181e909060dac4e540e388b23b9c0af8f4101961e6c7e1852703d210747e08e6b0906272c4e485e108361474071814a883b11643cd8651083a3f0c4e58fdb1f8615664d389b3077a272220ec459070a1e6c77382271fb63f0c29381e90dfa13142088483134e272c2e18621083a37ba22cc459084a3b9c0b78f4101b6021c7e1839f0f36089c7ed85270bba0be4230847109a614e637e8501822218da269c9d306d6273a238cd570a92358a230c3250faa3bdc5368db1154a177a22ccfc30f3610942ee83511fb60be432883b3137226d430a844107aa11621d9c5dd0a022e043b386fb1ff226a41de89d0867b0c3456a42a9826e00ea0f1c50d0765043e08781e284b32964516819d14cd08362698fec82e33edc31e415b82e207e2084c1090075051e0848147080a056c10680f10a621c4c2e980d709f9083671f815b880a0b3407885e6828f03c427d41098336180416882c901e208340848653028e156413a8eb30a2d051e73485390a66058c07882750a2e11440cd8bf7190e133c1c2809504b22c2c09884711d76145462e803d0bba0cf2084c19b0c020b44078820d0552145c3298eb30ab2051c2bb87850a5a074c16480890cfe056c76a810917ca1744230420d85a21712093c2ff041a030c09346458bba14522f1c5e30fa617dc2ff8da289f3177427c463787ea3ebc81f4635860637c2311c4db1cca0f8222cc50108b1002e00589788077002c01d46138016389a301c00b1231180600589e08bd3002c55745e78016224a2e9c00b11091716005889e8b77002c51245b9801626ba2cec00b128d166e00589ee8b07002c4f34579801628722bac00b116915960058a288ac7002c4cf45598016282a29dc00b143d14e60058a0c8a6f002c4ca4535801624a2299c00b131d14c600588768a5f002c500452b801627e228dc00b1191146600589088a2f002c4a9451380162572288c00b12c91416005886489ff002c4b444fd801622c227dc00b10a513e600589cc89cf002c49c44db801626ea246c00b143511fe0058a148887002c453427980162712104c2cb02c20c3413c80cf0411109e8738dca883b3f645528e071aaa15246b04419898611fa12cc2591899061e0c3873a882713842e4428d851a2174209885e851b0a344aa841d12bd0a36213841912ad061e246831b0482074414680c5214a3e4421781871d4a2e5c2c5872486e7110c292855306e61542209c42708262182246d0a51f22087c120848d01c21442246c0a1213a093c790858b046d073e246861d087e073c53644d9860238845c6448f86463e5a0fcc24d03f23d3a0a5c51d08820dac246414986860b842e9814b01660a1c81481490a25120e4e38fc3132d120602e8f4488f743944ac440d881a1d92229cdf31d99000e186850b0602419c1aa80030da11136321824b0b7510a63f4860f0dba203c6ca4409881210a46b983951a8510a61cc9102868b14a41a243fb8a4e0fea202c65308090d0e6ea8342834b3a140d24343868610a4005844c81e3002c078444d81e210ce0058a33116910a625b800b01e221dc6158892881b198c79c44058016260c44f43e18016281a199c761170105ae55f886a808f2e04445400b82d614bc329800b008e14bc199416b981a3b7c0b542c58b620b120f8c0530321073e3bf84f4827338bc1be80e580ba045a071d0490819011e09f804681b3004c0e74047808e036418880e309fe) (ReplayFast.packedGroup 6 0x3ac415889d7127a222413f874106610ac6164862105621b0c3b082e312920c14285863f0c82183c2eb8fd485c71b1436a831882570adc10a815f059214ec2c1862105621b1c350840d0e5214ec15b858302be0b2410a862105621b1c350840d01d2110c29686c50daa0c8c0958dd90a5504ae0e9805f05c63bac0958e32881b293c29b426186464052103c22d04560d5206ac11d023602f4860400381aa155406a840d0a6214142e28147000607d41808c4d16f6081c27d82db0bcd000e06a8e690bce14142e28301081a14c4186814721ca13f429083a300050356329840d0a62114c1308505056602bc16e80d488a730342e9440d9d6a10340a38f64881b3ad42e282d50bce14140a3865f0da61a3c184849f1bee0acc40a8a9e84c31a346db840c812710d4049418384c20c8c1208eb70e1a09b40c18221024d082e28383df0dfe2e02093c20b024d0a5e18282970655107677380591e81104e1178270881b399427e436d81560bfa124c323085e09221a5c5f706950d5687b835506da2d22203c2391e2e08ca087cbe9033a2f22049c4c9074e024c087811a880b33fc2f78d0087ff0c6c7f743e587ca20c21fec5a31c3d0f9615f80391b810f6e452895914d228421e9c5ef18710ece13e827f136d0af613f866682fb343468a838b166504f605d840480db0954036824c81770f4c0be80bb027905f675a82bd02fa00ea15ecac1057a2e6c1e985e907b6175c64f827b0766139a1edcb9b057a066c56083d30bd23ad412a80af02120f6c13d87c909cd0f6e5608303065637c436985dd0d1e43fc28843d3864a2e6c75a81d3050a1fca15ec2bd1d6a15dc3ea8b9b1ded0af675a8255018a145c057852f0a0e3ad415e83e08767142c18186410a2a1dac09886db08d60a942dc83af85aa3d3a1d3c093086a04721d2c9210c1a258a1cfd04b0982327a1cdc8d101ae241a1b6c38d16c10d561cc83a685830ff4160429b853626421a9c3af1c5d0d3600983dc863b3b4c0178364814f0c7c053420d841a1b2c412878085f32fcc0ce8bd285e7344468d83e517110bae5e68b01033a2fb215ec5dd0fa21e2a14dc9bd01ae283a106c6cb041a0e541c38b4a841b2cfc1c78d2c83df28c479a856a82f70bf40bd41bd89ca39320cfc73f2061060e12190068303149417b8241048a1dd47cb401187f6379c046801082df0c0c3b98355041a1b4a0a5c51f03dd02de05b8f090465021e0a58ee702de3d0406d8087173638fc394823305c605f20a5c14b0b7a3b9c0b783f71e82036c7e1839f0f36149c17c81810a8e06f20c0cee702de3d0419281d3030211f4536418183a636c43058fb48297149c37e8fc31e823b9c06d839f02261402074c14b1d6a060406689f51e82036c0658527064a18247738fc313e6105c1ea8feb01d21d7c38290690a3a27dc828818302761ca40cf83f70379067e192811103161af20c0c14b1fd6067c14d818112ad0a6e0cf8181029603340e18954833f052c14d8feb033e24f214dc303029603340cf8feb02d2073e3698761170225520cfc14b08b603320c0c14b019a142c185827b08d6412c369860f0d1e2a7c09882850535052e0a58b9b04f1052e75a852b091a070c23f40e993e61e2c4a440e3a1e60952066c0cd1e961944066c0e9019a3f0c2938f411dce057c071814b136e26d44dc850d02ce26c420d836b0a3a032c0e989b307aa101c3848e17039e124a071c0e30075052e773815f1e82036c0658527064a18240748fc30296059c1688181137e270c28e819f225626f4175841102220f545c085e1074a1d7c536892f0e0a187415e90230f6a101c3488c210c2216820cfcfc30302052c0b380e9138626fc28e82f305a23b9c0af8f410196089c2a4819f14da187415e8a33125e408c3488611137a0bac20b83d518be307c2d087b4833f14747a080cb033d0bce7e18167137e3d0406583250a4e19340cfc5e105d50606074814b05a2149c2868ee7044e3d041928fc303a606043268eef14e215442a78f110b6618b482e81130576117c349418181d2052c7a080db0a4e0c943048ee7044e3f0c0c089d10836067c2a481110226272c1d283d5126e0d343da419f9f8603a40c089d10836052c2e182d102ce149c773815f1e82036c192860903a63fac49b869118e204c46f98dcb1ec2049a0c0c0e90296170c0b385271dce089c19280cd030244ac7f5819f08360dac6aa8df31d021724694858b181e11c42ee8212833f3f0c49985270b860b440b38ee702be0c943488131033e37cc6e585c90b163f520cfc52722560c943048ee7044e038c0e98c7118c631141c3812b18aa0bfc2378f60831737cc20941818b86149c7a083250a92044c1b6845318f9059e2938ed8829703340748fc313a60b444e789c907aa105c28e8f4101b6032c77382270a0e2e042ee8167033e1d7c3b287671356178438286630df6060453684071ff21874269834f0c7227042df843501020f2a074c0cd01c63f0c828803b1e823b9c0a580e9135627240b3cb810ed61b6c1528763126903a67a080db03a6149c074414b9e82036c0e985271f8603344db80e98a1a3b4c22384b9086a13b45298f231ca60f74256902d0abe381a066c0e902ce038c0a58fc311d23b9c0af8527064a18240c580cc8297059c074814b01c63f0c82882f311ba238416682ed0c2a))) (q (q (ReplayFast.packedGroup 6 0x8ee2fc85fb1861085661a820d8bfa31c2102c0230f1231720fdcb230045076e23b8f2504d9075e1b5802282fb05f45988b2f071e342a0c7c78d0f1d05fe1e78355004505661798b8507c62e1a0a3c3cb041a008a097caad00450436078800280b70d44011400380b6043400182d500b5000e02d8f4f09f6000c0ac85750262016c18f8f0b028e171417687550eca18743458e4b1edd043625b800280b7000c02d843281bb124c26b849080b73c2c2e285e70612051c872402380b6008c06e812f01d31cb428a80af026201b202dcfbf00b5027605a909a80b73b7c28c805b088603a429b8f67031e027434d82e31ccd0276011810c80b703d4309402380b611fc011852b1d6a14dc04e805b00463034295409d84f208fc246405b80b6194404e405b804627cc02d89b102fe118c4fa417f804605fa02dc02300b605fe7f5889480b7008c4f986f3130a073412b850702fe143c0e880f5085a10e44fa80d10a420f542928b9d00b638e427a843f1ffe1adc351875f17de2a0202dc05b00ba07946398c1f18be377c51b8c512246303a0e7c4471e4505fe04e8651025f008c2ee89f2813b3fac04e40e781ce30f204ec50f0a4a10e42a84023813a03a4011812f01ba05fc5c085dd0ed61cb428a86db015e04c4235896f0ee60b247c1417f813a03a4011829a825f02747f5812e813b073c18580231c1e0274181832f0da604363b080dd217a175c2108dce813b04bc04e810d08723cca086c12f1baa073c18580231c1e05fc0ed80231c1e0b4419886d11b6e073c732860d0166228c16883310da21ae40e8830b019e04340c780990bc2099c11d8b7c82ff0e6c0e7409d825e37540e7830b0046383c04e87a303b502760118e0f00760b4419886d11b6e073c185812f0c1a02cc25c817f0a922cac04e417f85a2073c18580231c1e04bc0bf8ab91149073e011887d025e073c4708dd501ba075c4b78bc70da236dc78289be83af008c43e812f039e23846ea80dd1c1e3f6c6e98f371379073e0118e0f09e61b4c3b08b811379052e2a48c3c81af0cbc36881cb040a142c369868f1b6e2ce40a5833c813b04bc50990e50519008e04e802301ae03740e7827f061a0c0c5c1832f0da236dc7828a0e839f04bc6ea88d104fe085427940d7813a008c06b8a691321035e097809d01ea008c0e780b3178e1b446db8a4f01ad073e09781d70da630540e741d78602419432f81d6839f1b443698db70ec23c141768a16813b008c097809d039e3fac43641cf825e02747f58dd5109a0c0c0e790651ee6075e16481d7031d073e0978feb0da61d845c088a0813b103c06e402384ae04bc0e981cf0de6037418181cb0d9e3c7c0c782810612197c36886d30d921a3c3b082b3153e2e0485e8023013a176484a80b8839f074c14a86cf01ba04bc1908fc30a4e063c18482cd0cbe1b4436081cf208e07ec059815f0c420abc1408f1e839f03740c7830904fe197c36986d10d8204bc7e18299016600ec0c7830901ba04bc60a81ce85333c7c1408ad300750a56379812e851b3b4c508417785aa0a52097c327051a0ac4097813f04f104be158848d06060c2c2cc817701ba063c28582cd0f92439485c8df7015e15e429b85d70a5a094409783f50ae505de158848d05ae16640bb828501ba0a6429b869b1cc90ac628c830301d214dc158831b0f9a39a218dc519031e0c0c074853707460b8e290848c85632b5c29d428d85de110a104cd9f1b2e18bc6d0420785d600ea0bfc0f5065205fc28f80b283b72cac4c841cf81ba063c16584d91656284206ec51301ba3efc4a440dd839e0374184830d031e414448f417f9cd208240c740dd81ba05fc42e41cf92b6037442e827f03b6230416881cf0661076e28980dd10ba081c48f8fdb031e0c240bfcb8312a9037606e818f0a26076c7ed80d70a2603740c781db097e05fa0edc51301ba063c29288c105a2076c315809920a2247c186847b0972167c3dd8f2883b723044ad8b3901d2247a06ec95506122cac13d8183125d035e0c781db01ba375416b8713051a24bc06b8956851b0a540c742078a3e0c0c42e8dbb01a2255a0edc0dd1326076c7f5834283b7037448f82d705290376103821501ba21b413f846b066225bc16481d681bb076c369846b12de0c6c1208f9107fe037409341db9fd6247c28583030d1e076c134c131075d0856369876117022642103c207042a09a426f86d10da636dc3b0860d1702284a134cfeb1181085618180b30a3e085418683030c1a2dec6db82c90da20cbc0eb8e0e842b21346dd80d1120d081e01d82070da61dcc1648294840f0c0c34782b3015e0b445bd8e970d9e270c06b8a18831f08544eb820712fa063c4778e7f0ee61b4c3b08b8113c5081e074820713ae08567df8582840f22244f18583170629a41868dd3127a1bcc4be418f93c6063c6ea8582831f0c3449e8301040e063c444420793ca08fc0c189a4831f3a3c4f2417586c616541b0412b82560adc17081750456081a0bac52900be1ca40ba812d031d08461ad8288840f0adc02f832305c2081c75b818e840f0adc095852906460b8411681d304223d047aa826914da0a3c2558355079e184c29482111da63ccc01d83db18de2f3409b828c825711dc116822b079e081c02f82b71c92057c095821505c2064a10ac21505921ca40748f330166) (ReplayFast.packedGroup 6 0x2d621d2c389084a38b465e437d964e0e24671427984f2162c2e380bd0aba17741be42798bba09e42e3858b04620e942c58a830b1e157c2ae83d11d7a38dc0068d9907ba447213cc5c705ba162c05e827888b7157403b43a58a9231fa1bec23100ee0cae6ab838916ad0a5e57f838918bd09e632985dd203d06ee2b5848f159506266548389162d04ee57d838d189d030e62b836b18c902f62e3827908e206ec05e85c704f2163c2c5858d1826324c2458c56817b11c423385c7073209e42c7858b0b1a17f42f784b509c2030c05e813b13f643bc0c4803a8277157c2ae85270276182487e837d08b5062616883031fd6062423d832b052e0afc3688db7074911ee1688189052e2ae44b044718b8e0e6413c8fbf0b75119e2e38461873209e41ca88a888b7337c1b58ce888b307e42a483ca88a7100423383418aba0d040068e3688872b241aa8ad088832bec1c88b0288670e246b6443187263152212c38907263562203c12f0e86101a07fc0ff1ab62d6c1c48d3c884335fc1c98b6887bf0e441cb8b5680b7141c02d844107bd106e79a8fd90c9d101e14d8d9087f72b2c73843e1871231b21e8cb6f1ade0e246a743cf999e2ef46d48d6f1e1e301a1d1cb631a8a0e5c6c8436d86da13d2199cb631a8a0e246b142f3981e339c0168b3a81ff03fc697838d168103fe1c980fe84cf0ccc369415985e6099c0ac43439446069451043418abe0f7219fc3d10c950c8614d8c8e8207040c57f43159aea355c1c08c0085df35246be839316cd093e62e8c7b06d631b2113cc870a8e0f3c63e41f9849e07e462a836b18c507e61c8838b189d03e63c5875f0e0a03e41f0413f9e16145c086830309fe02ec29a818309ce04fc7328db70da20424832413f827e089c0fc413f9e16194c78585170606167427f80bb0a6a14841d1851b059a04fc1708cd4827f3c2c28b813f04f6139a09fcf0b0a2e0434181859d09fe02ec29a8521074604fc28d422789fe3c2c28b80af0416144205dc0bb0219069e03781a6828b089c1a08144853b0a6c67d427599c233ac1c48b2c849f317c628838718e1091e5af83891abd08ae594838919b5076e66d838719c906ee13a852e836f37e464141af804a310c3198c7c82173704882810a83173b7c17740a38146132407840a39dbe028a0bcc343016504f65a1836b169d041e69f8d5d07122d72081cc71072e3142075c41b01d503fe5a6836b16b5036620d8b0a81470bbc6ea80a3002203d421c80d881d72bec581838715f9036607a810704c603fa051c0f101d6028c2a480f5097e02cc26281bb036200448938c6d175209fc0eb87ad140626243598441067e0c52051c0eb156a13140dd81b701b2028c14e81c9049d0366046808301b20062075c083002203d486280eb1d4a091c12640b7897e384a008c13d1fb6149c00880f5064a3b9c3948e57016e05e40d48102816f0c9429380b682072c040818b7e82f3004409e852701ea0c9472b8fdb0e5205e4302818b046905e6293832501ea05e472b83250a4e06bc7ed8729046e09542c58f4914da42442ef417982f241cc170904705ee05e425f8cb301da0932008c011027b09fc76f813c8023076c264801083b70c84823824103b60fec04685271fb603d42108aa51c0e101c11b8f09087208aa210c3fb1bce3f6c5368f55217d106e20d8c550712318a20dc38f072e313a0fec6e1219503b60508ea503fa03b2207c55d06fd06260c1818882db38bc0b6811a84eb09d42cd82cd06120c0c196810d21ca1b4c2b290d32166144213ac27502ee1442206c183000509d65398275000510262e0861f0c7110166248b0703422fca1ffc13703490ff63dd8e36845708ac116817e83bb07741ff430b872a0a6c19b41dd87fa21cc13f81dd11ae0b4419886d30ec22e044cc41dd881225d418585631baa2494202830116ea10244ba830b0ac63754492850b080a0c0454f81dd026202bc1cf44098ac63754492850b060209043e784050a160c0434786970da61dac19886410e9e3cfa202c3fd04fe21ca1fec3fd07ff3c2c4c543fd93322e043b586db0ece1d2c2ee83030ac6060c4ba827b1cfa0fbc16482d10126235a0d2c1a51fa10fd6311853287df09e414d860687cf0a6c6b943df8dde0bb21edc86b123a261c38c898887a30fbc32643cb879631f21e7cc53072231ba1e5cc61070e314a1cecb8312bd079e0f38a80873714347f943858536364a1abc38506ad0dc61c2837086df0e141b74023873a008a1cbc39700450e6620d8022872b10c40114393872a008a1c8c393004501ae0358022871f0e44011438d871e008a1c5c38d00450e261c58022870f0e24011436b870e008a1aac3990045076e71a81da833f12fc0cf42c1863e0b02008c2e1002107e617081f886a3141c1ef40e39f12038a024c04907f9036600780d8819b033405d407d818601f2080c50b02010cbe7178ebd0519004e045801302b90ca63bd84f480df01bc011431b8bc61f4c18d8404863b3ab418e431b8fa617cc2fc8d0485f3022403f801880a7014c800873903210b8e0e38197007504a6094812d037f06fc10342d78ff20f74054811685630be4583429b8b86008a14cc0a902310a5616881a682fb05f401140138026003c079428d88120f440114279884a008a133c3e71de5085610a8c3718e617fc6444215842a)) (q (ReplayFast.packedGroup 6 0x171c01f8ee50b1e00f201fc029046500f658085d507123182015c3891ad100a601e83350056096c014402b8b1600fc1168c22805316342c5803f1926010c2bd85c70b1608c4015803f1eea043419a803d0082008401483590dbe1abc22285a700d500a62e3858b005200ac021803f1d7a3dd42ae8e371506157c2288457009a30145e281b916ee134488e87e703c90136021857b0b8e162c118802b007e3dd40868029008201340318cab146211f464a82d50556269a026c6a50d5e0134035cc95146231fa031c0210af639d2020cb1315e62d8c0168a31192a3a44026403f807a010c0158335045a08c4020803f15ea2bdc7ac8dc700c500fe02080290b8e00fc83d8c16807f00f419a80fd007e010c01080411eb201c435286ab03361abc373803d008600ac0148335045a018c614854900d5018e2ae8561088a085c2d3829f0d5a0092020c03d00860cd41168041182230847ac86a50be21abc0888c80808301041188b66808332b4021858d1b3e00842bd8f590d561b9c0869078807b00a40158f69173e00a401580411ed20cd4116803d172501067b4858b174500f62f8802b0b8e3dd401e804300523da4518847d15962eac5c88783177d00f6021802900563da419a822d046216342e3855d15c22b7c5728f590d4a1aac35786e71c6e043401e82ad09d22b6c020847d15c5010e014802b1ed2163c5cc806300860cd4116858f0b16315c6058c1b003e44b42f886a518b21abc088c643076e1112038c01f210244b2031c2310b1e2bea021c58f18b900ae021858f0056313a021c58f046200ac02180630b8e00a483d8b3c8087010c015858f0b16315a021c5c700c6163c19a80290056010c08885491946007c2f8912d00e2351a088c3350b8e018c2c780290056010c088907b194504462c7801f225a1a943578a37216a09f40018b9902221382031c02b0462163c5a28d330b16163c01580631a9d01c635286af0905018e015858f194a171c2c78335005200ac021801f225a1a943578a371c5a095c5658d50808708b465d822d20f632e2015c02b0086171c1c4802920f631b2021c5c700560e2419a822d197e329c7ac80430d4a1abc7168d651ad22b2c32182572132359a015c23100c62d241188063161e3d6435586e7005a00ac01481b900d615245a8406b8052171c2bd807080c700ac014822d0462171c2bd806b00c62c7458681b9005a3d6435586e700e208c411680290a922c82038c4d108a210f413c835880d71a9401485c71eb208c458884370a922c62031c231066a013c01586af146e13a412b8acb162a010601680290462171c2bd8acb16ca06e47ac86ab0dce04341ac845109a215245b9402b866a08b4118858b0b1a171c031802b008206245a68b1f16da44b474d86a50d5e28dc274825715962dc2031caeb15d22b9c577804f005a44b435286af146e13a412b8acb15e101060318457005208c42e38b0f0082084a031c45700560cd411682310af604341ac86df0dd21abc3308e23161a013c51b84e904ae2b2c58a404184f210e2014c335045a08c405e858f0b16171c60782f30052086c89686a50d5e0e942e3858f017a08c41168335181e0bbc03580290b1a03fc179858b043644b435286af00821aac373838917ba115c156832b08ce062c2454041967632dc6948e2d146e11ec69d402985de01ac05e8c0f066a08b4118858f0b1a171c2bd8edd00822cec65b8d3d17b62ffc09087230fca06740148d3f0146114425084cc80830bbc1b4806b017a303c2c5858d0b8e157424280411b120c540318be0808302f411682ef1dba1214020806b0462163c1798c0f066a16342e3857b225a1aac33786e7091a01c40cd846706b2114426684a10922115c238449197b22f0c3918be288cf09e423380028083010c0208bf8891b028c245c06f00751216177806b017a08c4607858d16b62bb422b8213021b09e4233810c85df02f4118858f05e6303c19a822d0b16171c5a9846d198235d489686a50d5e38b46bb8f95176611142d38d7b0c860bba236cd3516a60e246a9406b837211b4035432b817a303c118858f05e6171c2c5821b225a1aac373857b08ce0d62035c0bd181e08c42c782f30b8e162c10d912d0d4a1abc035803a84370cac69c406b866a08b411880bd0b1e171c1d285c7017a08c42c78335045a01ac2458e2d084a2b2c12b821b0b4e1214083448b996e0e2465e44859c5a1094565864304ae28dc6af4425884a34ea1d2cb3b168e2c6c1d28483946e11ee12b8aca88db02f42e3846d08f602f453d447b8b8e157c2ae847a88db06e423684d10a8a31ea19ac22d046202f42c785c718120cd466c8ced19622c9c1be8edd17f63364518878319ed018e22b819d00c50cd661985c709063af4518849d08fa2b2c2428549066912162e3848308fa2b2c5188baf1d7911f623e8436890708c42c785c708fe152413a447f8b8e10da115c22b19c911f62a48a31091d11c60ce8c0288cf09e41168231017a162c2e38439181e3eec7ac86a50d5e11c423e84670abe157475e8e370a4600341ee8f850a9911f62af855d19da2c9c1c48ce308f73af471b91211f0911c62e380bd046209e427084390aba143c7048e3706fa171c13c8439046215742708e091c6e02f46078f590d4a1abc116858b08cf0e945cb8aca874b0e945a38b1b1eba) (ReplayFast.packedGroup 6 0x12046a983871ae512061b583911ac111fe2b8844703520e6a001c7a3000500f601e800288e711cc00141bb8376000a22cc4590005089e113800287370e6c001447d9e86000a085c10b000502de05b800280a7014c001417582ea000a1e0c3c100050f961f280028127024c001419f833e000a0f7c1ef000511ee5448002863b0c7400141818302000a238cec3000506f60de800283c7078c001416782ce000a1d3c3a70005119e7f280028833106400144579d62000a222c48f0005110e6ea8002887b15ac0014437982a000a017c02f000510d678e8002886737fc001442598d2000a206c59f00050afe15f800287f744ac00143f5a23a000a1f9c5a500050f868188002879b3ef400143bf9d7e000a1dbcfeb00050e96769800286fb3aac001436d9d8a000a1b3c52300050d6629f8002868b14f400143398972000a19ac4c500050cae2618002865312fc0014317897a000a18ac50d00050c3e264800285e7149c00142ef8ca2000a16fc43500050b762a9800285af153c00142cb8a96000a162c54900050b062a38002855b1514001428b8a86000a130c5410005095e2878002848b173416b42338b7e40b20a5c14b000507961a9815b8902046a0aac525000504fe1308002825f30dc11d8c348213000c2928323031503e60c7806b14d903c6001829b191231f42a480e681d3031c03640e580ae3d1206acfc7000503161e6812e805b00b47ad40c1846a2c02036c1e5000500562da800b81ca38da001c0031e1600540cd82568007035406080150336002c078800301d2031486980f905aa093412a806d0f960bdc2eb87d502aa13542c9807f046e1d4408483cd09c63bf42654109802a066c00584d1080d03e6785865281d33c2c329813f0016039c07440e580ae039206ac24301e2401c00140bb88ee051a00ac03b01e2000c18b800b9e16002c1168257001616c400a8063043e03c400a800b01f2000c11680bb077e056c1f940bb81e2000c05d80d4802b002c1168015018303c4206401581e2000c005822f0b6202ec715805f01aa12ec0e2400b805203c4001800b012a17242d58567031e024411880bb0182133c0848233002a0b02084c0bb0c06064c5fe900d021103063df80c10ca508ce0788003005208c404a821281f303c40488002802b0a2c0f8400b80160b74119400b84660ab416480bb002a175c07c813f217a1d7c6db83f50176002c6fb40f98b16091200ac0f10006005432980f9192e30f413d84f881f304fc05d84db0a6603e429742ad972e0aae2c582799e421ee2122c0f10006177c12287bc84b7325c2f88c9a84af194c0848c4c848f0014702420f8112083a11acc4303422fb2110c6870442006210dc59306cd084e0c782c50b91063e0148e0682df110c51c407b82de01ec44b416f831e05bc109418f82de217c0c7886f11160b3419c81f502de217c180818f10de4194369830d0006439460a88aa82df000c6ea803b05a2143c0e8818f10de0c34292816f11160a1418f8b3921ca07d4455844701f9085e1a28098831f000c0c78fbf112d063e001818f11161e8c109c17710bd063e192818f0076411c10982170165063e0018309031e0b2c1528a770da622ac60a821b0165063e001885f031e1e8c437418f90be05be0b780b302f22ce401d416f86120c9c14f80031baa063c872803b115605840b7860f0f25086e0bb888b0596142c0b283090cae1a446fb88150f91084e0018a3310be142c7ed821302a6222c44b8309059a37dc24f879f0f91085e1de88aa84270b7c001420f806e04720ebc18b00520c8c70383fb0c9106e686380290469062e0148c7883130c3c52a412199d60e1c670411183ae3582015cd4900562d9a086ccdb146a339207ec36d065102f66a6843316d501ee7df8002809b01341e1806b8b56018e01485c8809b0eac04a8c5719120e1c6324049803e432a01fcd511ae20e245b94029817a00fc2c785c700923b94117858b043601ac0318029020e190c2f8804c80e30a5c628404d884a2d62014c0bd007e16342c785c700923b9411780ff005218c4026404980c602f401f8c0f0052163c2c5858d0b8e157407e8d1b1a723624661802d1ee21a94357807106fe3b5c5ab8bb51d4201243218c9480e300a405e803f0b1603f42c68d89181e163c69c802d1ee21a943578cc31aae013c51b807b09d201c207ec063007e00a405e858d01fa04343218cd319ea18c467b410d81fa02f401f8c0f0052163c2c685c70aba15ec088837f1dae3dd41798e91021a01245d88bb70afa2e3a086ccb5198e3304518810c809301245ac8d1d1d4236345188d76822302f4607858f02221ac47208f5919b1044601480bd00f7334c6588ce3009e1c447788ced00f62fec14f8cf7094a2a92086c631199103f62bd858d017a00a401f8c0f041e1a94357855d0b8e08cc1bf806301fa09742f88d59146e331207ecacb0c86095c60f8a371aba34543188d5a80c702f401f8c0f0052163c2c585c70aba018c119837f1b1635046658cf91abe3d6435285f10d5e120c6c7407184ae2b2c6c34063817a00fc2c785c7045e3b94031406b86fa3362031c2471a8101366868d1507122cca021c5f11ae233446578d51224a2f02020c5f11b3500fe01f85c7087100fe01f811509c100fe23f85c7007e163c02085490baa3b941f08b0a8083)))) (q (q (ReplayFast.packedGroup 6 0x340a0edc12105be015c647412185be00341af80d900ae1f54790800b024217d40f340d985be089c0ed804d07460b1400a80d883b70b7c2fd81db002a04820edc2df058a00540ed42278452089c071422983e2089e162902c83e336a42fa8d0683df038c6d241e79aa20e1c6b840e381c617b42fd8d0881c7369c2f88d02801b00dc0aa800d0aba038c32682f70499038e16f82c500ae018c816400d801a0b14071400d801a0a2c071c01503cd003616f8acb01c603840068e530376003c19181550ac200dc0f781e7022e015417d82fd01fa126422741ef9dca3cd413682fd094d038e16f806b1e52079c16280e30409079e07182df00d60f2a071c2df01c5075e16f806a802b00dc16f8014822b0bcc11b8239045238aa005c03705be002a086c03705be0ce409c82c501b103ae1b383151c8d00f601b81170b5a16bc16f8a6d087a042404582c51c0a00f2030c113082500de16f8061068a00dc08a836701d63af4130802a81d70184130834501d50186030828b058200dc08a82df021a06e4015410d85160b04075c037022a0b7c5b38d97072e3522030c2df01d61f9c2b38061058a018c01b811505be021e647810d161501863f38567022a00dc16f806100c60312030c7e70ace157c3b68115048a029401b82df0e3e0dec03084eb1c0e021a075c0eb03e20b7c0f382c503ad079e16f80630b5616bc01b81150456072619985f11aca079c6a340eb839213c401b811505be089c16280eb1f0a07ba066c25f019902f62fd80bc846717c4640422785be00dc08a82270189086621e84451e2107c60f887d505be018a0f8c2df0faa00dc08a81f106f603aa0f8c2df00ae0b5c0e484f1006e04541fa80ea839313d453f84f5058a2a32086c39718b900de16f8f071f12377c2af83150fce00dc1a2845f0cee13d201bcf7d05be3e240e48f070abe1f9c2ae8037022a043420385fb1efa31f20e4cf070abe1f9c6ef8f89146a0d9c1e684470cee11ca086ccfb069e2ca418a838f155604346728367094e0ff2032c2df066a01920cfc2dd066a0cac21a8372825b3224639838b18c9015e2eb819f058a0ab41ac805703e21d0c10c87d51fae00041c081470392014e0d884f5093604b4029421980ae067c7d181f100ae067c7398743058a3f5c0a341f180ae067c16281f104361f547eb838103f107c602b819f1f46067c162805708c207c43d48fd703f107c662f81f115fe0a5c1c78c5118e243cc23780630b62303c19c8c770b2e307c2c38fc5053e296a0f8c335036243cc0818c511dba0a5a029c0530e8a07c2064c86710f62204186878680af015c0cf8359055a0b1410c8fd70192051c01d833521e508663d480571fae1162064c1471efe43cc3a1825908be001c06441c98ff20a6481e4057833e0b1424280570faa0dea02bc19f08c20b1419c90f30392015c1bc8063020507263ea8e36833f3f5c10c81c9053a08cc2308247056e0a347dc819e856f08cc21c4219853a08cc21c8218853b08cc1238439090108ce12387d51fae08cc03b8480848f175c8798fab0e861ea414e81bf0012001419783411fae1f5435e80011c6e0adc123806521090d0621c832fa1e60b8618a83be853b3eac3d482e284970b0416282611e45091e16082c504c23c8c87942339fae08cc3d482c50faa0dfc1e542338bae00047eb82c504c209142398227018a43cc7d58ddf08ca2032113cee5046d081e16982068437083c3a1419f870a35ec3178d7282df05bc1238e3c82df01cc51a844706ce0c540b784f506820d8c2008005033d01ce727835f0aae0d842ae807302fd00c61b383150061073e23681cf167a0dac5a44219874a28d419741e787122d920e7c46d071a0e4c69541c784fe09ec43340b7816e025c046832906c60d84207847e8353140c31e40b7816e025c0d48fb906520b840d741a9816e025c19483ca816f00a404b83290b9216bc6958097005217242d7818f0b560ca405b81a9045e08c46728cbf1a2e329c5ef8d651ace1a646e38218838b38741ab41c18bfe17f46c841bd81a2033c4e341b98b5e018a0dac58f063906ae82e824a833f0c541cd816f000e1ad20ccc4370da5027604e86f90e0636dc34b81e6829f053c03d842313f5053e2168417113101f61b3807c829b0d9c031818f0fd5050618486be8253111c23e40c9a07a13d205bc063031e12ca03ec315039d00d617083290332071c1d2814102521f5403183c9029a072485483c106ce07141c180351ca2047419483c9016e0ddc0de80ef015a053a01ac17306520a8c03e8035019206e488590550ea106661d2814102520ca414681b50352067c3ab83290e4d05060a083a5039105060a08199065207041d2821b038e06ac1e38480838f1f5404b8062835712ac214419987c20e9410d8329012e08c4113414186520b840e3412980723912085c3a70142046a043c29d074608cc70540658122031411c823705b6042c043865b080206ac0a085610aba15c43168255096a0fdc0328acb02aa193a043c091018a08dc11c82db02160b4c04380c5046e017c246841503320d84094839a891b03140ba8037022e3d54816410b8122175c3a187d521e63eac1228001001200143d08e2b1736042c0cc836708e9122e6298c6106d631ba242c7d500ed120e6728ced06d6336a240c4811a6a34ac1c58d428903) (q (ReplayFast.packedGroup 6 0xac19a80530206042477382c501de005a029c009009a014a01bc02b061e023416280a3010e0c3c01b40a3811a0b14015830f0107020c585408d861e00ac19a832901721e94039402b836200aa041cc8f071e31b2015c0911dce02dc1948335061e0b141ac82ad1c5e00ac0fc8063011a020c2b4856d014638e4744903881470c3c04883291c5e02dc162802b03f208bc0c7806b002f09c419480b3061e005c20f81ed01460e6443f40b7812e02dc0488438816f02dc08382dc816f0ca405b846706d212ba083c09706a600ac1274103831e01ac21e402b866a00aa029c053037201ca076c4c701d903ee49d89db0e322762078c2110d060a22076c335001610e4073c315066a0efa049c0930015038e1db80b280a301440764031867200c206cc28d02de05fa06bc4cd0015034e878832b1bbd017e06983171532157411c823705aa017c0c98b9b1c55034e00484cd09463e240a340cf928225344158966819b0c3455c80d680e3265c0698970802f005c012403982fe0f2401c81b480a7014c03840bd88c2104405e80d9019a02f420b842d10e2033c5c081250ed503360018eb5029e033401d80bd082e10b443088210da60a940bb888c819b02f423084110199036601d80cd861e115c06640bd817a033e785814e817b01ec2118461082209fc18180e304ae110c01d80d9132e0c3487d86d11b6e12a40598317017a0d9c1818443007609fc87d86d10d8236dc186825703a22ae41688a21088e1e7407380cb019e271c19180f1027e026430e89e904ee03f2078c76d14d5039e0f5818902be085c4f440e380f6108c181827f12be03644cb830d21f61b4c34782b301f60cf405984371572288206cc07b08461044230800312be0c0c06c80e300760df471f831513d2050451040e38a16072c03d827f0846207427982d11d661b4436986d514421a3c3b0868b0cc60c5421b82b3217a373c08080b3020a02c42fc85db0bb2184421f8409052a18e41ec84870d6d03661958317061e28841548342819b105c0a7842d0bba08943b586db01b2033444640d9829e11ac0c3887e819b0c640a74073820601cc2204017802e2f9a05ec367062e0b2a05cc29b18e2318c1c68b028137055c7a0408b9f46051a039c10306aa10c2032c155067d01860048c31185e0dac6164057867205b2029c13b06d60e4c57e40278012009a026c009041e0d92024c00905b63fd2021c5fd15f1007e00f912d0d4e0122020cbcb0346310200ec0f5075a007201ec30f007500766328045003a00f4865803d18fe0ee43368e4118ae3d64609403d807a0104582838d18e500f601e8c64808331fc1628c96807b00f41a781b9074601041628b6f072e0b146d24041837200f41ef8420807b2a0c01e8c56807f002421c403d946a0d9c01e8175000e001471b871f0aba0d7c23a83e4807b114c32d4037866a0ca43d2402b8776155a013c359033d0056083813d07260e34698400b801600241708072801b0b4416789da8017002c004800d0b5e122a006c06300170024240800d001633b45d98d731f2a009a005c00900160b7402b81c0801b0054004800d090216d43ea902c802b0024006801506fe1202006c063001a00242d785ab090617dc6b2836b1a8d003600680091a6a33b401580370b5e354c8928c0e806f018c015c009002a12041bf800919da35cc2da80278bea35da00ac0cb004d0036004800d0f22003400a839100563b94666402b8196003435480278012046a00ac00d1dca32e2006c009090200340138cb8801b0034004848106d6009c65f400d801212040138cc0801733ec1c88cda8013003401b82df00120054354800b02720eac3ea83392059005600a82df00121f8c85680f0804f16c4031401585be005402b803704a90056004811305be0054013802b01ce010403185b1019a0b7c00680e7001208c4030807f0112018c2b38345066a00041e68113062a00f40c8834d00a500f603185b10aba084c1e7402b85be1f5403182df0409009e00a800d079a002402687d51e423bdc2b081bb030e18b200ac0090226009c0eb8014804f175c0068451006e03d406c8b8b1776353404d83eb004e160489980b8802b175c004811305be038c02080630b62010c0a54009806e0b7c08b80150012019401582c5007a09d42f8803e807b0b7c00a8009006e045c032802b007a018c3ea82c507a100ae115802b00ae072201ec037022e0194004803d01890196006803705be002c09c89f10ace1df4075403d801204340064009802a00242c78593205a0b140734009802a00dc08b800d05be10041b180070012001474b80bd01d6022c51a8065007a018a05ec77d207a159c05e82c500c6039e0f780e303e102f68868dcb205901960df8015001a0c5416f806503220bcc16b80572059022e18a83451d19005616f806b006e045c00a826b046d005600a8037022e0b7c5658f21017a0d8c88c8005022a022a05ec2df018a07ec06c82c50179003616f800d00d6039c3ea82df00c60032073c0e7058a04841198c7e82430b1461940e784b630f2020ccfd00823662006c12103b6003407382c5002a07ba073c12119f600340ed8121002a3832006c2df001a0d7c1e581db02420b7c006835f058a079c0f780e7017b02f45b48d4b071235aa073c2c505be00341af81db01ce01320f3c2c50242) (ReplayFast.packedGroup 6 0x9fc49984f302d200ec71f8940807b17743a583370b7e1bec1928b810ed61b6c13f85071ff20d3c18584f30076411c04b8145002a031201bc94d08c624b2013c00107b62e043b387690df61a54789892306a2118c057873b1235007e1d481b8803b03b4221894b13fa4044098801505e227f430a8015053631f42138c8280370004447894314d227aa00bc0010766220413d889a80270004077400b800210e406c4009811e021400c40058002111c19c819b00de0a6c018814d16c1000600280130002002c004809515fe17dc5834005800a007400585cb002e025400d8fa905d1006e004811d009a051a00bc00901ca056a009c00b0002025457c400f82aa0db2002c00900160c5c1b3847b074a007402f80170306015c08d801f0026081a000c01d00be002c00b800900ce046c00d80270086162c0008367062e0e9423d820704f2004a000c01d00860024033811b009603847a48005001e006c75180410b1604743fc85d70002002c00b80f5007600dc19580d3007a008402781550bbe15bc22784f504ae09940ae810e809f010c004806702363a8c00e804b01c23d2408e803701a600f4010800b0656005c01d80270036017c63382b117e63094009807f02ca038a01bc01d00860024033811b00960014751858b08e200da025c00900ce046c02f811d014203cc00e80270086162c025856f0ace0922025c043003a162c2ef4043951e009e0048067023a0074005802700860c5c06980ba8087002408e800b02fe0a3415384770b260c72013c01b002e00ec013822d0469009e00b803b003a0024033811d0236028402f805d0036002c07a80d3075a08b4020803d080a00841328be9034230fa00dc00900ce047408d80a1003a017c00580170036007c18b8193043e019c00e8009023a007c069800b062e046c050805f0036009c0f290a9028d009e02f80172146064a00fc00902360474050805f00360a8c00f83a505c643c409582ab0519007e004811b00be016400580170096009c827401d803a007c02185fd18fd010e004801d18dd007e619801d8012085400583ad0082007400f8093186d00f60208c2d0bee316200fc5fd07a5007600583c5075a010400e804316090076004800b078a046c08e80a100be017400f83ad00820ee400e803d0bfa30b201ec00902360474050805f00ba03d42fe85810d12306200ec00900160f1408e811b07720eb401e80f50039007e00583ad008200241e2811d02360ee401e80f500c2007c00ecc571846319400e8021009e2f4486582a30cd601dc5f8401f8082002c07a83e3189e011400f8c0a80c32c141f18afa80bf0024030805f055a023408d8ee703e6037c06d8181024d017e00580950012047402f81ff028901860308a4300c20a1c17981d309de0c9407e40618012002c0178167002e018420e8ee71e82026c0ca80db0e8a1df415d86250102157c30d908302390186004800b005e0df45cd816705e6074c00b841d1dce1dbc74981e10329017e00480370016059c10787968083010402b800915fd0106030800b002e0024033804101060cac08e80730112017c0a3408980160c5c116800900ce047408d8c1f0b52080c02c80af01960114005801701ea339c865807f0cda19ac14f86af1cee065451b837106de047c28e865907ae08f404f870f0816178412e407380e600245f5408380e600245f580410012019c030800b0106022418a87d902390226005801700120df4017819281070024095829f19ce0024660807f808a002c07a80828083005c01d807300122fac033800902360474151804080e70024039807f03423102041cf8f1de101ce0048ce700e601fe00b803a80e700240398c6e80ef39dc35785a9012101ce0ce806100122f2c005804501ea432c3368e41001600241498c0f040239d42c485871b060ee469e40618012317a02bc09500150136069817e804f164c238400b809a023400582ad00fe02240308027001205b403b84970ada13d403982f90152015a039c00900160134046806100ee159c0b682ad004e0752026c04d001201cc03080091eda046a030c0a50106018c3ea806b009a002403085fd0145029604180630faa013400480c318e5028e1a58c74812717dc6484083809a00240fc4057814a0462026c04d0012086a026c04d0126002404140278016005c1b3802701ad0136005800900ae002422d804c812700241078e04811b02540464091843a05941b8408d811616fc190408b8206323a043c155069100ce019906e810704b411d820d025d01c61e581f9058a081202ec26b2181014e09880d48093055487a40398a3e034415a8e590d3e137480240378792073a01ac1bd00e100ae321802982aa00240f18438802f00540048091002e0a34014800b074e05fc878809320c6012418d40298012039a00bc01500120b8400b8015001600a416980090122042c08d879b006a00e402e8b9701e500a600a80910012002c08d83a700b2005c0b983f6802f002400a800b074e024408d8ea30fb1005600b830f066a0ca40298015006e01ac0c7866914da105200ac017061e00a4162802b03660cd4041818f0372109c00a817d0c6203fa041c017061e00a4162802b0115014e00b81ad075d00a6014802b061e020c18781028053005c1878fa2802f00dc18780630b6206e4014818f00d6))) (q (q (ReplayFast.packedGroup 6 0x416a01ac443001a019c0f48773013e1b446db8035031227a2021cf0b00ce010c6db86d109be3c2c03380430d361d844fd85dd0a0e18f430782d51e4d019e18683111369010e18f81e900263c2c25480970132178402181eb00ce0c5c14d80c31741019e0af862b063e095c033807309d602a40744043814a010c01a4067818600fc0334083853602dc6384063810600ec03182d106020c341418ad715520cb451181991441018e04682ef0676018a046c08113f5018e0f48083007607640c08091084a018c2d98ef7011a03340b08bf701460942066c08113d1023601d8e69012e058c0468bf68123004c0528ba8811b0fcc15d900c8107020c18683010a1602440158ab9019a412c510808d012d020e040801c80cf02dc1f3404f8602013a00cc68f00cd002e2068447062a002c1bb83e901a20062021c02b0606020a003c043000d00f601e8006806f00dc0034027804e001a028cdc5000d001600280068003000402840398072001a06bc1a7000d00d601a800681a703ec0034033800200ca068c1550355027604e80068193376400340c5873a001a061c155031502f600083da8023004400340bb80020fb205cc15501f902de1ca800680df01bc00340b5857a001a059c15502f502c60008122815707dc00340a982aa1e9a053c001219102963d68006814700043eb40a18002098a04fcb83000d025e00080b2812b19cc003409380020b62048c671000d023e000861681133b3c00340859e26001a041cfdf000d0206534800680ff0004139407b9bea001a03aca81000d01a60aa82f480cf0a84003406382aa396a02cc0b1000d015e0aa84b0809f36ec003404b81a2001a024c0b5000d011e2168006808b03dc003403180d2001a016c105000d00ae13f80068043108c003401f84fa001a00bc0010179001e7858001000e01ec44c83d50a0e005c0fa851d003e00ec01580210006216c0e580590d6e226c21f815500020c540e984f5064a3d0404d877d015242440c38a9c8057000403d80070a0e177437c875f10261e2c057806d10b50086000800710d6073444c801703ea01ec28383d50286226c519800100f6001c6db885b0c8a09a40b5401f8002001c44c801703ea147403d850707aa053c00a817910b6072c182878b0f6a10ec3af834f11361adc21f815308f9005e000807b000e141c44c83d5029e005c42d878b0f6a1d7c3228001069e072c03d83d5000e04c4027889b026e115442586b70f3614844354017800201ec00385070bba2264519889b0c2a18f43b386fb102602bc03640078002001c033805700760b4403d830317021da43b586950db6005c4478b8d10b2000c8328868802f000403d800717021da434a801f04f6015c01d8327002e2e340c388570006012a00bc187002d001e0008021000e0cac03d85dd170236f41f74021800209ec003832b00ce008403185ad0b56088c024887880430004003832b0536118403a800108c200fc6c2401f8002015c01d82d100f6099c19840079866001c00f8c7d0bf631fa00fcfbb000e00c402b801f053617d4010802b0c863202015c155062a0b2c0158d9a804300ec1688021005a08246cd82190b22172c1f4402d9902172c77b86470482177c395835b051e1062010cd271a42190c3958428803f31f4003c5bf003e0084000803105c23b3403f801f045a162c02b803b000e07d4031845105a2013420c844902620ba45ca85cf0492011466d802d18110116000827b00ce071c528887880430004033805700760b44307863b0ea60b543b08046803f01fc018805700760b4469382e11566018c228801f1d9a0f0c68b8d0f04962cd40cb802108d201148658d230cda16140e2407f82aa0fec000803100c6114403d801f1d9a0f0c2ee8d6316c635140228021195616240fe8356806305542b3855d006218a4053831f0b6e1f0a018c00100ce01ec44681c3041602bc042400782aa015c22380070016189c256400b80020dd42d780310015001e53f80070002019c02b803b05a2011c3b386fb00f6141c2ee805d111a0c4c1a7804f057e0a4c623400780ae017401d82d1013218ac075831f0eda17443bf840d07ba17ac00380ab00fe06bc000807b003e1bac0ac407f857209b2033c00100ae00ec03d881b1701016e217813e80af000403d80810a12072c03f8e3f002a016c18383090f82411c2bf81f5111a015c02383d500ce14740a8835d0ebe1adc21f847c80b7000403f80830f3607d40768057800201fc71f807b01020c04447805b034a04c402b4083800201fc3cd81f50c423b9c0af82cd00f6020428485dd170218d41de875f04f61b0415782811e3e03b44404081800201fc71f814910b20c0c041407f800201fc0a4807b0112215439d8080811b183c2194089800201ec03f8b810ed61b6c18c846b02ee0216000873b10f1020e000807b17021dac36d807f029205a439d88568103215c11f886080ff00040a48001015e01ec2ee820b0e5a218203ec31700ef055414d818b0732323c03ac2c518e101ce18b818d1e01019e0aa829b0316106c0884061865603c202fc3150201017619c807c80b30c141ff400d801a01d202bc01505e1007676f801c809f0ce4094404d862a11e2025c0010191010e4a687070dee00dc020c73706a100f600080bd006e2e043b586db008200f43b340418606) (ReplayFast.packedGroup 5 0x74c75989fd0336002c00c818100c90066000819b1d6602044fe898700160c9419581d30032190c00e82fb068e1f542d6902c803b00044c3832503a6007200cc0010102261c19281d30032007678f80b105fd0066000819b1d6602044fe89870016025c0ec82850762034a005c3250656074c18a844700ba03ac05980b9154e0a1c00c802106ba0d6c00e800a8043111c23e8291057d00760e980eb06560d741ad8093089a0fe200cc1d3064a0c5405c8e6b0eda094a009ca6d03b9003607c801e800f0b4406486d50cc61a2c36b86f5053601bc06b8005004618e4244809680030084177801d0072000401f802e8003007401c8019001a000401485e513660c8c00340018002007401c80191d6627f4195802103d20034025802500262e7a012c6431d4e0094323832b00b6090403082110c3201340db84f1051d00a600081d903d200340258ba50026028439d40218002007401c8019001a008401a8c7b1d6600a44fe403583d200d419d8012806b00340258ba8803b0004006804b0a42013c00e402f801a00840f48083021202aa00ec03b003a0066000800d0092027401785f1011201ec33d82e5003100be000800d0096148404a8ea905ca1c3c3518074800f07a402a4001801a01440178323006a00040f4803b1dbe007400385e100ab090403f873a805f00d401d8001006a00bc02a800d0bca3b7c003801c80ab22ec76f892c806b07a400680550026012c01080350536018c045403583d2003402a8013006a012c18b806d05de2ee2036c03900aa0004006892d047e252a02acc0d0072003401a80010a42252c00385e1013224ec733869b0dee010201ac097033600340b180350042015201ac00d02c6012c0cd81e917ee02ec5d4400188860004071806702c601b4039803500ab003402581e900aa02ec031407380420032036c00101c600340338163088607a40c98bf700420152033c4430075018e5cf82c5173901565f682c517d5010e0e88b7c805f01440064001888600ec00680211e16095c0f48039000200bc1df80ab064601da000c00d009600045d482c5173d000606a800d03d2004c053832300da000403e82a3064607440608241051d00e6006804b0a422a2a003c00d009614840038ea8806b003473483f3010e038c30e85e10071007e14d8c8f053631f41628082802f0a145be831f0c56090c0c282c2801b018c0068f0b129a0c34062400d888600ec006807906463adc12081e90e763f4c05f807f018e42a41108055046d0036785844303d2019c021800d006a02944da89db003e05840c4869b0d3e1a743b0874b0d8a005c4fd85dd149a141c303863d05ce)) (q (ReplayFast.packedGroup 4 0x28cc001c00100060774004800100060774003891d04de185428181d103521d9438b800f059200341429027002637ac00b80e28027000c00782690019003e000800303ba185413781a90eca198c003891d0a06066c0b890170536187402980010c2a09bc0d487670df61d9438b8987008e095c2818deb08ba038c26e843f062e0fc42018057015e0ddc05981df008638a2006c00105a21d72004c2d1001d000e003800300120b440078961001a2e02007c2ed001b1dac36d80c88013001c001819b129e252c2ee861503521d9c37d8009075e033c02080368013252c047873b0079001e00682d101921b4c3478a9f026604d4098800700260cac00682d101921b4c34780850daa198c3b086d10602142c15986411e7e10dc02c860f012e10642048009006200b40ce8045003231f41da800e80331c6c2f6862f20a603741b786ed103a1962004c00d05a20324369868f000e004c195850b0ec23cfc3078419086e025c02f844b09de0acc05783010c821b54331868b052a057c00c85f9016a032c056800905d5006631c84890741004e00682d101921b4c3478a9f0262003416880c90da61a3c015842b03b20ebc28582b3003602bc184839e800f0004006802b05a210ac05b801f000e01ac0c78012801b00040408987001a00040408987064a) (ReplayFast.packedGroup 3 0x1000630ca000c00700220002001c015000d00060018f0b0002001446784430179001600180671e16000401380011242000400481dd1f9a40443b581310db60012004c0ed000d001632f83af0009001e001803a800b0004040897e80073c2c003800303a6061c0588b7c8007000c0038315033600141928f4100d21df4848809a800b001c00180050336002a002c007064a066c03780c3000a002414d80b716c22d541628b6a80130c940618033101201c43ad82c714d900160028002800f0004006800700122472006c001000e0b4406486d30ec200245c089208013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25584 : (runProg 6 (evenMask 217) (s25584,get4 s25584 0) p25584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h56 h60 h62 h64 h80 h84 h86 h88 h90 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u82 := (R u90 (R u86 (R u84 Z920 84) 86) 90)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u93 (R u90 (R u86 Z1531 86) 90) 93)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s25584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4527,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1995,Z7372,Z1995,Z1995⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z174,Z4819,Z174,Z174⟩,⟨Z1254,(R (R Z6326 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2187,(R (R (R Z7470 u16 16) u44 44) u80 80),Z2187,Z2187⟩,Z3412⟩,⟨⟨Z363,Z5005,Z363,Z363⟩,⟨(R u29 Z1503 29),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R Z7674 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3677⟩,⟨⟨Z550,Z5252,Z550,Z550⟩,⟨Z1815,(R (R Z6940 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z7804,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4592 u102 102) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z968 84),(R (R Z5789 u102 102) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2039,(R (R (R Z7416 u16 16) u44 44) u80 80),Z2039,Z2039⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z221 65),(R Z4859 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z6426,Z1362,Z1362⟩,⟨Z2223,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2223,Z2223⟩,Z3465⟩,⟨⟨(R u1 Z408 1),(R Z5064 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1593 93),(R Z6817 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),(R Z7714 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3721⟩,⟨⟨Z573,Z5298,Z573,Z573⟩,⟨Z1846,(R (R Z7076 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2587 49),(R (R Z7832 u44 44) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4091 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4675,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z6106,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R u45 Z2084 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z284,Z4911,Z284,Z284⟩,⟨Z1408,Z6570,Z1408,Z1408⟩,⟨Z2277,(R Z7605 u44 44),Z2277,Z2277⟩,Z3572⟩,⟨⟨Z489,(R Z5130 u103 103),Z489,Z489⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6845,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,(R Z7747 u64 64),Z2469,Z2469⟩,Z3767⟩,⟨⟨(R Z614 u80 80),Z5544,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1862,(R Z7169 u64 64),Z1862,Z1862⟩,(R u60 (R u56 Z2633 56) 60),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4760 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z6206 u44 44),Z1167,Z1167⟩,⟨Z2165,(R (R (R Z7454 u16 16) u44 44) u80 80),Z2165,Z2165⟩,Z3328⟩,⟨⟨Z332,Z4969,Z332,Z332⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6735,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2313 109),(R (R Z7651 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3633⟩,⟨⟨Z518,(R Z5158 u102 102),Z518,Z518⟩,⟨(R Z1760 u102 102),(R Z6863 u44 44),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2508 113),(R Z7776 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3874⟩,⟨⟨(R Z719 u80 80),Z5658,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1931,Z7267,Z1931,Z1931⟩,Z2787,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2000,(R (R (R (R Z7399 u16 16) u80 80) u82 82) u88 88),Z2000,Z2000⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z179 84),Z4839,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z6341 u16 16) u80 80),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2209,(R (R Z7474 u16 16) u80 80),Z2209,Z2209⟩,Z3424⟩,⟨⟨Z372,Z5016,Z372,Z372⟩,⟨(R u29 Z1554 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R (R Z7684 u64 64) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3683⟩,⟨⟨Z556,(R Z5260 u103 103),Z556,Z556⟩,⟨Z1821,Z6987,Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z7809,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4031⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4599 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z5797 u102 102),Z988,Z988⟩,⟨(R u56 Z2044 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4868 u102 102) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R Z6462 u88 88),Z1370,Z1370⟩,⟨Z2232,(R Z7536 u82 82),Z2232,Z2232⟩,Z3493⟩,⟨⟨(R u65 Z441 65),Z5068,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1627 u16 16),(R (R Z6822 u44 44) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7733,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3738⟩,⟨⟨Z593,(R Z5524 u103 103),Z593,Z593⟩,⟨Z1850,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z7845 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z6122 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z295 u102 102),Z4916,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1413,(R Z6602 u44 44),Z1413,Z1413⟩,⟨Z2286,Z7610,Z2286,Z2286⟩,Z3589⟩,⟨⟨Z496,Z5138,Z496,Z496⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6849 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,(R (R Z7753 u44 44) u64 64),Z2478,Z2478⟩,Z3827⟩,⟨⟨Z618,(R Z5552 u102 102),Z618,Z618⟩,⟨Z1866,(R (R Z7193 u16 16) u80 80),Z1866,Z1866⟩,(R (R Z2675 u120 120) u124 124),Z4164⟩⟩,⟨⟨⟨Z146,Z4772,Z146,Z146⟩,⟨Z1186,(R Z6246 u88 88),Z1186,Z1186⟩,⟨Z2172,(R (R Z7458 u16 16) u80 80),Z2172,Z2172⟩,Z3339⟩,⟨⟨Z347,Z4973,Z347,Z347⟩,⟨(R u29 Z1470 29),Z6751,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z7656 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3641⟩,⟨⟨Z529,(R Z5167 u103 103),Z529,Z529⟩,⟨Z1765,Z6869,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3878⟩,⟨⟨Z724,(R (R Z5672 u102 102) u103 103),Z724,Z724⟩,⟨Z1942,(R (R Z7298 u16 16) u80 80),Z1942,Z1942⟩,(R u127 Z2831 127),Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4559 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5754 u102 102),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2030,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u82 82),Z2030,Z2030⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u84 Z184 84),Z4843,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u90 Z1343 90),(R Z6362 u82 82),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2213 u44 44),(R (R Z7479 u16 16) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3454⟩,⟨⟨Z383,(R Z5024 u102 102),Z383,Z383⟩,⟨(R u29 Z1567 29),(R (R Z6799 u44 44) u82 82),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z7692,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3706⟩,⟨⟨Z560,(R Z5268 u102 102),Z560,Z560⟩,⟨Z1828,Z7064,Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R Z7818 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4623 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R Z5982 u88 88),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u56 Z2049 56),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u60 Z3056 60)⟩,⟨⟨Z249,(R Z4878 u103 103),Z249,Z249⟩,⟨Z1384,Z6498,Z1384,Z1384⟩,⟨Z2238,(R Z7570 u88 88),Z2238,Z2238⟩,Z3500⟩,⟨⟨Z459,(R Z5106 u102 102),Z459,Z459⟩,⟨(R (R Z1631 u16 16) u64 64),Z6830,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7739,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3758⟩,⟨⟨Z600,Z5532,Z600,Z600⟩,⟨Z1854,Z7120,Z1854,Z1854⟩,(R u113 Z2605 113),Z4136⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u86 Z1145 86) u88 88) u94 94),Z6138,(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R (R u86 Z1145 86) u88 88) u94 94)⟩,⟨Z2136,(R (R Z7445 u16 16) u80 80),Z2136,Z2136⟩,(R u127 Z3300 127)⟩,⟨⟨Z309,Z4927,Z309,Z309⟩,⟨(R u60 Z1432 60),(R Z6630 u44 44),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2294 u124 124),(R Z7629 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3614⟩,⟨⟨Z500,Z5142,Z500,Z500⟩,⟨Z1723,(R Z6855 u64 64),Z1723,Z1723⟩,⟨(R Z2485 u80 80),(R Z7765 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3854⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5560 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1870,(R (R Z7197 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2719 113),Z4172⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4776 u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z6298 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2177,(R (R Z7462 u16 16) u80 80),Z2177,Z2177⟩,Z3370⟩,⟨⟨(R Z351 u103 103),(R Z4993 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1477 29),Z6760,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z7662 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3651⟩,⟨⟨Z541,(R Z5226 u102 102),Z541,Z541⟩,⟨Z1789,Z6878,Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z7793 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3976⟩,⟨⟨(R Z748 u16 16),Z5693,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1948,(R (R Z7302 u16 16) u80 80),Z1948,Z1948⟩,(R u56 Z2844 56),(R Z4483 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R Z5762 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2034,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2034,Z2034⟩,(R u90 Z2992 90)⟩,⟨⟨Z189,(R Z4851 u103 103),Z189,Z189⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z6402 u88 88),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2218,(R (R Z7484 u16 16) u80 80),Z2218,Z2218⟩,Z3460⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5042,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6805 u64 64) u82 82),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2384 45),(R Z7704 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3715⟩,⟨⟨Z564,(R Z5278 u102 102),Z564,Z564⟩,⟨Z1837,(R (R Z7072 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z7826 u44 44) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4632 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1041 u82 82) 84) u88 88),(R Z6002 u44 44),(R (R u84 (R Z1041 u82 82) 84) u88 88),(R (R u84 (R Z1041 u82 82) 84) u88 88)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z270 u22 22),Z4904,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1395,Z6538,Z1395,Z1395⟩,⟨Z2269,(R Z7590 u44 44),Z2269,Z2269⟩,Z3536⟩,⟨⟨(R Z483 u26 26),Z5110,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6839,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7743,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3762⟩,⟨⟨Z607,Z5536,Z607,Z607⟩,⟨Z1858,(R (R Z7157 u44 44) u64 64),Z1858,Z1858⟩,(R u113 Z2615 113),Z4148⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z6174 u16 16) u80 80),Z1151,Z1151⟩,⟨(R Z2157 u44 44),(R (R Z7449 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3319⟩,⟨⟨Z321,Z4931,Z321,Z321⟩,⟨Z1445,(R (R Z6716 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z7644 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3618⟩,⟨⟨(R u90 Z504 90),Z5150,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1737,Z6859,Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z7772,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3864⟩,⟨⟨Z671,(R Z5654 u102 102),Z671,Z671⟩,⟨Z1894,Z7219,Z1894,Z1894⟩,(R u62 (R u56 Z2736 56) 62),(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4814,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1209,(R (R Z6317 u16 16) u80 80),Z1209,Z1209⟩,⟨Z2183,(R (R Z7466 u16 16) u80 80),Z2183,Z2183⟩,Z3392⟩,⟨⟨Z356,Z4997,Z356,Z356⟩,⟨(R u93 Z1491 93),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z7666 u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3671⟩,⟨⟨Z545,Z5230,Z545,Z545⟩,⟨Z1811,(R (R Z6936 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R Z7800 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4007⟩,⟨⟨(R Z772 u80 80),Z5712,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1987,Z7324,Z1987,Z1987⟩,(R u56 Z2852 56),Z4516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1996,Z7374,Z1996,Z1996⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u84 Z175 84),Z4820,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1278 u26 26),(R (R Z6330 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2188,(R (R (R Z7471 u16 16) u44 44) u80 80),Z2188,Z2188⟩,Z3417⟩,⟨⟨Z365,Z5006,Z365,Z365⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7677 u64 64) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3679⟩,⟨⟨Z551,Z5253,Z551,Z551⟩,⟨(R Z1817 u103 103),(R (R Z6944 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z7805,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4595 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z969 84),(R (R Z5790 u102 102) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u56 Z2040 56),(R (R Z7418 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z226 65),(R Z4860 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1363,Z6434,Z1363,Z1363⟩,⟨Z2224,(R (R Z7524 u44 44) u82 82),Z2224,Z2224⟩,Z3467⟩,⟨⟨(R u1 Z415 1),(R Z5065 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6819 u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2409 109),(R Z7715 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3733⟩,⟨⟨Z579,Z5521,Z579,Z579⟩,⟨Z1847,(R (R Z7077 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z7833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R Z6110 u16 16) u80 80),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u45 Z2096 45),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u86 Z285 86),(R Z4912 u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1409,(R Z6574 u44 44),Z1409,Z1409⟩,⟨Z2279,Z7607,Z2279,Z2279⟩,Z3574⟩,⟨⟨(R u90 Z491 90),Z5131,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6846,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,(R Z7748 u44 44),Z2472,Z2472⟩,Z3773⟩,⟨⟨Z615,Z5545,Z615,Z615⟩,⟨Z1863,Z7180,Z1863,Z1863⟩,(R u60 (R u56 Z2645 56) 60),(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,Z6210,Z1169,Z1169⟩,⟨Z2166,(R (R Z7455 u16 16) u80 80),Z2166,Z2166⟩,Z3333⟩,⟨⟨Z334,(R Z4970 u102 102),Z334,Z334⟩,⟨(R u84 Z1456 84),(R Z6741 u44 44),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2314 109),(R Z7652 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3635⟩,⟨⟨Z519,(R Z5159 u102 102),Z519,Z519⟩,⟨(R Z1761 u102 102),(R Z6864 u44 44),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2509 113),(R Z7777 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3875⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5663 u102 102),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1936,Z7270,Z1936,Z1936⟩,(R u56 Z2790 56),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4555 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5733,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2001,(R (R (R Z7401 u16 16) u80 80) u82 82),Z2001,Z2001⟩,(R u113 Z2933 113)⟩,⟨⟨Z180,(R Z4840 u102 102),Z180,Z180⟩,⟨(R u93 Z1292 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2210 u44 44),(R (R Z7475 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3434⟩,⟨⟨(R Z377 u16 16),(R (R Z5021 u102 102) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7688,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3684⟩,⟨⟨Z557,Z5261,Z557,Z557⟩,⟨Z1822,(R Z7026 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2549 113),(R Z7811 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4602 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),(R Z5802 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2045,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2045,Z2045⟩,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z239 65),(R Z4869 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,(R (R Z6466 u44 44) u88 88),Z1380,Z1380⟩,⟨Z2235,(R (R Z7547 u44 44) u82 82),Z2235,Z2235⟩,Z3495⟩,⟨⟨(R u65 Z446 65),Z5103,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1628 u64 64),(R Z6823 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2421 109),(R Z7734 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3739⟩,⟨⟨Z594,Z5525,Z594,Z594⟩,⟨Z1851,(R Z7091 u82 82),Z1851,Z1851⟩,(R u113 Z2602 113),Z4104⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4740,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),Z6126,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2116 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z300,Z4923,Z300,Z300⟩,⟨Z1419,Z6606,Z1419,Z1419⟩,⟨(R Z2291 u124 124),(R Z7611 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3591⟩,⟨⟨(R u90 Z497 90),(R Z5139 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6850,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2482,Z7754,Z2482,Z2482⟩,Z3829⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5553 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1867,(R (R Z7194 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2708 113),Z4167⟩⟩,⟨⟨⟨Z150,Z4773,Z150,Z150⟩,⟨Z1193,Z6270,Z1193,Z1193⟩,⟨Z2174,(R (R Z7459 u16 16) u80 80),Z2174,Z2174⟩,Z3351⟩,⟨⟨(R Z348 u103 103),Z4974,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1471 29),Z6755,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3642⟩,⟨⟨Z531,Z5223,Z531,Z531⟩,⟨Z1770,(R Z6873 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z7782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3879⟩,⟨⟨(R Z745 u16 16),(R Z5673 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1943,(R (R Z7299 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2836 u103 103) u120 120),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4560 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z5755 u102 102),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2031,(R (R (R Z7406 u16 16) u80 80) u82 82),Z2031,Z2031⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z185,Z4844,Z185,Z185⟩,⟨(R u90 Z1349 90),(R Z6366 u82 82),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2214 u44 44),(R (R Z7480 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3455⟩,⟨⟨Z386,(R Z5029 u103 103),Z386,Z386⟩,⟨(R u93 Z1580 93),(R Z6801 u82 82),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z7696 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3707⟩,⟨⟨Z561,Z5271,Z561,Z561⟩,⟨Z1830,(R (R Z7069 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z7820 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4627 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 (R Z1036 u82 82) 84) u88 88),Z5990,(R (R u84 (R Z1036 u82 82) 84) u88 88),(R (R u84 (R Z1036 u82 82) 84) u88 88)⟩,⟨(R u56 Z2050 56),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u60 Z3061 60)⟩,⟨⟨Z258,Z4883,Z258,Z258⟩,⟨Z1385,(R Z6506 u44 44),Z1385,Z1385⟩,⟨Z2239,(R (R Z7577 u64 64) u88 88),Z2239,Z2239⟩,Z3505⟩,⟨⟨Z460,(R Z5107 u103 103),Z460,Z460⟩,⟨(R (R Z1632 u16 16) u64 64),Z6831,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7740 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3759⟩,⟨⟨Z601,(R Z5533 u102 102),Z601,Z601⟩,⟨Z1855,(R Z7145 u44 44),Z1855,Z1855⟩,(R u113 Z2612 113),Z4143⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u86 (R Z1146 u82 82) 86) u94 94),(R Z6142 u44 44),(R (R u86 (R Z1146 u82 82) 86) u94 94),(R (R u86 (R Z1146 u82 82) 86) u94 94)⟩,⟨Z2144,(R (R (R Z7446 u16 16) u44 44) u80 80),Z2144,Z2144⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z310,(R Z4928 u102 102),Z310,Z310⟩,⟨(R u90 Z1440 90),(R Z6638 u44 44),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2297 45),(R Z7635 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3615⟩,⟨⟨(R u90 Z501 90),Z5143,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1734,(R Z6856 u44 44),Z1734,Z1734⟩,⟨(R Z2486 u80 80),(R Z7769 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3859⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5566,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1871,(R (R Z7198 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2726 113),Z4211⟩⟩,⟨⟨⟨Z163,Z4777,Z163,Z163⟩,⟨(R Z1198 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,(R (R Z7463 u16 16) u80 80),Z2178,Z2178⟩,Z3375⟩,⟨⟨(R Z352 u103 103),(R Z4994 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6774,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),(R Z7663 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3652⟩,⟨⟨Z542,(R Z5227 u103 103),Z542,Z542⟩,⟨Z1791,(R Z6880 u64 64),Z1791,Z1791⟩,⟨(R u113 Z2517 113),(R Z7797 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3980⟩,⟨⟨Z767,(R Z5708 u102 102),Z767,Z767⟩,⟨Z1982,(R (R Z7303 u16 16) u80 80),Z1982,Z1982⟩,(R u56 Z2846 56),Z4487⟩⟩⟩,⟨⟨⟨⟨Z35,Z4572,Z35,Z35⟩,⟨(R Z959 u20 20),(R Z5763 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u56 Z2036 56),(R (R Z7413 u16 16) u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),Z4852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 (R Z1358 u82 82) 90) u94 94),Z6410,(R (R u90 (R Z1358 u82 82) 90) u94 94),(R (R u90 (R Z1358 u82 82) 90) u94 94)⟩,⟨Z2219,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2219,Z2219⟩,Z3462⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5059,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1590 93),Z6810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z7707,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3716⟩,⟨⟨Z565,(R Z5279 u102 102),Z565,Z565⟩,⟨(R Z1839 u44 44),(R (R Z7073 u16 16) u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2578 49),(R (R Z7829 u44 44) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4084⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4651,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1042,Z6014,Z1042,Z1042⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z275,Z4907,Z275,Z275⟩,⟨Z1396,(R Z6542 u44 44),Z1396,Z1396⟩,⟨Z2270,(R Z7596 u64 64),Z2270,Z2270⟩,Z3540⟩,⟨⟨(R Z484 u26 26),Z5127,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z6840,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7744,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3763⟩,⟨⟨Z611,Z5537,Z611,Z611⟩,⟨Z1859,(R Z7162 u64 64),Z1859,Z1859⟩,(R u113 Z2616 113),Z4151⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R Z6178 u82 82),Z1154,Z1154⟩,⟨(R Z2158 u44 44),(R (R Z7451 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3320⟩,⟨⟨Z328,Z4932,Z328,Z328⟩,⟨(R u84 Z1447 84),Z6731,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2305 45),(R (R Z7645 u44 44) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3619⟩,⟨⟨(R u90 Z505 90),Z5151,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1752,Z6860,Z1752,Z1752⟩,⟨(R u49 Z2505 49),Z7773,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3866⟩,⟨⟨(R Z694 u16 16),(R Z5655 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u109 Z1917 109),Z7249,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u62 (R u56 Z2745 56) 62),Z4227⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4815,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u56 Z1210 56),(R (R Z6318 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2184,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2184,Z2184⟩,Z3393⟩,⟨⟨Z357,Z5002,Z357,Z357⟩,⟨(R u93 Z1493 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z7667 u44 44) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3672⟩,⟨⟨Z546,Z5247,Z546,Z546⟩,⟨(R Z1812 u103 103),(R (R Z6937 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,(R Z7801 u44 44),Z2522,Z2522⟩,Z4008⟩,⟨⟨(R Z773 u80 80),(R (R Z5717 u102 102) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1989,(R Z7335 u88 88),Z1989,Z1989⟩,(R u56 Z2853 56),(R Z4517 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1998,(R Z7378 u44 44),Z1998,Z1998⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u84 Z177 84),Z4821,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z6334 u16 16) u80 80),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2189,(R (R (R Z7472 u16 16) u44 44) u80 80),Z2189,Z2189⟩,Z3420⟩,⟨⟨Z366,Z5007,Z366,Z366⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2336 45),(R Z7678 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3680⟩,⟨⟨Z554,Z5258,Z554,Z554⟩,⟨Z1818,Z6982,Z1818,Z1818⟩,⟨(R u49 Z2530 49),(R Z7807 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4596 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z970 84),(R (R Z5791 u102 102) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u56 Z2042 56),(R (R Z7419 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z227 65),Z4861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,(R Z6454 u88 88),Z1368,Z1368⟩,⟨Z2225,(R (R Z7530 u64 64) u82 82),Z2225,Z2225⟩,Z3488⟩,⟨⟨(R u1 Z420 1),Z5066,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6820 u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7716 u44 44),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3735⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5522,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1848,(R (R Z7078 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R Z7836 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4734,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z6114 u82 82),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z2107,(R (R Z7438 u16 16) u80 80),Z2107,Z2107⟩,(R u127 Z3243 127)⟩,⟨⟨(R u86 Z287 86),(R Z4913 u103 103),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1410,Z6578,Z1410,Z1410⟩,⟨Z2281,Z7608,Z2281,Z2281⟩,Z3575⟩,⟨⟨Z492,Z5132,Z492,Z492⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2473,(R Z7749 u44 44),Z2473,Z2473⟩,Z3823⟩,⟨⟨(R Z616 u80 80),Z5546,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1864,Z7183,Z1864,Z1864⟩,(R u84 Z2664 84),(R Z4160 u103 103)⟩⟩,⟨⟨⟨Z139,Z4763,Z139,Z139⟩,⟨Z1170,Z6218,Z1170,Z1170⟩,⟨Z2170,(R (R Z7456 u16 16) u80 80),Z2170,Z2170⟩,Z3335⟩,⟨⟨Z340,(R Z4971 u103 103),Z340,Z340⟩,⟨(R u29 Z1468 29),Z6745,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R (R Z7653 u44 44) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3637⟩,⟨⟨Z522,(R Z5160 u102 102),Z522,Z522⟩,⟨Z1762,(R Z6865 u44 44),Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R Z7778 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3876⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5664 u103 103),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1937,(R (R Z7277 u44 44) u64 64),Z1937,Z1937⟩,(R u56 Z2797 56),(R Z4387 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4556 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5738,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2002,(R (R (R Z7402 u16 16) u80 80) u82 82),Z2002,Z2002⟩,(R Z2942 u125 125)⟩,⟨⟨(R u84 Z181 84),(R Z4841 u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1293 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2211 u44 44),(R (R Z7477 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3451⟩,⟨⟨(R Z378 u16 16),(R Z5022 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1556 29),(R Z6793 u82 82),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z7689,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3686⟩,⟨⟨Z558,Z5262,Z558,Z558⟩,⟨Z1824,(R (R Z7053 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z7813,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4051⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4603 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),(R (R Z5970 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u56 Z2046 56),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z244,(R Z4870 u102 102),Z244,Z244⟩,⟨Z1382,(R Z6470 u88 88),Z1382,Z1382⟩,⟨Z2236,(R (R (R Z7551 u44 44) u64 64) u82 82),Z2236,Z2236⟩,Z3496⟩,⟨⟨(R u65 Z447 65),Z5104,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6828 u64 64) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7735,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3741⟩,⟨⟨Z595,Z5526,Z595,Z595⟩,⟨Z1852,(R Z7106 u64 64),Z1852,Z1852⟩,(R u113 Z2603 113),Z4123⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R u86 (R Z1142 u82 82) 86) u88 88) u94 94),Z6130,(R (R (R u86 (R Z1142 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1142 u82 82) 86) u88 88) u94 94)⟩,⟨(R u109 Z2122 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z303,Z4925,Z303,Z303⟩,⟨(R u60 Z1420 60),Z6609,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2292 u124 124),(R Z7612 u44 44),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3596⟩,⟨⟨Z498,(R Z5140 u103 103),Z498,Z498⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),(R Z7758 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3830⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5554 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1868,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1868,Z1868⟩,(R u113 Z2713 113),Z4168⟩⟩,⟨⟨⟨Z152,Z4774,Z152,Z152⟩,⟨(R Z1195 u88 88),Z6278,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2175,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2175,Z2175⟩,Z3352⟩,⟨⟨(R Z349 u103 103),Z4991,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1473 29),Z6756,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z7660 u44 44) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3644⟩,⟨⟨Z536,Z5224,Z536,Z536⟩,⟨Z1787,Z6875,Z1787,Z1787⟩,⟨(R u113 Z2514 113),(R Z7786 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3881⟩,⟨⟨(R Z746 u16 16),(R Z5674 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1945,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1945,Z1945⟩,(R u56 Z2841 56),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R Z5756 u102 102),Z936,Z936⟩,⟨Z2032,(R (R (R Z7409 u16 16) u80 80) u82 82),Z2032,Z2032⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u84 Z186 84),Z4849,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u90 (R Z1354 u82 82) 90) u94 94),(R (R Z6374 u44 44) u82 82),(R (R u90 (R Z1354 u82 82) 90) u94 94),(R (R u90 (R Z1354 u82 82) 90) u94 94)⟩,⟨Z2215,(R (R Z7481 u16 16) u80 80),Z2215,Z2215⟩,Z3456⟩,⟨⟨Z392,(R Z5030 u103 103),Z392,Z392⟩,⟨(R u93 Z1581 93),(R Z6802 u82 82),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z7697,Z2382,Z2382⟩,Z3708⟩,⟨⟨Z562,Z5272,Z562,Z562⟩,⟨Z1831,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z7821 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4073⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4628 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1037 u82 82) 84) u88 88),Z5994,(R (R u84 (R Z1037 u82 82) 84) u88 88),(R (R u84 (R Z1037 u82 82) 84) u88 88)⟩,⟨Z2074,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2074,Z2074⟩,(R u60 Z3067 60)⟩,⟨⟨Z262,Z4884,Z262,Z262⟩,⟨Z1389,Z6518,Z1389,Z1389⟩,⟨Z2240,Z7580,Z2240,Z2240⟩,Z3506⟩,⟨⟨Z470,Z5108,Z470,Z470⟩,⟨Z1639,(R Z6832 u44 44),Z1639,Z1639⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7741 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3760⟩,⟨⟨Z605,(R Z5534 u103 103),Z605,Z605⟩,⟨Z1856,Z7147,Z1856,Z1856⟩,(R u113 Z2613 113),Z4144⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4751,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u86 (R Z1147 u82 82) 86) u88 88) u94 94),Z6146,(R (R (R u86 (R Z1147 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1147 u82 82) 86) u88 88) u94 94)⟩,⟨Z2145,(R (R Z7447 u16 16) u80 80),Z2145,Z2145⟩,Z3317⟩,⟨⟨Z317,(R Z4929 u103 103),Z317,Z317⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6658,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2299 45),(R (R Z7642 u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3616⟩,⟨⟨(R u90 Z502 90),(R Z5148 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1735,Z6857,Z1735,Z1735⟩,⟨(R Z2487 u80 80),Z7770,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3860⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5572,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u45 Z1873 45),(R (R Z7200 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2731 u125 125),(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4778,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2179,(R (R Z7464 u16 16) u80 80),Z2179,Z2179⟩,Z3378⟩,⟨⟨Z353,Z4995,Z353,Z353⟩,⟨(R u93 Z1489 93),(R (R (R Z6779 u16 16) u80 80) u82 82),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7664 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3656⟩,⟨⟨Z543,Z5228,Z543,Z543⟩,⟨Z1799,(R (R Z6886 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2518 113),(R Z7798 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3983⟩,⟨⟨Z768,(R Z5709 u103 103),Z768,Z768⟩,⟨Z1983,(R (R Z7305 u16 16) u80 80),Z1983,Z1983⟩,(R u56 Z2847 56),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4589 u102 102) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z5769,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2037,(R (R Z7414 u16 16) u80 80),Z2037,Z2037⟩,Z2999⟩,⟨⟨(R u1 Z200 1),Z4853,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 (R Z1359 u82 82) 90) u94 94),Z6414,(R (R u90 (R Z1359 u82 82) 90) u94 94),(R (R u90 (R Z1359 u82 82) 90) u94 94)⟩,⟨Z2220,(R (R Z7486 u16 16) u80 80),Z2220,Z2220⟩,Z3463⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5062,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1591 93),(R Z6811 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),Z7708,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3718⟩,⟨⟨Z567,(R Z5286 u103 103),Z567,Z567⟩,⟨(R Z1843 u44 44),(R (R Z7074 u16 16) u80 80),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2579 49),(R Z7830 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4087 u102 102)⟩⟩,⟨⟨⟨Z88,Z4655,Z88,Z88⟩,⟨(R u29 Z1056 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u86 Z276 86),Z4909,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1406,Z6546,Z1406,Z1406⟩,⟨Z2273,Z7597,Z2273,Z2273⟩,Z3543⟩,⟨⟨Z486,Z5128,Z486,Z486⟩,⟨Z1659,(R Z6841 u44 44),Z1659,Z1659⟩,⟨Z2466,Z7745,Z2466,Z2466⟩,Z3764⟩,⟨⟨(R Z612 u80 80),(R Z5542 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1860,(R Z7166 u64 64),Z1860,Z1860⟩,(R u113 Z2617 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R Z6186 u88 88),Z1155,Z1155⟩,⟨(R Z2159 u44 44),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3323⟩,⟨⟨Z329,Z4967,Z329,Z329⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z6733 u16 16) u80 80),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2306 45),(R Z7646 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3620⟩,⟨⟨Z507,Z5152,Z507,Z507⟩,⟨Z1753,Z6861,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z7774,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3868⟩,⟨⟨(R Z695 u16 16),Z5656,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7257,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u62 (R u56 Z2748 56) 62),Z4231⟩⟩,⟨⟨⟨Z172,Z4816,Z172,Z172⟩,⟨(R u56 Z1211 56),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2185,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2185,Z2185⟩,Z3395⟩,⟨⟨Z359,(R Z5003 u102 102),Z359,Z359⟩,⟨(R u93 Z1496 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3674⟩,⟨⟨Z547,Z5248,Z547,Z547⟩,⟨(R Z1813 u103 103),(R (R Z6938 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z7802 u44 44) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4015 u102 102)⟩,⟨⟨(R Z774 u80 80),(R Z5718 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1990,(R Z7346 u44 44),Z1990,Z1990⟩,(R u56 Z2856 56),(R Z4519 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4535,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1999,(R Z7391 u64 64),Z1999,Z1999⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z178,Z4838,Z178,Z178⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z6338 u16 16) u80 80),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2208,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z2208,Z2208⟩,Z3422⟩,⟨⟨Z369,(R Z5013 u103 103),Z369,Z369⟩,⟨Z1553,(R (R Z6789 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7681 u64 64) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3682⟩,⟨⟨Z555,(R Z5259 u102 102),Z555,Z555⟩,⟨Z1819,Z6984,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z7808,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4597 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z5796 u102 102),Z979,Z979⟩,⟨Z2043,(R (R Z7421 u16 16) u80 80),Z2043,Z2043⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z232 65),Z4863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R Z6458 u88 88),Z1369,Z1369⟩,⟨Z2229,(R (R Z7532 u44 44) u82 82),Z2229,Z2229⟩,Z3489⟩,⟨⟨(R u65 Z434 65),Z5067,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,(R Z6821 u88 88),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R Z7717 u44 44) u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3737⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5523 u102 102),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1849,(R (R Z7080 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R Z7839 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z6118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u86 Z290 86),Z4915,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1411,Z6586,Z1411,Z1411⟩,⟨Z2283,Z7609,Z2283,Z2283⟩,Z3578⟩,⟨⟨(R u90 Z495 90),Z5133,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6848,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,(R Z7750 u44 44),Z2475,Z2475⟩,Z3826⟩,⟨⟨(R Z617 u80 80),(R (R Z5551 u102 102) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1865,(R (R Z7192 u16 16) u80 80),Z1865,Z1865⟩,(R u84 Z2670 84),Z4163⟩⟩,⟨⟨⟨Z141,Z4770,Z141,Z141⟩,⟨Z1172,(R (R Z6234 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2171,(R (R Z7457 u16 16) u80 80),Z2171,Z2171⟩,Z3337⟩,⟨⟨Z343,Z4972,Z343,Z343⟩,⟨(R u29 Z1469 29),(R Z6750 u82 82),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R Z7654 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3639⟩,⟨⟨Z524,(R Z5165 u103 103),Z524,Z524⟩,⟨(R Z1763 u102 102),(R (R Z6868 u44 44) u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2511 113),(R Z7780 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3877⟩,⟨⟨(R Z722 u94 94),Z5667,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1940,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1940,Z1940⟩,(R u127 Z2828 127),(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4558 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z5753 u102 102) u103 103),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z2003,(R (R (R Z7403 u16 16) u80 80) u82 82),Z2003,Z2003⟩,Z2946⟩,⟨⟨(R u84 Z183 84),Z4842,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1336 90),(R (R Z6354 u82 82) u88 88),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2212 u44 44),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3452⟩,⟨⟨Z380,(R Z5023 u102 102),Z380,Z380⟩,⟨(R u29 Z1565 29),(R Z6797 u82 82),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),(R Z7690 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3688⟩,⟨⟨Z559,Z5263,Z559,Z559⟩,⟨Z1825,Z7060,Z1825,Z1825⟩,⟨(R u113 Z2551 113),(R Z7814 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4604 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1025 84),Z5978,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u56 Z2047 56),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u60 Z3054 60)⟩,⟨⟨Z247,(R Z4877 u103 103),Z247,Z247⟩,⟨Z1383,(R Z6478 u88 88),Z1383,Z1383⟩,⟨Z2237,(R (R Z7563 u64 64) u82 82),Z2237,Z2237⟩,Z3498⟩,⟨⟨Z455,Z5105,Z455,Z455⟩,⟨(R (R Z1630 u16 16) u64 64),Z6829,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2435,Z7738,Z2435,Z2435⟩,Z3756⟩,⟨⟨Z599,Z5527,Z599,Z599⟩,⟨Z1853,(R (R Z7117 u64 64) u88 88),Z1853,Z1853⟩,(R u113 Z2604 113),Z4124⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4742 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u86 (R Z1143 u82 82) 86) u88 88) u94 94),Z6134,(R (R (R u86 (R Z1143 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1143 u82 82) 86) u88 88) u94 94)⟩,⟨Z2133,(R (R Z7444 u16 16) u80 80),Z2133,Z2133⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z308,Z4926,Z308,Z308⟩,⟨(R u60 Z1423 60),Z6614,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2293 u124 124),(R Z7626 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3613⟩,⟨⟨(R u90 Z499 90),Z5141,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1712,Z6854,Z1712,Z1712⟩,⟨(R Z2484 u80 80),(R Z7762 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3831⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5559 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1869,(R (R Z7196 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2714 113),Z4171⟩⟩,⟨⟨⟨Z159,(R Z4775 u102 102),Z159,Z159⟩,⟨(R Z1196 u88 88),(R (R (R Z6294 u16 16) u80 80) u82 82),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2176,(R (R (R Z7461 u16 16) u44 44) u80 80),Z2176,Z2176⟩,Z3357⟩,⟨⟨(R Z350 u103 103),Z4992,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1475 29),Z6759,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z7661 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3649⟩,⟨⟨Z539,Z5225,Z539,Z539⟩,⟨Z1788,(R Z6877 u64 64),Z1788,Z1788⟩,⟨(R u113 Z2515 113),(R Z7790 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3954⟩,⟨⟨(R Z747 u16 16),(R Z5675 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1946,(R (R Z7301 u16 16) u80 80),Z1946,Z1946⟩,(R u56 Z2843 56),(R Z4479 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R Z5761 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u56 Z2033 56),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u82 82),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u84 Z187 84),(R Z4850 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u90 (R Z1355 u82 82) 90) u94 94),(R Z6386 u82 82),(R (R u90 (R Z1355 u82 82) 90) u94 94),(R (R u90 (R Z1355 u82 82) 90) u94 94)⟩,⟨Z2217,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2217,Z2217⟩,Z3458⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5031 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1582 93),(R Z6803 u82 82),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),(R Z7698 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3710⟩,⟨⟨Z563,(R (R Z5277 u102 102) u103 103),Z563,Z563⟩,⟨Z1834,(R (R Z7071 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2575,(R (R Z7822 u44 44) u64 64),Z2575,Z2575⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4631 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1038 u82 82) 84) u88 88),Z5998,(R (R u84 (R Z1038 u82 82) 84) u88 88),(R (R u84 (R Z1038 u82 82) 84) u88 88)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z265,Z4889,Z265,Z265⟩,⟨Z1394,Z6534,Z1394,Z1394⟩,⟨Z2241,Z7589,Z2241,Z2241⟩,Z3524⟩,⟨⟨Z472,Z5109,Z472,Z472⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z6838 u64 64),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7742,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3761⟩,⟨⟨Z606,Z5535,Z606,Z606⟩,⟨Z1857,Z7148,Z1857,Z1857⟩,(R u113 Z2614 113),Z4147⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4754,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z6154,Z1148,Z1148⟩,⟨Z2156,(R (R Z7448 u16 16) u80 80),Z2156,Z2156⟩,Z3318⟩,⟨⟨Z320,Z4930,Z320,Z320⟩,⟨(R u90 Z1442 90),Z6694,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2302 45),(R Z7643 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3617⟩,⟨⟨Z503,(R Z5149 u103 103),Z503,Z503⟩,⟨Z1736,Z6858,Z1736,Z1736⟩,⟨(R u49 Z2490 49),Z7771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3861⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5653,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 Z1886 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2734,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4779,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1200,(R (R Z6314 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2180,(R (R Z7465 u16 16) u80 80),Z2180,Z2180⟩,Z3382⟩,⟨⟨Z354,Z4996,Z354,Z354⟩,⟨(R u93 Z1490 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z7665 u88 88),Z2329,Z2329⟩,Z3668⟩,⟨⟨Z544,Z5229,Z544,Z544⟩,⟨Z1800,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R Z7799 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3984⟩,⟨⟨(R Z771 u80 80),Z5711,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1984,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1984,Z1984⟩,(R u56 Z2850 56),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4591 u102 102) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z967 84),Z5774,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u56 Z2038 56),(R (R Z7415 u16 16) u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u60 Z3007 60)⟩,⟨⟨Z218,Z4854,Z218,Z218⟩,⟨Z1360,Z6418,Z1360,Z1360⟩,⟨Z2222,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2222,Z2222⟩,Z3464⟩,⟨⟨Z406,Z5063,Z406,Z406⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6815,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2395 45),(R Z7712 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3719⟩,⟨⟨Z568,Z5293,Z568,Z568⟩,⟨Z1845,(R (R (R Z7075 u16 16) u44 44) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2586 49),(R (R Z7831 u44 44) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1065 u22 22),Z6102,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2083,(R (R Z7435 u16 16) u80 80),Z2083,Z2083⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u86 Z281 86),Z4910,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1407,Z6554,Z1407,Z1407⟩,⟨Z2275,(R Z7598 u44 44),Z2275,Z2275⟩,Z3555⟩,⟨⟨(R u90 Z488 90),(R Z5129 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,Z7746,Z2467,Z2467⟩,Z3765⟩,⟨⟨(R Z613 u80 80),(R Z5543 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1861,Z7168,Z1861,Z1861⟩,Z2628,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4759 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,Z6198,Z1158,Z1158⟩,⟨Z2164,(R (R Z7453 u16 16) u80 80),Z2164,Z2164⟩,Z3325⟩,⟨⟨Z331,Z4968,Z331,Z331⟩,⟨(R u90 Z1451 90),(R Z6734 u82 82),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7648 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3632⟩,⟨⟨Z512,(R (R Z5157 u102 102) u103 103),Z512,Z512⟩,⟨(R Z1759 u102 102),(R Z6862 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2507 113),(R Z7775 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3873⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5657,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1930,(R Z7258 u44 44),Z1930,Z1930⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4235⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4818 u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u56 Z1221 56),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2186,(R (R (R Z7469 u16 16) u44 44) u80 80),Z2186,Z2186⟩,Z3397⟩,⟨⟨Z360,(R Z5004 u103 103),Z360,Z360⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z6785 u16 16) u80 80),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2333 45),(R Z7673 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3675⟩,⟨⟨Z548,(R Z5249 u102 102),Z548,Z548⟩,⟨(R Z1814 u103 103),(R (R (R Z6939 u16 16) u44 44) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),Z7803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z4019 u103 103)⟩,⟨⟨Z776,(R Z5719 u102 102),Z776,Z776⟩,⟨Z1994,Z7354,Z1994,Z1994⟩,(R u56 Z2859 56),(R Z4523 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25584 ok25584)
