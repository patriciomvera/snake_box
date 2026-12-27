import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s20039 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918813494055895056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 14362001486) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123159329734800) (lf 3227913)) (node (node (lf 11342520455) (lf 98966650126366) (lf 11342520455) (lf 11342520455)) (node (lf 16308936883) (lf 9003074038853966594068) (lf 16308936883) (lf 16308936883)) (lf 8389369933) (lf 3391829)) (node (node (lf 1140973577) (lf 9297969755648862617644) (lf 1140973577) (lf 1140973577)) (lf 1466539) (lf 16443547813) (lf 783715955561054232)) (node (node (lf 963853893275631750) (lf 105565196386356) (lf 963853893275631750) (lf 963853893275631750)) (lf 15637995657) (lf 68727329415253) (lf 963882476215304259))) (node (node (node (lf 1089541) (lf 954855490180513816) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 108860778528776) (lf 3154485291) (lf 3154485291)) (lf 117112149942421) (lf 3522845)) (node (node (lf 13624270987) (lf 954849988058923038) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447589) (lf 129753513033766) (lf 103916265447589) (lf 103916265447589)) (lf 6376054815) (lf 3440993)) (node (node (lf 12013707411) (lf 7896125292435443646508) (lf 12013707411) (lf 12013707411)) (lf 12685058221) (lf 16040911015) (lf 1008895937332641822)) (node (node (lf 828746454143238280) (lf 918839882200645686) (lf 828746454143238280) (lf 828746454143238280)) (lf 15772246155) (lf 1135041811574325428) (lf 1008923977362178134))) (node (node (node (lf 11074183301) (lf 1008889885857595416) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 114358605185036) (lf 130303739076749) (lf 130303739076749)) (lf 118211661586583) (lf 3522869)) (node (node (lf 774698310208405636) (lf 11678318638) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 130855843250256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709958095056) (lf 3449251)) (node (node (lf 83418980840614172431630340) (lf 954858784151748654) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12819226783) (lf 1071986469458493610) (lf 810743601377476654)) (node (node (lf 105014031999119) (lf 963886874261880886) (lf 105014031999119) (lf 105014031999119)) (lf 130306960662733) (lf 206716105818168) (lf 7084261372214724771856))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 129751902421006) (lf 131403384971407) (lf 131403384971407)) (lf 1558297154291384394) (lf 3293509)) (node (node (lf 96216999387275) (lf 1135023665605214292) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973658265) (lf 129754720993336) (lf 101716973658265) (lf 101716973658265)) (lf 8929278100447367282850) (lf 3539327)) (node (node (lf 47830836387863) (lf 7896161322331974303790) (lf 47830836387863) (lf 47830836387863)) (lf 11953940561512599404548) (lf 1957999) (lf 10939383862)) (node (node (lf 10773348927598900822020) (lf 8265096213702441074752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 100948774286038799349235726) (lf 2064576) (lf 7527055287578597376016)))) (node (node (node (node (lf 1335429) (lf 1134986279256702992) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 117661971955796) (lf 101716168335497) (lf 101716168335497)) (lf 14430150867) (lf 3375377)) (node (node (lf 92919001325701) (lf 963857187447685150) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638579221) (lf 135249997512726) (lf 31339638579221) (lf 31339638579221)) (lf 15101305037) (lf 3408215)) (node (node (lf 44531361882121) (lf 963864884029079596) (lf 44531361882121) (lf 44531361882121)) (lf 4362575917) (lf 7047274567) (lf 1134996726496591896)) (node (node (lf 13745439023113) (lf 112162266251316) (lf 13745439023113) (lf 13745439023113)) (lf 15638077577) (lf 7852433461) (lf 13690830915))) (node (node (node (lf 4630585349) (lf 774702702415675416) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 130851011411976) (lf 15772000427) (lf 15772000427)) (lf 990909030104334484) (lf 3490079)) (node (node (lf 3020005387) (lf 123155906297886) (lf 3020005387) (lf 3020005387)) (node (lf 134702322458773) (lf 129754720993336) (lf 134702322458773) (lf 134702322458773)) (lf 15101321431) (lf 3228003)) (node (node (lf 14161436819) (lf 1008900880974069804) (lf 14161436819) (lf 14161436819)) (lf 4362592311) (lf 9076870068535266164902) (lf 94569275613228)) (node (node (lf 101165338640520) (lf 12885426230) (lf 101165338640520) (lf 101165338640520)) (lf 59928551710733) (lf 974903) (lf 16912769148))) (node (node (node (lf 1006706695) (lf 8265006119719660945432) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 9002749775282748817420) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 135804116066455) (lf 3359035)) (node (node (lf 918828891648401540) (lf 1135006073419169844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737953558581) (lf 1998964) (lf 35737953558581) (lf 35737953558581)) (lf 1990885) (lf 3391869)) (node (node (lf 99516071190661) (lf 864786791201767470) (lf 99516071190661) (lf 99516071190661)) (lf 12953575609) (lf 13429720636300764741676) (lf 11678277678)) (node (node (lf 122058542669966) (lf 15033172022) (lf 122058542669966) (lf 122058542669966)) (lf 8117504253868195217548) (lf 1711436585126035516) (lf 774711504548495376))) (node (node (node (lf 13355835527) (lf 954855490583167006) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 108861181181966) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1827027) (lf 3375437)) (node (node (lf 96217938911371) (lf 16912810108) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716906541208) (lf 129755526299716) (lf 101716906541208) (lf 101716906541208)) (lf 7047258149) (lf 810737552788455440)) (node (node (lf 47832447049751) (lf 9298167915131978907694) (lf 47832447049751) (lf 47832447049751)) (lf 117111747289221) (lf 16040935654) (lf 123158389325878)) (node (node (lf 6641602578041397330052) (lf 123158187999296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1712209) (lf 3195139) (lf 7084360451406527102992)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 138553498501216) (lf 128104447385737) (lf 128104447385737)) (lf 14430134419) (lf 3277079)) (node (node (lf 10268844169) (lf 7527136360068471586846) (lf 10268844169) (lf 10268844169)) (node (lf 64325255864341) (lf 135249997512726) (lf 64325255864341) (lf 64325255864341)) (lf 16980353229) (lf 3391835)) (node (node (lf 79724190736521) (lf 864785691690139692) (lf 79724190736521) (lf 79724190736521)) (lf 499765) (lf 7986798631) (lf 810737553727979550)) (node (node (lf 10330428896601853558792) (lf 12080234548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 127556637982856) (lf 139104664461525) (lf 639011))) (node (node (node (lf 2483200005) (lf 783709903281045528) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 114358336749576) (lf 1417261) (lf 1417261)) (lf 1098999269653250196) (lf 3162407)) (node (node (lf 5167751181) (lf 94569274720300) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 1605700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401457348688) (lf 3342697)) (node (node (lf 3556941843) (lf 117659287601196) (lf 3556941843) (lf 3556941843)) (lf 4228309039) (lf 15638241449) (lf 112161461657676)) (node (node (lf 156136825651220) (lf 963882476215304246) (lf 156136825651220) (lf 156136825651220)) (lf 59928551661581) (lf 135805928259798) (lf 684626311821590544))) (node (node (node (lf 1543626759) (lf 112160387203096) (lf 1543626759) (lf 1543626759)) (node (lf 3154468903) (lf 9003074034455920082956) (lf 3154468903) (lf 3154468903)) (lf 1108003719927611542) (lf 3350935)) (node (node (lf 43433863553039) (lf 123156577386550) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362543159) (lf 134156257230956) (lf 4362543159) (lf 4362543159)) (lf 1990887) (lf 3506557)) (node (node (lf 810731505810817156) (lf 105564793733166) (lf 810731505810817156) (lf 810731505810817156)) (lf 581699) (lf 139104127590605) (lf 864790095440904244)) (node (node (lf 352291) (lf 7896125303430559924288) (lf 352291) (lf 352291)) (lf 8707854109071898083468) (lf 1139544861982818492) (lf 954855489643642896))) (node (node (node (lf 1122313) (lf 7822194193255813709854) (lf 1122313) (lf 1122313)) (node (lf 3154485265) (lf 135249460641806) (lf 3154485265) (lf 3154485265)) (lf 1810525) (lf 3408207)) (node (node (lf 783705509597364358) (lf 810742494550982700) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 516147) (lf 129756331606096) (lf 516147) (lf 516147)) (lf 15906709733) (lf 1008913528579162128)) (node (node (lf 87421443301511) (lf 954862082686631988) (lf 87421443301511) (lf 87421443301511)) (lf 12027736550504384708614) (lf 131407344877742) (lf 138549404860470)) (node (node (lf 1368103) (lf 1008918473160114252) (lf 1368103) (lf 1368103)) (lf 53331750395921) (lf 3326211) (lf 98965710602256)))) (node (node (node (node (lf 1597579) (lf 86871619387416) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 81372987424776) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 64327135043605) (lf 3391773)) (node (node (lf 1006739467) (lf 918821190637289502) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 129753378816036) (lf 101716973740197) (lf 101716973740197)) (lf 794719) (lf 3539291)) (node (node (lf 114358941237384) (lf 105564659515436) (lf 114358941237384) (lf 114358941237384)) (lf 1024061) (lf 15638257863) (lf 954852741804097566)) (node (node (lf 84122774184073) (lf 9298122882434240004148) (lf 84122774184073) (lf 84122774184073)) (lf 5302231115) (lf 1135041812513980628) (lf 1008922877850550356))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 78074720927756) (lf 3020201997) (lf 3020201997)) (lf 65426780905495) (lf 3375413)) (node (node (lf 95117487743109) (lf 11544100908) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633258007) (lf 127556637229126) (lf 65424633258007) (lf 65424633258007)) (lf 193520556818512) (lf 3252619)) (node (node (lf 5704458261) (lf 8264952088618760306734) (lf 5704458261) (lf 5704458261)) (lf 516143) (lf 15906726091) (lf 810742501865848876)) (node (node (lf 1288081172555022350) (lf 116553870327862) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 130306155323595) (lf 7986913385) (lf 9297843639466133225488))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 107761669537806) (lf 61026049810471) (lf 61026049810471)) (lf 761931) (lf 3506497)) (node (node (lf 43433863667727) (lf 13691584588) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 127554355527716) (lf 3825639449) (lf 3825639449)) (lf 1925315) (lf 3408255)) (node (node (lf 954862087250813060) (lf 112161863598126) (lf 954862087250813060) (lf 954862087250813060)) (lf 1630403) (lf 1135037413930598572) (lf 12080021539)) (node (node (lf 1400995) (lf 963875879145553984) (lf 1400995) (lf 1400995)) (lf 61028331806735) (lf 210014103650366) (lf 7084324422609508073488))) (node (node (node (lf 92918464454791) (lf 8264925058224903012382) (lf 92918464454791) (lf 92918464454791)) (node (lf 167130062766096) (lf 134150351650836) (lf 167130062766096) (lf 167130062766096)) (lf 794717) (lf 3277139)) (node (node (lf 1187857) (lf 7822230229749414133804) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 135256305746036) (lf 1548467) (lf 1548467)) (lf 16443613413) (lf 1134986279256612880)) (node (node (lf 118208171532423) (lf 1135006070465806388) (lf 118208171532423) (lf 118208171532423)) (lf 14027382981) (lf 16577880243) (lf 12885450816)) (node (node (lf 127004935774343) (lf 123158993305676) (lf 127004935774343) (lf 127004935774343)) (lf 15101206733) (lf 3514795) (lf 1134986279256506384))))) (node (node (node (node (node (lf 1106053) (lf 112159850332176) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 15033172046) (lf 101716168335525) (lf 101716168335525)) (lf 1728595) (lf 3293449)) (node (node (lf 84122371432581) (lf 864777994169139230) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308920467) (lf 9003083046053221351444) (lf 16308920467) (lf 16308920467)) (lf 761933) (lf 3424597)) (node (node (lf 44531361898505) (lf 864785690750533676) (lf 44531361898505) (lf 44531361898505)) (lf 104466222563498) (lf 15369543845) (lf 810737553325326360)) (node (node (lf 963857191877664902) (lf 9298023803242437673012) (lf 963857191877664902) (lf 963857191877664902)) (lf 15638077637) (lf 64329148440629) (lf 1008918477656555596))) (node (node (node (lf 872488965) (lf 11275534360) (lf 872488965) (lf 872488965)) (node (lf 3020251147) (lf 114358336749576) (lf 3020251147) (lf 3020251147)) (lf 134704470319253) (lf 3359007)) (node (node (lf 13624500363) (lf 10603839518) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 130853024677926) (lf 101716973625493) (lf 101716973625493)) (lf 778319) (lf 3490145)) (node (node (lf 14161191059) (lf 112161729380396) (lf 14161191059) (lf 14161191059)) (lf 16980091061) (lf 16577781959) (lf 10603749406)) (node (node (lf 84122707067016) (lf 105558351282230) (lf 84122707067016) (lf 84122707067016)) (lf 1053954476615417994) (lf 2023543) (lf 14362001475))) (node (node (node (lf 13221666949) (lf 10200989720) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1146892) (lf 846771849111306380) (lf 846771849111306380)) (lf 135804116164759) (lf 3359031)) (node (node (lf 918813498284261508) (lf 864790095776448564) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104703966975552176150) (lf 1900648) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 99516071190675) (lf 1008901980485500974) (lf 99516071190675) (lf 99516071190675)) (lf 105565935485086) (lf 1941613) (lf 95668450803758)) (node (node (lf 104464276177038) (lf 14227767350) (lf 104464276177038) (lf 104464276177038)) (lf 130306960629957) (lf 206715971502136) (lf 7526983229984559317008))) (node (node (node (lf 13355786375) (lf 783718704742776862) (lf 13355786375) (lf 13355786375)) (node (lf 105015105872015) (lf 130851414065166) (lf 105015105872015) (lf 105015105872015)) (lf 1827037) (lf 3162439)) (node (node (lf 87420906365063) (lf 14362673238) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115288604825) (lf 134152767569976) (lf 106115288604825) (lf 106115288604825)) (lf 1876069) (lf 734170311808974864)) (node (node (lf 47832447000599) (lf 116559910174766) (lf 47832447000599) (lf 47832447000599)) (lf 14295867589) (lf 7449960527) (lf 117658683621430)) (node (node (lf 99517413531813) (lf 116561118134336) (lf 99517413531813) (lf 99517413531813)) (lf 100949364644900102929465358) (lf 16913268928) (lf 95667175669776)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 123159530176596) (lf 128105521160359) (lf 128105521160359)) (lf 16309199059) (lf 3408145)) (node (node (lf 10268778629) (lf 1008893184392478750) (lf 10268778629) (lf 10268778629)) (node (lf 64324987412501) (lf 8781397859094644441110) (lf 64324987412501) (lf 64324987412501)) (lf 16980386013) (lf 3424599)) (node (node (lf 5435957261) (lf 1008900880973873196) (lf 5435957261) (lf 5435957261)) (lf 532541) (lf 7047274535) (lf 92369916772382)) (node (node (lf 31337759301653) (lf 954862082686828596) (lf 31337759301653) (lf 31337759301653)) (lf 127557309087940) (lf 64328208916533) (lf 1135019264605519939))) (node (node (node (lf 1409392645) (lf 8264916047727113371672) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 134149546344456) (lf 11745452171) (lf 11745452171)) (lf 1098999269653364884) (lf 3522847)) (node (node (lf 3020038157) (lf 9298167906335885885470) (lf 3020038157) (lf 3020038157)) (node (lf 6936804533563976614036) (lf 134152767569976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101321375) (lf 3309923)) (node (node (lf 945853788350218387) (lf 11543363628) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362592303) (lf 1908841) (lf 95668787241006)) (node (node (lf 101165338624136) (lf 1135012667535654966) (lf 101165338624136) (lf 101165338624136)) (lf 59928820162629) (lf 7986667575) (lf 16912449603))) (node (node (node (lf 1543577607) (lf 105563317338136) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 107761535320076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1108007568553951430) (lf 3391803)) (node (node (lf 1171471) (lf 105564391079990) (lf 1171471) (lf 1171471)) (node (lf 31339772813337) (lf 2015350) (lf 31339772813337) (lf 31339772813337)) (lf 1876163) (lf 3416479)) (node (node (lf 117108257235077) (lf 7822284274044454305838) (lf 117108257235077) (lf 117108257235077)) (lf 12953559225) (lf 139104127639757) (lf 13087653934)) (node (node (lf 999903581552427150) (lf 1135030259721961526) (lf 999903581552427150) (lf 999903581552427150)) (lf 8707800064226900869260) (lf 14020088509751603462204) (lf 810740301567524880))) (node (node (node (lf 11208417415) (lf 11275583518) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 114358739402766) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827019) (lf 3457357)) (node (node (lf 96217938911367) (lf 7084333445201925619756) (lf 96217938911367) (lf 96217938911367)) (node (lf 105565532782744) (lf 127556637229126) (lf 105565532782744) (lf 105565532782744)) (lf 7852630117) (lf 89619861782544)) (node (node (lf 84023517546404981246148614) (lf 864790088797044788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8412670172895966150788) (lf 131407344877742) (lf 442403)) (node (node (lf 8412490009117514285188) (lf 9298167925027583557696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 53331750412365) (lf 3219847) (lf 7527082309176361648144)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 76974940848136) (lf 128105521160329) (lf 128105521160329)) (lf 8929188018558074372242) (lf 3408153)) (node (node (lf 11342585993) (lf 864777995108745246) (lf 11342585993) (lf 11342585993)) (node (lf 93089501971846011145191444) (lf 108862657576996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1826911) (lf 3440987)) (node (node (lf 79724123619464) (lf 7822284272944942678060) (lf 79724123619464) (lf 79724123619464)) (lf 8389107765) (lf 6912794663) (lf 89620801306654)) (node (node (lf 1261038683667218452) (lf 116560312827956) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 127557309087880) (lf 139104664461493) (lf 639043))) (node (node (node (lf 9463472261) (lf 95667712540696) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 127552476479496) (lf 3020251173) (lf 3020251173)) (lf 1761367) (lf 3309863)) (node (node (lf 95117487743115) (lf 918828893258481708) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857884217955877012) (lf 129755526299716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1585320401457348688) (lf 3244397)) (node (node (lf 5704425491) (lf 123156845821996) (lf 5704425491) (lf 5704425491)) (lf 4228309023) (lf 128108541542568) (lf 1376419)) (node (node (lf 156136825651212) (lf 1008918473160097846) (lf 156136825651212) (lf 156136825651212)) (lf 100344237589254090412032012) (lf 16577872102) (lf 684626313432203280))) (node (node (node (lf 2617368583) (lf 9298077831044803428376) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 6124994650483552600078) (lf 3154436111) (lf 3154436111)) (lf 1108007568553853078) (lf 3375425)) (node (node (lf 43432789794827) (lf 1376310) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655833) (lf 135255768875116) (lf 3825655833) (lf 3825655833)) (lf 1892547) (lf 3539325)) (node (node (lf 954846693886673028) (lf 918829986730311726) (lf 954846693886673028) (lf 954846693886673028)) (lf 614467) (lf 139104127590573) (lf 918841538447507508)) (node (node (lf 417827) (lf 8265060184905422045248) (lf 417827) (lf 417827)) (lf 44535523139655) (lf 210014640652382) (lf 11275468816))) (node (node (node (lf 9739988966106397196292) (lf 8264916051025648255006) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362461201) (lf 101165002326036) (lf 4362461201) (lf 4362461201)) (lf 6510321749) (lf 3457359)) (node (node (lf 783713206245908618) (lf 7084360466799689891884) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 417835) (lf 134155988795496) (lf 417835) (lf 417835)) (lf 16443580645) (lf 10939924496)) (node (node (lf 118208171548823) (lf 963869282075590708) (lf 118208171548823) (lf 118208171548823)) (lf 15503909063) (lf 7986896979) (lf 138546787147830)) (node (node (lf 10847144907794593103878) (lf 13690847308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12396644407632502292496) (lf 3416479) (lf 9297969740255699828752)))) (node (node (node (node (lf 1335443) (lf 810740302104395800) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 82472499068936) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12544308438262509879364) (lf 3440925)) (node (node (lf 9597722763) (lf 7896125284738862252062) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 134151425392676) (lf 101716973740181) (lf 101716973740181)) (lf 6510338079) (lf 3318163)) (node (node (lf 114358941221000) (lf 9298023798844391161900) (lf 114358941221000) (lf 114358941221000)) (lf 12953559221) (lf 15638257831) (lf 954849988058832926)) (node (node (lf 101715094462613) (lf 123157382692916) (lf 101715094462613) (lf 101715094462613)) (lf 7181295691) (lf 1135041812513980596) (lf 14227767331))) (node (node (node (lf 10000375941) (lf 918817891968008216) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 90169349013516) (lf 7315234853) (lf 7315234853)) (lf 12618104422856248672326) (lf 3391797)) (node (node (lf 112709673787525) (lf 1135001675372658732) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 130855172161606) (lf 65424633159703) (lf 65424633159703)) (lf 193520556802128) (lf 3375481)) (node (node (lf 3556941829) (lf 98967723868206) (lf 3556941829) (lf 3556941829)) (lf 516127) (lf 15906726059) (lf 94568939175980)) (node (node (lf 1288081174635470870) (lf 117653516173366) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 114912724082829) (lf 7986913337) (lf 756691608480759824))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 108861181181966) (lf 61026049777679) (lf 61026049777679)) (lf 778323) (lf 3522881)) (node (node (lf 81604190059559036492267526) (lf 123156577386574) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362543129) (lf 135250937036836) (lf 4362543129) (lf 4362543129)) (lf 1925283) (lf 3441023)) (node (node (lf 1237015) (lf 963865983540903982) (lf 1237015) (lf 1237015)) (lf 1663171) (lf 1067481769849749676) (lf 12080930868)) (node (node (lf 1466531) (lf 1008911876090347584) (lf 1466531) (lf 1466531)) (lf 61028197556295) (lf 1720439936224313406) (lf 7527046280379342618640))) (node (node (node (lf 9731907719) (lf 95668115193886) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 90169885884436) (lf 1466419) (lf 1466419)) (lf 6241820749) (lf 3293523)) (node (node (lf 9346855575561) (lf 7896017206044386557996) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548459) (lf 9003083094431732973676) (lf 1548459) (lf 1548459)) (lf 15906676933) (lf 734173610880778264)) (node (node (lf 711652314142883974) (lf 864790089736650804) (lf 711652314142883974) (lf 711652314142883974)) (lf 13356277897) (lf 16309182643) (lf 13087801408)) (node (node (lf 783718705347707014) (lf 138552156323916) (lf 783718705347707014) (lf 783718705347707014)) (lf 14027432081) (lf 3547567) (lf 7527136352371890192400))))) (node (node (node (node (node (lf 1138821) (lf 9298077826646756917264) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 1135030259721961550) (lf 92919941079177) (lf 92919941079177)) (lf 5839167571) (lf 3326217)) (node (node (lf 92918464454789) (lf 918821190502891550) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089970077883973778) (lf 108861718052886) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1024093) (lf 3539285)) (node (node (lf 5435957263) (lf 94563234922540) (lf 5435957263) (lf 5435957263)) (lf 1548349) (lf 1892455) (lf 89620398653464)) (node (node (lf 963857191810515078) (lf 7822338320538517733428) (lf 963857191810515078) (lf 963857191810515078)) (lf 14027366537) (lf 8389566549) (lf 1008918479804039244))) (node (node (node (lf 1409359877) (lf 1134999475275661336) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1114120) (lf 11745468587) (lf 11745468587)) (lf 134704470204565) (lf 3408159)) (node (node (lf 909820592747806859) (lf 116558836432926) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 108863999754296) (lf 134702591025317) (lf 134702591025317)) (lf 6375989279) (lf 3514795)) (node (node (lf 12013723795) (lf 954857684640317484) (lf 12013723795) (lf 12013723795)) (lf 16980091053) (lf 16577781927) (lf 1134996726899245086)) (node (node (lf 101165338640532) (lf 954868679756480566) (lf 101165338640532) (lf 101165338640532)) (lf 1679437) (lf 974963) (lf 15033172035))) (node (node (node (lf 13221798021) (lf 1134990677303017496) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 129751768203276) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 135804653068487) (lf 3408183)) (node (node (lf 918828891648401546) (lf 954862088324022324) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407757334) (lf 1933420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892581) (lf 3219847)) (node (node (lf 117108257235091) (lf 11677384750) (lf 117108257235091) (lf 117108257235091)) (lf 1581121) (lf 68726792429613) (lf 95662008352814)) (node (node (lf 122056462221454) (lf 1008923970718318646) (lf 122056462221454) (lf 122056462221454)) (lf 130305886822541) (lf 2072701) (lf 711647911196475408))) (node (node (node (lf 10134610055) (lf 918826693564137502) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 134149948997646) (lf 855780147877691534) (lf 855780147877691534)) (lf 1810643) (lf 3293511)) (node (node (lf 96216999387271) (lf 15033761888) (lf 96216999387271) (lf 96216999387271)) (node (lf 105565532881064) (lf 135252279214136) (lf 105565532881064) (lf 105565532881064)) (lf 7315726437) (lf 711647910458277904)) (node (node (lf 30238650327059) (lf 117659421818926) (lf 30238650327059) (lf 30238650327059)) (lf 13758931077) (lf 7449927759) (lf 117653516083254)) (node (node (lf 95119098552453) (lf 8265105220901695832128) (lf 95119098552453) (lf 95119098552453)) (lf 100949364644900102929432590) (lf 16913268928) (lf 9297942718657935556624)))) (node (node (node (node (lf 1138823) (lf 9298113855443775946768) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (lf 14295916691) (lf 3277077)) (node (node (lf 11342520453) (lf 10603642910) (lf 11342520453) (lf 11342520453)) (node (lf 31339638464533) (lf 130851950936086) (lf 31339638464533) (lf 31339638464533)) (lf 14832804045) (lf 3490135)) (node (node (lf 5435957257) (lf 11543167020) (lf 5435957257) (lf 5435957257)) (lf 8389140541) (lf 7449927751) (lf 774708756708950046)) (node (node (lf 31337759301641) (lf 963869282075787316) (lf 31337759301641) (lf 31337759301641)) (lf 114362498449544) (lf 139104664576213) (lf 116553870327875))) (node (node (node (lf 2483134469) (lf 94568200896536) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 90169080578056) (lf 15772016811) (lf 15772016811)) (lf 1098995421161226388) (lf 3195173)) (node (node (lf 5167521805) (lf 138549069316126) (lf 5167521805) (lf 5167521805)) (node (lf 9002857885867424759972) (lf 135252279214136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967038111) (lf 3178857)) (node (node (lf 1220629) (lf 7896161321232462676012) (lf 1220629) (lf 1220629)) (lf 4362592287) (lf 197919140266084) (lf 98967322124340)) (node (node (lf 156134677839884) (lf 112155421147190) (lf 156134677839884) (lf 156134677839884)) (lf 44535388872717) (lf 7986798679) (lf 16913031292))) (node (node (node (lf 2617319431) (lf 918817892102406168) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 114358605185036) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 999917328870719638) (lf 3506491)) (node (node (lf 25840603766799) (lf 116559507521590) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 130857453863016) (lf 3825655861) (lf 3825655861)) (lf 1876131) (lf 3441021)) (node (node (lf 117110136316053) (lf 7896071250339426730030) (lf 117110136316053) (lf 117110136316053)) (lf 106115624304824) (lf 139104127639725) (lf 1135002771931029550)) (node (node (lf 303139) (lf 16912449590) (lf 303139) (lf 303139)) (lf 8707854109071898132620) (lf 16980549869) (lf 92368640851984))) (node (node (node (lf 13355901063) (lf 7084324430306089467934) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 8781587005880947834894) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1728715) (lf 3539277)) (node (node (lf 6420178585566483398790) (lf 7895990184446622285868) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516157) (lf 134153707094086) (lf 516157) (lf 516157)) (lf 7315693637) (lf 79170072240144)) (node (node (lf 87421443301523) (lf 918833285130797108) (lf 87421443301523) (lf 87421443301523)) (lf 1630279) (lf 16040935598) (lf 1335350)) (node (node (lf 8412526037914533249156) (lf 138551351017536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 44535523155985) (lf 3227907) (lf 810727102998806544)))) (node (node (node (node (lf 1204363) (lf 711652307632373784) (lf 1204363) (lf 1204363)) (node (lf 828755251310133384) (lf 78074452492296) (lf 828755251310133384) (lf 828755251310133384)) (lf 1744981) (lf 3424537)) (node (node (lf 11342651529) (lf 105563719991326) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593337380) (lf 114360215797796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510338135) (lf 3473755)) (node (node (lf 936828446616682632) (lf 7896071249239915102252) (lf 936828446616682632) (lf 936828446616682632)) (lf 499757) (lf 16040927463) (lf 918823944785068062)) (node (node (lf 1261038683667218440) (lf 9298113875234985246772) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 127557309071496) (lf 139104664330421) (lf 138546787237955))) (node (node (node (lf 10000343173) (lf 7527082313574408159256) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 135249057988616) (lf 3020251149) (lf 3020251149)) (lf 47834326425623) (lf 3178801)) (node (node (lf 112709673787531) (lf 963864889532268588) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424645268) (lf 130855037943876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 193520556818524) (lf 3285391)) (node (node (lf 1677893637) (lf 9298167914032467279916) (lf 1677893637) (lf 1677893637)) (lf 516151) (lf 7315742795) (lf 138549740724348)) (node (node (lf 1279072875734794252) (lf 13690830902) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 100344827939109294114947084) (lf 16577872086) (lf 7822104113566684741648))) (node (node (node (lf 4764852231) (lf 1008889885857792024) (lf 4764852231) (lf 4764852231)) (node (lf 7449468967) (lf 8781325797102559870990) (lf 7449468967) (lf 7449468967)) (lf 778333) (lf 3408193)) (node (node (lf 25840603750407) (lf 12886278208) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737953542169) (lf 9076626836764408348708) (lf 35737953542169) (lf 35737953542169)) (lf 1892515) (lf 3359103)) (node (node (lf 954862087250813074) (lf 7822338317239982850094) (lf 954862087250813074) (lf 954862087250813074)) (lf 680003) (lf 139104127393965) (lf 1008905283517022260)) (node (node (lf 1351843) (lf 112163071557696) (lf 1351843) (lf 1351843)) (lf 61028331806791) (lf 210014640652350) (lf 1134999474738790416))) (node (node (node (lf 1188959098322862084) (lf 94568603549726) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362444817) (lf 1212436) (lf 4362444817) (lf 4362444817)) (lf 6510321741) (lf 3178833)) (node (node (lf 783713206245908614) (lf 7527082324569524437036) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1414164371881738282) (lf 135255500439656) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15638241477) (lf 9664225296)) (node (node (lf 118207768879239) (lf 1008905279020384308) (lf 118207768879239) (lf 118207768879239)) (lf 14430036103) (lf 16577896691) (lf 12885426211)) (node (node (lf 10847144912192639614982) (lf 116561923440716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1513262256791076880) (lf 3449251) (lf 954842291477331984)))) (node (node (node (node (lf 1597587) (lf 92369177722904) (lf 1597587) (lf 1597587)) (node (lf 1044936279962452104) (lf 91268592222216) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 12544200348022960848916) (lf 3473693)) (node (node (lf 13624254603) (lf 8265060166213724373022) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 108862791794726) (lf 134702591025331) (lf 134702591025331)) (lf 6376054863) (lf 3375457)) (node (node (lf 1543675923) (lf 918828887218683948) (lf 1543675923) (lf 1543675923)) (lf 12953559213) (lf 16577847527) (lf 963859941058854942)) (node (node (lf 101715094462601) (lf 9298167918430513791028) (lf 101715094462601) (lf 101715094462601)) (lf 15772262603) (lf 1135041812513849524) (lf 14227767363))) (node (node (node (lf 11074117765) (lf 83568118644760) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 107761535320076) (lf 7315234829) (lf 7315234829)) (lf 12618104422856248672278) (lf 3424565)) (node (node (lf 112711552868493) (lf 95668786544686) (lf 112711552868493) (lf 112711552868493)) (node (lf 93694038668630720082395158) (lf 1704016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101321425) (lf 3408249)) (node (node (lf 5704425477) (lf 864786790262161454) (lf 5704425477) (lf 5704425477)) (lf 12953575599) (lf 16040943819) (lf 1008900885470511148)) (node (node (lf 1288081174635470862) (lf 123151745400886) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 130305886871749) (lf 7986815033) (lf 6346391609265000529936))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 114358739402766) (lf 96218744414351) (lf 96218744414351)) (lf 778315) (lf 3547567)) (node (node (lf 81605370723237347941498886) (lf 1376334) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106115288703145) (lf 9003074048749571244070) (lf 106115288703145) (lf 106115288703145)) (lf 1990851) (lf 3473791)) (node (node (lf 17044108140563) (lf 1008901980485697582) (lf 17044108140563) (lf 17044108140563)) (lf 1728707) (lf 1135037413930401964) (lf 1135006073083625524)) (node (node (lf 1351717) (lf 12885540928) (lf 1351717) (lf 1351717)) (lf 61028197556239) (lf 16980385985) (lf 774698305979777040))) (node (node (node (lf 92919001325703) (lf 7084360459103108497438) (lf 92919001325703) (lf 92919001325703)) (node (lf 3691421747) (lf 114359142055956) (lf 3691421747) (lf 3691421747)) (lf 8389369941) (lf 3342675)) (node (node (lf 1140973581) (lf 8264952087519248678956) (lf 1140973581) (lf 1140973581)) (lf 1564851) (lf 15906676901) (lf 92369916723224)) (node (node (lf 7895918115861830975622) (lf 7896071253637961613364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 15638077639) (lf 1108019665060905138) (lf 112155421147203)) (node (node (lf 8486285992611741450374) (lf 963886874261880910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 123709085556881) (lf 3383707) (lf 864770298527350800))))) (node (node (node (node (node (lf 1204357) (lf 9664315408) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 16912449614) (lf 128104447402149) (lf 128104447402149)) (lf 102158438002440724053245970) (lf 3244303)) (node (node (lf 9731907717) (lf 954849988058726430) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 1228822) (lf 1482805) (lf 1482805)) (lf 15101305045) (lf 3359063)) (node (node (lf 1140957193) (lf 954857684640120876) (lf 1140957193) (lf 1140957193)) (lf 4362575925) (lf 7986815079) (lf 83568118751256)) (node (node (lf 1253401) (lf 7896125296833490157620) (lf 1253401) (lf 1253401)) (lf 15637979273) (lf 8389566517) (lf 13691543628))) (node (node (node (lf 2483101701) (lf 6641602569237720039448) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 127552476479496) (lf 11611234443) (lf 11611234443)) (lf 1098999269653364932) (lf 3440927)) (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1507384) (lf 134702591025301) (lf 134702591025301)) (lf 778271) (lf 3539297)) (node (node (lf 14161207443) (lf 963864884029276204) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 15503777959) (lf 1134993975838007326)) (node (node (lf 828746454143238280) (lf 1008911876090232886) (lf 828746454143238280) (lf 828746454143238280)) (lf 44535388921925) (lf 974935) (lf 15033983072))) (node (node (node (lf 1105927) (lf 7527136356769936703512) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 134149814779916) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122609976533143) (lf 3424567)) (node (node (lf 918828891447050372) (lf 1008905283852566580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 1949806) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3375485)) (node (node (lf 117110136283283) (lf 7527136368864564609070) (lf 117110136283283) (lf 117110136283283)) (lf 1441187619047702584) (lf 68726792233005) (lf 1008901984982138926)) (node (node (lf 122058542669974) (lf 14362001462) (lf 122058542669974) (lf 122058542669974)) (lf 8707854109071898132676) (lf 1711436585662906428) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 92369580572702) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 90169483231246) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810635) (lf 3342663)) (node (node (lf 96217938927759) (lf 1135030262674980960) (lf 96217938927759) (lf 96217938927759)) (node (lf 105565532881048) (lf 114362363281476) (lf 105565532881048) (lf 105565532881048)) (lf 7047258181) (lf 774708755769425936)) (node (node (lf 30238650327047) (lf 123156980039726) (lf 30238650327047) (lf 30238650327047)) (lf 14295801989) (lf 7449731119) (lf 123156241842230)) (node (node (lf 99517413499013) (lf 117660629778496) (lf 99517413499013) (lf 99517413499013)) (lf 100949364644899552838074382) (lf 1835200) (lf 810727101388193808)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 123159664394326) (lf 101716168319113) (lf 101716168319113)) (lf 16309215443) (lf 3211543)) (node (node (lf 92919001391241) (lf 1134993975837900830) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325255864357) (lf 134150485868566) (lf 64325255864357) (lf 64325255864357)) (lf 16980353237) (lf 3359067)) (node (node (lf 10035389073414974177288) (lf 7527136367765052981292) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 4094074925) (lf 7449927719) (lf 783715955963707422)) (node (node (lf 31337759285257) (lf 1008905279020580916) (lf 31337759285257) (lf 31337759285257)) (lf 1044949476048404616) (lf 139104664576181) (lf 123158389325902))) (node (node (node (lf 4630618117) (lf 9297933715856727310360) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 108860778528776) (lf 15771984011) (lf 15771984011)) (lf 9003002017000365523092) (lf 3309861)) (node (node (lf 3020005381) (lf 810742502201393196) (lf 3020005381) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 114362363281476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843297) (lf 3211625)) (node (node (lf 1677893651) (lf 116559775957036) (lf 1677893651) (lf 1677893651)) (lf 532543) (lf 15638257833) (lf 11275624502)) (node (node (lf 156136825323532) (lf 954875276826345526) (lf 156136825323532) (lf 156136825323532)) (lf 59928820162573) (lf 7986667575) (lf 6641512492847125954576))) (node (node (node (lf 4764803079) (lf 8265060162915189489688) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 129751768203276) (lf 1433647) (lf 1433647)) (lf 1108007568553951382) (lf 3522875)) (node (node (lf 43432789811215) (lf 117659019165750) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953558553) (lf 130857722298476) (lf 35737953558553) (lf 35737953558553)) (lf 1925351) (lf 3473789)) (node (node (lf 117110136283269) (lf 8265006131814288850990) (lf 117110136283269) (lf 117110136283269)) (lf 565315) (lf 130307900154029) (lf 98966985687092)) (node (node (lf 319523) (lf 918839882334961728) (lf 319523) (lf 319523)) (lf 8707854107422429315212) (lf 16980484317) (lf 918826692624613392))) (node (node (node (lf 13356032135) (lf 7527046288075924013086) (lf 13356032135) (lf 13356032135)) (node (lf 4362461229) (lf 127552879132686) (lf 4362461229) (lf 4362461229)) (lf 122060556353738) (lf 3359055)) (node (node (lf 711647915559436422) (lf 95669054717996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 499763) (lf 127557308317776) (lf 499763) (lf 499763)) (lf 7315693605) (lf 954842291477438480)) (node (node (lf 118207768879251) (lf 98961281433652) (lf 118207768879251) (lf 118207768879251)) (lf 12027736546106338197510) (lf 16040902830) (lf 1597494)) (node (node (lf 8412526040113556504708) (lf 954875276826361932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53331750412305) (lf 3260675) (lf 7822230214356251344912)))) (node (node (node (node (lf 1335435) (lf 7526983234382605828120) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468516) (lf 78074452492296) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 64327135158293) (lf 3375389)) (node (node (lf 6198790635083801870468) (lf 9298023791147809767454) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93091568025198314593337364) (lf 1343524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510338127) (lf 3490139)) (node (node (lf 114358941237388) (lf 8265006130714777223212) (lf 114358941237388) (lf 114358941237388)) (lf 8389107757) (lf 16577798375) (lf 86866653634590)) (node (node (lf 1261038683667202056) (lf 117659824472116) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 1663051) (lf 134705544077493) (lf 963886874261880899))) (node (node (node (lf 11074084997) (lf 7896017195049270280216) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 9003074032256896827400) (lf 59926403964941) (lf 59926403964941)) (lf 65426781003799) (lf 3211569)) (node (node (lf 112711552835723) (lf 1008900885806055468) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 1622086) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348688) (lf 3482023)) (node (node (lf 3556974613) (lf 138550008840236) (lf 3556974613) (lf 3556974613)) (lf 4228243487) (lf 16040960235) (lf 783720904101576748)) (node (node (lf 1302559) (lf 1135019264605519926) (lf 1302559) (lf 1302559)) (lf 114912724082885) (lf 16577773782) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 10201186328) (lf 2617434119) (lf 2617434119)) (node (lf 7449468943) (lf 91268994875406) (lf 7449468943) (lf 7449468943)) (lf 761939) (lf 3440961)) (node (node (lf 43432789794823) (lf 1008918477992099916) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362543157) (lf 108862657576996) (lf 4362543157) (lf 4362543157)) (lf 1990891) (lf 3383707)) (node (node (lf 954862087049461892) (lf 7896125293534955274286) (lf 954862087049461892) (lf 954862087049461892)) (lf 1614019) (lf 1135037413930598604) (lf 1008913530995081268)) (node (node (lf 1368227) (lf 954868679756595264) (lf 1368227) (lf 1368227)) (lf 44535523106831) (lf 210014640521278) (lf 6641602564839673528336))) (node (node (node (lf 84122371432583) (lf 783713200205316126) (lf 84122371432583) (lf 84122371432583)) (node (lf 167128854790160) (lf 129752305074196) (lf 167128854790160) (lf 167128854790160)) (lf 8389402717) (lf 3244369)) (node (node (lf 783713206178758790) (lf 810742496161595436) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 134156257230956) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 13087408144)) (node (node (lf 118208171532435) (lf 12080037940) (lf 118208171532435) (lf 118208171532435)) (lf 1035945575395639430) (lf 16577880275) (lf 12886237248)) (node (node (lf 96218610196615) (lf 117661435084876) (lf 96218610196615) (lf 96218610196615)) (lf 1513262256791060496) (lf 3482023) (lf 9664118800)))) (node (node (node (node (lf 7158066364012550996100) (lf 864783497632940056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 107761266884616) (lf 1400875) (lf 1400875)) (lf 12544308438262509879316) (lf 3490077)) (node (node (lf 11476787339) (lf 112160789856286) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 1359910) (lf 134702322573461) (lf 134702322573461)) (lf 778327) (lf 3408225)) (node (node (lf 10134659219) (lf 7822338316140471222316) (lf 10134659219) (lf 10134659219)) (lf 16980123837) (lf 16040911047) (lf 963857187447791646)) (node (node (lf 101715094446217) (lf 138550545711156) (lf 101715094446217) (lf 101715094446217)) (lf 13758980235) (lf 1103514964915290292) (lf 14228676692))) (node (node (node (lf 13221601413) (lf 963853888912801816) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 108861046964236) (lf 130303739125901) (lf 130303739125901)) (lf 135804116164807) (lf 3506485)) (node (node (lf 112711552835717) (lf 963865989043896366) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 127557308317776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101305041) (lf 3424633)) (node (node (lf 5704687637) (lf 918829986595913774) (lf 5704687637) (lf 5704687637)) (lf 12953575583) (lf 15772246187) (lf 11544059948)) (node (node (lf 10551960982613777367054) (lf 639030) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 114912724033677) (lf 7852597305) (lf 6641539514444890226704))) (node (node (node (lf 10134560903) (lf 9298167903037351002136) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 1163278) (lf 131403384971431) (lf 131403384971431)) (lf 680011) (lf 3227973)) (node (node (lf 87420906365067) (lf 14228455508) (lf 87420906365067) (lf 87420906365067)) (node (lf 106115288703129) (lf 127555697705016) (lf 106115288703129) (lf 106115288703129)) (lf 1990819) (lf 3506559)) (node (node (lf 30238650343447) (lf 11677581358) (lf 30238650343447) (lf 30238650343447)) (lf 1613893) (lf 1135037413527748780) (lf 112161125400630)) (node (node (lf 10773348923200854310916) (lf 7896161332227578953792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 61028197523471) (lf 2064608) (lf 94567664025616))) (node (node (node (lf 10268778631) (lf 8264952079822667284510) (lf 10268778631) (lf 10268778631)) (node (lf 12148170899) (lf 127553281785876) (lf 12148170899) (lf 12148170899)) (lf 761941) (lf 3375445)) (node (node (lf 44531361898509) (lf 98967589650476) (lf 44531361898509) (lf 44531361898509)) (lf 1564843) (lf 16443547845) (lf 774708756306296856)) (node (node (lf 963857191877664914) (lf 8265006135112823734324) (lf 963857191877664914) (lf 963857191877664914)) (lf 14027382921) (lf 2007157) (lf 954875284275494988)) (node (node (lf 1035920284480454790) (lf 14227767374) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15101206673) (lf 3211529) (lf 105562780467216))))))
set_option maxRecDepth 524288 in
private def p20039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7360e681e0839f073c0f946218cba188233dc6a50cf5194635286a28be319442f8464b8d36192a335c6b70cd518f6360863c8cf31b2c33c42f58d960bd233ec6d70cf9190e36b86428bdf1ad42f746778d7219da261c6ab09851a4e35484c288c31a6423046918d261182347c69508c119f634784608cf71a5c23046798d221182203c67d080d192e33d84068bdf19e420342f58c960bd2000c5ef000117b62f680008be317c40004be583aa2f925dec4a517792ece19e8b50975b0d5c5d641fd83ae07f21d1c35b074507be0ea81ee83db07540f641eb83aa07aa0fdc1d703f50dae1ab836a850b076c142441386ba104a0f4c1d503d12c8e18c8b22974301ac5d04b8980d62eca037c06f17112d0e2488b42981310242254c0782da007a126c2090861091e12382fb0499301609681a498070054060464d8a6e155a30fc61f05ea1a943264c01841201840ffc1d70a4207fa33ac6750a592fde24c8bb89743075c5d046818d961a02293c06f0a4d048e091846e8ccb073c5fb825b0cc92fbe27c8bee97db073c5f64bff813a11ba5fec06917152fee08380748c0b14e423745b78086072a222c6050b6e14b221fc445087d2fe6246842a8c6318c413b4279839e09e2324c6d70c920bd25fbc50d07be0dba4c1c5750b6510c60eb8982885b10b423284308c6b145c299427983e609e4318c6350c612fd627a838c887f10fc2374bf383ae07fa5f8c5150ad5114e229855697df15d42e685988a2308b418141f5839e144415d81f49767146c5d946658cca07cc34d863297db09540f9445389ae1662228c45108d2114a5f5c409089d180e34d86028c0f1ae43034611800e000c0bd42b58d6a1842158c2b505f20ac25f4cb0f03752f9e2438b7f895213024c1c06f16fd24060b984ad089d0c261fc859c831f063c4c1831711e5063e1868307061224020c1caa7031e29d20bfc183001e05fa2d0c11f02a1167624384c08abf1684264859c8abb157c263855c97cb140c0f74be3813603025f0c5750b352f7e2ba84ff0b352f7625581c88d63122c2f0417d823e05f22dbc6510d6116d62da84d10b6d2f6e2aa85de966f2cdc237420183ae14941004bd98ace20ca5c8c33d17212f5e17f824497ab0d5c243848906d5193e37082f50cba193a5e9c2c10db6191e360864697a312ac2604bcf8136030a5e6c09b01dd2f2e14d815095cb0764113801e95bf2c2c1718150901b0cf41a6436f86a20dba3f9caf90b7e2b921b8c35100b60dc236ac5bb15bd1b160eb852109c11b0e10782428c5b18b43f985850fdd18b62c38589101917fe31686c50bfd19d62b686ac8c6b1b0c31a46638cc619d233fc6d50dae19fa5e4c00f002a03ba5e3c22504c92f1620d86cd0d071b043414bc38a2a14ca364c2db05a626a22f9c6c90be61a7c25a46bf8d9a17042fac5f50d7d0d861a783608cc71b0c33141df839a077a0e5c11f02a503260b984ad03950316062800501912f06246836307912efe199815f03752ef619b80d9037916362c8858d09c12eee18b85470b9117ae35186a50cb10566345862682ab05540038158854b075401b8501054a083c0f645e9800217ac2f4437780da0dda5dcc4b7176f17645dacb0d0d391856360861486ef0d64224852306ed2ece0eb820b03fd2ec62798532975f10242374bad89f60f0c1b54bab844a090a330c69b0cc12ea6362862c974f04841814b97814203ba315c1e5003d17ee31584b70bf61a9a311cb970c452e962b0826a96431a7425b4673964219ca5d1c5370ad12e8629281fe973f075c1004b9d824a05ea5cdc11f02f52e661fc84c0972f1b5c34e4b95828a052c00f4b9389ae166a5c8c22504d52e3e2468428971b148c5c5c35906ed149e1ac852706ed2e260eb852704012e1e204842e8cdf1b5c337460d8d6a1832359c6b90d652e162ba8598970728442aa8932970312241e446418bf619025bfc52703fd1a1e36b868696fb186434f45f78bee19ca5bdcb170d3d2de634386d70d8d1a36352868c8d1717d43454b77863a2d225bac63d0d82186a5b9c17303512dc61128b3896df161c18985c696db0b1c1a64b6b8daa1b5c31c4b69844a099a5b3c4c50b652d9656185bf154d2d8e26884d70ad12d8626284c70ad12d7e2fc86d096bb185c3638b5b8366172405385431691147628e85b296b3175c5abcb0d0d8d2d5636c8b53962e2cfa5a8c31d06992cfe1888b3e969f0c745a6c2e306992c2616f8b08969707640ed8302968f2d1c1a34b49844a09225a3cb050bb12d162dd8aa696870c942aa85d0968316e456145fd8bfa190c1604b3f890a161c2e34b3d964a0d1a59dc6550c331b2c30c4b3983c60c841214b37824e071a31dc6cb0c752cd61ad835d08dd2cce13e82969663101420f4b2f880a10f2596c29916512cae0d885c7025a15fc2154b29844a0c841814b27890a06c2592cb170ca92c8e24285c68adf05340d5456d8d8618c207ac56d099e15ba079c0f3001a03d232dc5fb0cb52c8635b86dc963f129c2ec4b1d867a178258dc11f003d2c66204842a962f1b2c3644b158ca62c4e36b8622962306f4587c6df0c531a943144b0d8dae1b52585c2dd16130c6c1a64b0786420912582c6d50dae194a581c1b30bf317e430f4b01892e12da57fc479061606c257ec49b065a06ea25dc095035512e625d84550971) (ReplayFast.packedGroup 6 0x34f624a8b2e9a3709cc68d4c0d8412303267ec3eb19f906e625081b898f7129c63d4c75862231d2648c3211921192e1aa864a8bdf0d542f7440786aa101a685c3151a15317e2538d3c95c70cd462f4675863219d20bec05f02f9081e27b82068fe70cfc5ee45b98fe616e42de8ae2884b13fc2124c0f808a303a5f2c04517c9350e19d8b13161a350a6a2c33f19e9350e2538d3d0376168c0ad844e9a17120c6854d4189060d1c59d8d0a9a7f11e418884b516fa341a69ec33b0bad34ee23e8139063206c269cc323029a16541574c5f893e317a15bc4a716262c340dd82b70bad0f0e24183c29a6f126425a4d358d3a12d234ac4950d2934ce17f82f70489050604c802b028134c62508161037534be25a8bb5976a175a23dc39908f61182644c26704d6026c6444d2d861a31b233ac48503650f0e05681b2877b078c10e42c5877a0f0c23742c3858a0bc4161442580861092229c4f908a5073e33a81ce9a57019407b4d2985c60852332c0bd0aad016e02d86648417082c36047af827e04e43d74d27820201d2692c199012d30360ce86111819348e3eb80b10fd5322e25381bc97e3000c07b465f8cbe0d825f6c06701ed2c562428c8a8c6f2c541a34631890a172213bc4a719622c3c5df402d805a18dc13b460d84aa18c45f641418c1a05023e7c53717e11f263e780b10f9134862788d1f8a3614ca319c63317d934763f187ff1a3709bc3ef4b939726156222fc04108bd346607b81129a2f010c2d04d158a6e1b12457c1e704850a3614688ae8c6f2ea431b4d13893633a20fec51b03f934362698d0c9a23135426d85689a1f0cb41a34d0d89b215a20dcc1610371342e05881b29a1313ec27c84269a0f11e463a417982ee05e400f4d05893211e433c4d03881210a222fc2a908bd3406115826a99ff0d5c1ad83c699fb11d466845938b1e164c2704cfb893232fc5da84b499f31344262859e99ef11e467241c5895a05cc0e24cf5895a05cc0e34cf388f233945be84b499e30fbc24b8cef88f23394676cb7d096d33ae06783ef037a188c25c4ce9837a339e31184b499cb0c5405581b28a7314e41d14ce3811e046a22fc50103dd0e9e0fb821484db117c1d3841c84d309b417f82689977128465d4ce182ea06a2344c689162e31aa653c27d194d04ae208812a99bf0cf45a64cdd867a2db266ac4a7067616bc66a4b1f86762c7a66dc33d161133662d4827d0c9e175a66bc233052531962e08c650bad33560b485db161e06fa5d2c0cb17490af617a86450579334e23984b0977712045dd4cd187320ed2667c45b083d3336041811a9943127c6504ccb8b4e332619785d6998f1b4c6354cc58d1a10f2661c1e304fe0aaa660cb0d197f126462c4cbd8b52170233fc4050b4e107c33f85d699770cec6504b5989420cec2d38b5918d532e61fe8489098132de05c80b3003d32d60f1821499670ff405e855507991a1632086849963129c62c4c4988fa170462485c6995f0ff405e811a995b04b40ad81a2995709f464c4ca983e20afa64cc3131931329e19984a102d216ac0df82c10c8e189a652c6210d09328e58b85c69943169c2eb4c9f8d8e2dba64ec4a501b206fa64dc24309fa07b264cc2970c7a1b3636685c6992f0b8c03e81a8992b078c6488c938b9a0912648c1e30559323e204844c991b0e641f143cd8cee0f32645c3190b913226033801e9877132461d425184a20afa643c05d01ed32163688c838ca212c2640c0bd049131fe23e8b6e98fb16a41604c638b5e09f46314c4f8682313a63dc33b1622175a63cc4a3073219ca63bc5670bb131d609b81b098e71b6458b8b6e98e323742b388c08ce7176433983e298df14fc1d14bd797ae0d32636c47d0b0a171a635c585164531a65ab85c698cf1704632c5f50db5106e341841a98c7193c2ed4c61867a09aa62fc5af0bad31765868c5898b7128c62cc3350b52175a62bc469084d315662383b298a70c3c23d80b118a304fc0da4c4f81ce2f72626c0e704d5312e0f88266989317d43664c478cd61872622c08f02251a3634686de98870c4c5b781370da217e40d84c41874611ba61fc6190c2530f612182290aad30ee26b855683d301040f44c39816221d261bc0d9118105f60cc817c986b00dc0f54b1b80ca2c6a619c4e90a5918ce319860300e930c62ff81cc985f12b40e44207840e07b2616c03b02ad30ae0358bf29853215c1f5885c805b13a40164c278a0601141b54445888a01d2612c3bf179d2fb62878bec98470e742a0402d805a08e40ef4c218a0207b2231c463089d307e1908b48983b053458c4c1b867a2c2a144c3d7051130662438429182f11a42604c158a0607b2609c31d069a304617f8248981f140c0f54c0d80be067404b4c0b806e07a21e8c2c703490f2e1e5846707a12f2e00a8180971712d433c869e96cb08b42704425884a0daa36bc4cf0aad1b565b08bc28d971454360c4f10a651ae627d836a8d6f147c5c546b5890e10a2355c489078d17b60a3812a81bb17b406e46a9867e070a352c7ed05ae1ff22f6c6070bd91a8e214846d079119de23584c08cbf19dc32f469b895607122f4c0990bd11a661cf80a4851314241b7866307e908d611a828905e91a5e28a8ba28c1b1834000469588f212d2292c5250b65199628686648cbb2d9456441f382422f2a0f0c5b90da9)) (q (ReplayFast.packedGroup 6 0x22ae01d8c03185921ce19c8335128507ae0f588ab122e07ac439890b05e623f41998b530c4a24a248bc1eb1a9638a471941eb83d6245c70489348f0b1e1430d491783d60bcc48b897f04ea23f248bc319122e22de1978b530caa217e16b83468bab0c6471041eb916e0bcc19f81eb1b9e267418889cb04fa0b342d48335155a0b8c42f8137035a185c586864304b219242ea82bf12d2087c2b08c4a955b272c19a85a9133a0b34556899d04fa0c4449a885f026e06b430b861b0c9218f466b48e7866a0a4c1198648905700ec5f141eb916e239c0f582f311fa242c13e84850b0e0b344158c99025a12ea70fc3350b5e2f4c5714ded826204ec2f841eb85e6387c0f54b9385b20b3442048e7858e0b8c41582f311ce07ae4ba81eb131d239e16382e31c3e20aa27cc4f9172520ae179890b11fa20ac1888ded026e09f42c38b74916f239c45b4e37844a2d24122803d09ee07b271ac22516b61b643128ba49c670bcc47e887f1a960cec30b8b131aba263a718cb3f16ae3282717c4f30a6613442cd4e2d89ee091a715cdf708da2f02714c6210da62cfa710c619162e2c9c1488b229bdb121471048e791ce0bcc46385871bd9389e188847f027e06c248bce1f122d389632a8e2386520d1a5adc319090a186458b8b5a974b0cec5d24e2198ea352c4154e1f8b0e360270ec4c50b352d7618c848516b9386e2428c73196138665e782429c2f04941424c158c3206c2022c0451829385631e86269c2713cc2cd4b7596ea0a5a6f4c007001e025a6dec485063236f433a4c218492091401e8c20992b11ac1e442f385e637a464a4ddd86820d324e2c5a9138934366ee86528d8b34343624e1184d6099c0338bcc9b37366c4fc42b7866a0adc30b4e0f894e0cec0dd4e0d8646165424785d09c170cec15b4c8b8676322a704c27513d52e3e1b4814f171d317624683cf08da10ba0f5cd4b18ba185a01bc1eb006e0aaa703c4f30b3238162688532992b3254701c31b101938062a389f89bff0dcc1c94dfd9082316c42a4dfb8ac2032c1344df9881237de1b18b8e9beb13e42ac4b1183b2075c1334501963e0cec2538b1083d70aac28081ea9be710246f8c48d06c6109a6f7c1ff00d6099215cc335094e317c15c81ba98bb128c62e4ded9b02239a0ffc26b03fe09925d7c48d175d37ae00180f09bd30b744724de78aea2d9c2cc47858c2a064a3c1c7830f0a007a556caad1a8a16d26f2c6c718d914061558501055d378e10b821d00c22e7a6f0c33b1ab9377e36f86291a6137765868c5e992b32546e9cdd312cd376e032817a84b30cc4586864304b219226ecc51b173d017602e8096964b2c945914ccf8c2e186c5868683199e17626ebc33f03910f1e24683c69bab04e4663443d8b5610140b4843c9ba709c44994d819b02352a6e8c33f161136f63108dbc9b9f02ac49a4c3f8c2e0ce45898d6288b7116c340841e96772cec1a34197987e065a6e5c47f1b9519ce25186729b9b11fc1858dcb827206c24edc8db13b5325664a82f385e627a264ac3210bbe239416e834d05ba0c8417e82ff1929372609c8b309b8f0dac613803f048536a663d85a91391079e19081e71b5136be28b8daf0b65371605681ae9b870c641e14195832a189a6e0c5a718f536fe18c8b2697d30cec2538be9163d27162d389c4832b18540ca4d89863236226c5c0a71b1536f636985ca9b77071c03281c89b731b1c5868ae29b6f017c0bd4db58602090a663c319164e18846634db389420cec571816917d136c619c8ca09b5f13242994dad8ace280a6d5c05f030136a601982429b4f01845f948ab9156272c2d48c7b019e28126d2c15f0581368e2538bbe9b4312041d785c89b3f058c2d782c29b3b04b46ce4d5b861a171a179c2f31ab535de2d18c7a9aaf168c62f42f385e635dc4728d57044a150c2aa830b167227e405383c3090618743358cd11405367605381ac84b309642ea495d89462572179c2f30616272c19782d10b520d1c3298b0d0bae128c5024d9b87da280a6ccc323192931de18583c291b7128c63b48d191a2316c46d4d97807e10a26cac05d00ca068a6c9cd510dc1364621884509b1f05d41ba8450925335744944d8d83b635ba6c2c32f1b092e9658f8ba5191536262428d889b1717e433a4d898b922d7c33a4c1f8a86307a6c3c2290605358e2538d629b0b1b1c3698c07856e35422f1c171180d0bce2e285e284b30bcc12c82be965309fc5944d83890a0c646c081b09ae703ac6b94c498b0a31226c0cb5f164535fe1e189b29afb072404d8d609af70d8c1e54d798a6e09126bbc27312cd2d9618082fb16c935d618082fb055935ce074801e9ae3071c59b81808afb0a042be4d6f84fe007a6a6c48d06c635342134d6d862e12146a58b5f0b9135ae1338d6704d535a601f839496cb2d2c5b283029acf019c5f94d6585020c0a6b1c0cd0379092e12582b29ab30c846ac48d78786235a6b0c1c7039201940784d5f807e0daa0fdc06103f52cb61128321165a090a6aec0cf094a06f26adc27512653566122829985320c0a6abc32104e623944b381e31a9133461f68cd09aab08a46114d5386522cf26a8c65b068d353e591812d0afe10b26a6c46d078d352e2428ce484970c041254d49844a0912144c105051109b622c826c99d7125c6754cb3891632ca6a3c5090a59) (q (ReplayFast.packedGroup 6 0xcbc23b8e469caf11cc69b4e5585a2388a5fdc4ab067e071a011c02317f5144e013807486e3144c1b84e53859e208a728cc831991393e24384269c9b11b423384269c9724bc2a389f49c9312a46474bb589322ed2684c15f06660a8258cc4871631092e19081e30495181668486050aad334613e8cd09c8f0c3469b8d2f0d3e1a9c58b865b1ab616ec1a34c238d7e356a2a5c54b184516462a885910ba1217e183885e9c8b12bc2f34e43892a12d2720c311036106fe19d81be9b8b0ce4697443d894210f2683c4831b890a2602a8288918f0ccc46348db8672236a644c3111a0d2c465888c888cff127c33f4c63866a318a66cc33519b138fe19a893c97430c2c5d04bb789322edc25a4e3d818e00540a94e3b862a06ca6cdc3270605327e0068003018d2e8659d81b296bf13fc1b54a39819a327a50acb5f17750f1624d86170c322c4c34f81bd020a12da07fc0ff142a041c51c4109878a04222a0cba1089508be1178540942f366c71d810d142d38ee6cd8a6a9c730c8c2e84c8399061b7a5dacbb5096d38d624c8cc89c670bf417b82ac9bd707546f54e29865e2fda710c09f060538561808d6a8bdb10342f64d41862a3502704c35d09ba134c2d9844a8a1f09542874e01814e37f618581b29bd707641224ddf8676344a287c50f04f12a462d58a909bb70c8c2c985d09a5f12646974dad85c2053425d4a4183aa290205dc0bb003d17b613f85ec9b5313f461a4d5f8c3206ca673c093023129060eb82149427186468545099586142455b410989f6357a07fc10101fa284a07dc10901fe290407d8a2281ff03fc0818a128213297451c810914290a8624d8ce703750a6615082988547068c15181a8903b2074168881e9b4b3694520810714453696085810d1425368e18082fb056535be5a58d6f06052a8e12b82531545366e0808105146135fe26884c50b31358e696830d167933a624d832d195312dc31181bc993f0cdc6894c5189360cb46744bcb801a2f2a621c00f0006055a463c4a102d206fa149c27d062204dc6d18e15052518c618c8619162e19d431880a7118d242e2c4890a974b267413e89cb0c892e4e2418c7496eb185c63a41b984fa272a0cac1b902c206525b6c2dd050903b60768dda96d700146f54b5d800a000c0774b479bd236aa076c015001e03b2593c2850605281604a82148af315e414243e3894603441f149f1862211fc62843138626327a4f5c1691c3d279618e833d1c692786188893493b70ce46b149d3861a1722189c313116d269e2d185c08c4f368c3138647134d272e110830f05e9269e2d4899d84fa0b2c6d243e38ace0f8a2e5c3130b95263e19d8ddf194125fe5b0864c92d32844700893292bb080c121441183ca10424a7c32506050f3e2468363079d24a6121853709fa155a485c31116ea389a46bc015001e03c2468c4c70b35231e2a182468c9f00ec0a84411817e090a14ac57b08220a120f5c64f052a177c17988c7062207ac112890111ae185c58688d092030c942aa8c21168521565828cb0909f0cbc5a34295852a179a420c283060518fe00a80070185117600a80c2876b2c4c5868ba4852b0bcc4cd82f303d6193c480831d067a0894181829504f6337c1888b93076a0f0c4858d7f109e16a40538335026e31d4121845503ba175c5b58292876b0bcc0f5864f12020c7419e822506060a5413d861b0c7a18743358617161a0c7466f8b93062218fc6cd8c5b13e221540568137076a0a4c2a181dd1a910ed619a89f1090616a41da845d0bad18fe30d863d0c3a19ac5c98311136621040568137052607746a4854312510a5618e833d044a0c0c13d855516862d246a4857f014e07744cd831d19be0c4414a86390c7e2c342fc81ad026e37f214ac311067a2db414a490185e624044ce831d16ba2c344c78c5b12e9240618e8cdf12020c445088ca910b9240618e8cdf0c2e2c3448084a318b2272a480cc43140921261838c4a8c9f259c32780cd1b51193e4548dad03d62124179864f120209cc49c4901860e09cc4a182c90b52388c3298b0d12ba332245bc27d04b1193e192887305e6253c4bf89a7062209f416682590c2e18e41e189d30aaa2d0c2bf829503ba091410f864f13b521266d682f31092240445b8938920336b413988499092253a45bc969061622da424c2f312fe27ac1888b3f090a374c36386d113c22c342fc8db107862c9c63a89e513a604b44248409091a10ac2148bdf1201374e7138b5f18fd373e18c8dce85ab0b5459d8c749b9f1b6437085d51aa1085e0ea81d7042d36b647282f31b5a266a1f1c39907da0f8a6d6c1eb063a2d342ef8b931b5a03e407a8d9b0802352c5604dad90e607ac5a1857f12ce272450185a918ce236a5bac13f16e9352e6d6896694e7055409c8a7299af00cc0614b4d867e2d32668c1631c3d310e2428c4310a932a609b8b2685171b1c30b8311164e0a2c59142598b5209624e5c9cb108232662428c4298970cbc42f4c038ca62d4e5868ca0926b16a449a41eb926607ac2f34aad846e19224dec401148124d619a82cd04fa129c62f8c7b19b21b6c065821f0c8e32a413248e7819631ea0f5c8e503d6374c179899b063e337c055831510ba04dc16c81ad0c2e186c31e89c904fa239a494c9b3137a245e2418cd092170f0c0d68137109d23f609f8589052d) (ReplayFast.packedGroup 6 0x34a456f85590dfd172e18d81d70012006c0ea85cb042a34a456f8a771b121c242ac875c94ef136c26681d51d1d156626d84cd026e156453b45cb86360c143968735090a3a4431086d30b0e172a748c735090a136c26681d503663a3e2ac8e789a53075c0ea8d289d1b136c0e784df03aa29145548a991cf2384c39c828f15a13a2e0ec81db063a0c0a744c75b0b0e1ea2743c555064a37aa1e6c48907993a160ad8e1e9d070b247124e8184ea1cfa73fc73f04e21d2273ec08f148138963188e2485ab0c4416a4e7b8e5a161c39a4e79847a08e454c4e778112079410a4c1d8b2a307273ac51917f92bde1f7892a95c32b842dd8af68a17142c3ef4ab385da2aca739c7b707de215a614c4af18522142738c26b15ce0992737ce6b03fd39b61f788a28f8b1f141f587c29cd7003400180c28c6f18dc0dd4e69840a369a733c483015a2e825eec34117b9152e116854a9bc3058415041c38682039c0e1467f8b1219fa311cde10c46230a6edc32f05b6174e6508b051a9d0f4e1e983d50cf21b642e94d8d97f634543f943af844a09945a483af0485136618584d89a2f10ac68b84269ae7159c63c400b89562f7400581c69657186458b8b2a9adf0c2c16d8b3b9676372a693cb89049a0e2a03fc08b00fe007a68ac09b0076002a65bc0491a4d14de29b851f09c1302623984b4828336fc0a08674963712a460444ff807e04241b584ff0ba1002e0058b1a977b002c6ed4b95801636325b2c00b1add178e00585e29623002c6b94b0180162d92574c00b16212b9e0058d1482f3002c0bc4ae580162e522c9c00b0b25293e0058cb6949b002c572458d80161632270c00b09c1007e005801e8be711dc24c85f284b7267c47f85471311073e278855880a7096c02981ce949728042b3896491870fbc58043c5865a0c2c23c83c50365207e2048426903704e40d7462b80160924122809b0c5513f618082fb055500b611c802c8177002c05a80ba87630ec440f82d710350ec616c82db11850ebe00584fd1a290eb61d683af149a0eac52543af875e0ec457343ad95e2293c1d68ae8961f236c5878bbc9b7b0b5c6de43d1825a0f4269bc439156d332e23c8d370d3a2c346654687861639521edc49f080a11cc258869d161a1a1c2e983db087526f605689bc9ccb161423e867e9cc70b6c6dec4791b7931361a08c4c9c1312b426e4dbd9a6e357e353865b1a9f0c2c1ad47a7863206d23b7c2ed0365002e00587a708f233ec3b74cff867a2da200cc499003132166418cbe98bb0c546e54c55867e3972625c33b1a61016e5638ab714be016c54f4c2f990a2dba590c3b51641300619c856701a219ca2f9c5f30b912f1e05e83c896ab2d5c5dd4b35865e0b6c5d04b31863a2d3226ec0e709b92ace6af869e955f029c0d74a8f8efe30045d94a3d8272341a50acced1a15284e18a823d036527ae6e58139032d17ae2f583468ef7284c34f474b87d612da37bc47f0b122cc226cc1b10c32134e32a835a8997162453c44bd865e0c1c6018c4a88f709f416689ea86b3169c5aa8c5e86af10e4547420d812206aa077cb7d097100661f884b68027188423d400b8016285426984cb06b20d5c51e400b897a1364269800b0ad2122c50a84cb06b2004c1ab80190bba14cc1c6820d17a203bc13486f70ef609cc3a54a3d87fe398c1c647ad8952112a005c00b0f5928561ab8359097a0e2a3d0c27d13d51e7e254844c8f330ccc313478f867e30ba3bfc33d178d1da611c8dbc8de30d0467a44dd8682072224ec13914e910be50a8d0a883307440e982f486bb2c3446d400b86ba002c3cf435d89ba171400584cb0b32084e2c28ac880170d74005401d8682071a005c21308320074009800b003210bc24687830de21e6436c8213093910be1098419085e1b6424ecc590ed11066109835d083212743d0441989260d647044213842612e43c7877f0de20d5c34f8619162e10646df867516462c5409680a70afe150c62e879e8f1f1bc43c7869f0f33186458b867507622c523c7c21309711dfe10984b90de20d5c34f84191a9e1dfa3abc0ad18a91bc610986f10b8a177a378c6f1097b12f425f8b348ea704b46df46f186ae2aba24ec49d0f1d0d6e1978346842739941f4835706b20e2c1c685c509a6132c00e800b09ba14cc04a8213012608441ad86f105e61d5c2cd81511ba610b43cc435b87d2171426c84cb003a002c26e801906ba054c2cc82b106b6155c0618a3d0efe374c3a9435b89120d6a51eccff14791d5e37882f30ead28f61ab8a3d075e2aca51ec357147939961f483570932398434f8619162e353c727867516462c540538543079616143bf4e63812614ca730c4850969393e18c8619162e368433a4d4f8c322c5c6a78dbe99ff0eb41d58d888833186458b8dbf08322c8a1aec35706ba121c67f84290afe04b46c14cff86ae0d74727442f86ae0d7430c8b171b7e2c8c096857f085d0d6e1ad835719fe0f242a18d69814e36222adc0331ad114ee29b853b04d5040e26284cf0ab501d6024810300e9397e0ce8daa89df28940808a5e83bf13bc0ef4e5d869a0c7c2ef4d4789d2351a59ec319167a2c5272dc5a711c534961ea88dc8cbf017c69243db87b619f2276cd7d1b490fde1d584ed0cbe0fda0efc23b03bd142e40985471005073e28581ce9cb304e43c28dca9c8f)))) (q (q (ReplayFast.packedGroup 6 0x10c42a047218922174206ec0510132037238ac03d179d1c462e684528383019407680f103823882386c46b08d22f046ce8df68dff11fc09f841e8d7f11dc2c386bf16dd0f1e1fc83c68dfb001c00181808def04b40da46f3859213620c5c479065a126c25a82a10d3e18640c58665861607520c5c18b15fd197e23f881a8bd704fc37b4023809a008a2c8c2cb19a1156601a865e8a9f121c40f44db892216420dfc4a7037d134e17f8b00899b153c6aa43059b7635c2149c49f18c50a3e17e8e14842f0b2c14941db866626720ecc3ef11b9075e206842883ab17ac25a4017864a15546404011859a1cda004c73f03b2076c00480170f5207640ea831d0486029c6f585431b110026004873f0eee075c0e7801083af07640ed894f002300443a482730de500460ea866506421c8439c87a8801300243bb80110e7d006e0ec81db002d00460eb8d1119fd002639f800900220d1410b8712802f0c940e783028023075c18580110dfe0a3c0ec81db03aa005c1928e8704861c5405384831b362e8200bc30b03aa0a3c392863109a5004618282db0df9002639f8733051e1cf438882d10ab200440048e870e25002626d84cd03b2075400480a7048e090c19285568013156418583470caa18645d0800908e20ffc386401183b2075439a83251d0e090c3a7873080130024008801b002e2e843a084790f051c462ac81d903aa1dc439783251d0e39f417082430ebe1c443a7473d8b8a1c4a39cc7390ed91cce1a281d5042e0c2c3d48733058e38943b6473383ae075450287328e730c2c74146ff8dfe343a39bc27d1c3d1c0e6458257163d199626d84cd03b2075412186651bd51bee5608ab507562b3a313c4ab09ab0ffc26041cf8e7a1ce426a828f0e8e1cdc19382f703b207540e78e870486029c3a144d58e721cf43a38737064e135424887330616179c1a383fd0ca6195458686190e1a1bec3138be70e051c36008801b011e2dfc08d81851b3a068a26ac7390e8e135439b8787064e0bdc0eb81d903aa0c2c3a08d41068e029c329824316262c343864737860a1cda26ac4db09aa15a40eb8011002e03dc3a4873b95461cea3a7c0a70e811d1e39e8776860b0b1c182470d8bb61c323a1c7870e83120c5d0473d8e7a1ce41a483050e651cf674581668e731bcc07c8739042d1cee52b825514c51c1618883c28e071c144c782770ec51bee37d870318bd1cde168872e842f002400b873d0e6e085a39cc7390e751cf60ec81d50e76085c19282428e7707640ea831f0486059a39cc0f90012005c06087379d0e030a396c30b090606c2395c48b17a11c8638987508e3b1a1c38cccc10ca51c4e1a285e0858315fc160471185ae0b443a7470f83ae07640e78d1104cd1c2e1fe83cc8ba70cbc2e9470599421c72381c5a90e091c062448bd08dff194c5898b0d0bb51bae23e858518451ba65bd8e428dcf16742438c568dc71864644423b9cf2291411e823a8ab30ca41958559051e1d0a11dc23b1475196659283468c8b0c2c2b8463986162cea313c55903ae0d0c18583470ca619545898b0d0c32176c37d8dcd0e31176e6458dfb163d15c624d8479068e2e843298659014e2c4c32881bd096e032c1f481148ab30cb4194871289bf126c73042c1825a2c62147c1d703b20d0414742338932176210bc7771d021bca0e7c7490e7e09bc3bb41678e66059c10b81cf067a156473f86f282cf08cc0e7833d067e0c9c0b3870d0e221c4c387822104fa0c3c38582c10df60b2c32486390ae10b0617181d703aa28120b3c233039e0cf40b382c10dfe1cda160c16709be073c19382c10bb609c431387388bb71ba437386e30b522e920b3c4df0e02059c160c73b04e21baa0b3c1cf094e137c3808327068a1c0c37486e70b520b3413e89cb0db219142ed82c1057e059c28747038e0209c439f4701839e0cf40eb81d50e560b8c50244df8466073c19e84df0e6e1bfc396872a8dff0cf43a1874104fa0c9c380815f05961bfc3228c7c8dff0cf43a182cb04fa0c3c31d8571826e0a5a26fc1cf0ae21c8426f8b0f0ec1137e00d8011067e05ec26f84d50b660c9c37f87030b52057c54446ff84fa272c313c6270dfd1c8639685710e421cba396c08f1a511c860e783270e421cb22b8c1cf064e129c31281bd067a136c26a81d70ae22a8a394c56701b23352390c27d13961ca230fc61f18a508ce0e7833f064e075c0ea8e890bba08cc39c870d0e761cf42d48cbf0db61ca4323899d0692281437f42339d12137c0e784d50b660cfc19e85dd0e420d243b6849903aa1d6c2d4830f059a33641198ad48e431c843b387470eba1d523b4c30f0b951d761878709894e172e1108cd8842f0b7410b459b896a2df471d455989aa133429982dd060b024c52041cf839e07640ed831f0605073e0e7834b1695073e39f834d0b96073c26684df03aa0c1418d87a90eba1cb4242859b1cf62cfc2ac87088ebb137c10b8e130012075400b8e890e12024c0604709847a08ec52445cb83b2076c181834b14821cca2acc0a716061b42147c0e704c9073e5a5831b099a137c0ea8559039e1cb439a87290b36161c2e541cf86360d2c26d81d70012076426f81d5002e085c7468e13039e03040888aa915322a84568826514c20a3c12987408b971da454d45598636075c004801b03aa172c39c8729042a) (q (ReplayFast.packedGroup 6 0x301c353446388ca118a3fec585083d17661f783f113e50e9e2ec83a70ace32fc49e47ab865e1ea619c8e3e874f32fc4d1407d85c2078c03e83a68f2f05d43cb44cf8746135c26785b28e1f0bfc6dd8a4c839312b41a081c9038e05dc38747a587de0fc44e747a387e222623cec175192d1e5e0b7801e8f2b32fc2d482cd18cd1e4e526830280ff007c03f8ce08f1b0fac3fe478b878a215a3c4c8db10ad1e1e034801e89fb16a45e98cbe856313f464982b08aef078c59c82470b9a35d215ac2f1121505ae0b582b50001104e2bb812708251e0e2a9854d039d1e0668686868efb2d8c14247798b6a2b2c3bbc5a9138d1dce24c8c848ee30c440d9418580be06123b3ce6b17991d965b18b268ec32d5c63f475f9b0235b4677857f0a860fa46a64757987e370a2fdc49b0bf6276a359c4a3109d1a4e0f18b06869f1acc34940dd869e03720a0c34f02811be61a78dec80030d3c00045f1869e17c2349c34f0d25130e1a784c2884f0e0c2134459890a31d21f1cb2903010f1637c83e282170fbc22c40fd878a03f40858ce88e9b2d6c34f47458b52222239acb0d1aad1cae1a08bdd038e05b438747278ace0fac63c472398da2dec604471f87d6183e2b38e288bf312dc353865b10910ae619d8b13161a0ae432445e9861a31645828e5486ab383c1aa8c8a875f121430b86c714262c5215bc48306761d0415b8dfc86ab0d3c2c3805119322cfc6c186d1023a04ec2fc816b0cea17a43074353875e2e421a7c34f093211e41aa835317150d3e1a787a48afb103c2be471b83ea37ca38bc13705b22cca386c3071ca91c1e1b183fb1c9a0f22380c09b03463654019801e8df317dc36e88da8d47056c0df41db83b6191c35146f5861a3952377c0e301be007a374c4770dd22dba351c6db18bd1a6e1fe8bd08d232c7c1ec8c8a85832c5c30c8dbf05822c8a33dc4a917d50da62c9801f06d210a232cc4850cb119c61688e668cd316d456544d5825a1d5a20dc65310910d463588b7e869f106c1a8871706a20d3c1ff8669095613542ce87950ece1e321a8c6710cf60d3c25584dd0cd20d441a984a30d221d3446d85670db61b7432385f707ce032c34d815b0ee616a4168825305851a46251834f0956137424287610db2236c62d87448cf719c420d8727094619a4197834f07fe106c1aa8353090a19e433d86d90da23284696871f17ce1c6a338c41b0e4613562458627069f19a41a783e907f219c426a8788869f1bd41a7841b0d461a42372c3671a051a8e3958669069e1a8c380878a8d4731dc30c86550d0e1dca348c6e50e561be21e8c5b50e690d3e1e8834e8b770d8c351857f1a9a39342a18d6917810f461e8848717a216ec334841b0e3e121437745bb97ce0f4624286910cd20cbc20d86ef0b76128c39183d10f2e358c168876487a319a43c68707198e358c0b983d08b7719a4197830d06aa0d4c33e86790ca61b1c36c83470b8e16ec66446ef865e0d541a9849f0cf21dc2348c6910cd20cbc18682db18060d1a348c669065e1a4416d8e671ac62cf42428b350f021e5c2a180a71af51a463348691090a37541aa83530dda194c33e84a30f191a46242866905b61966197830d09b20b0432c434f88360d3c37246698cd219c43bc86f50bba19a434886f9069f12ac2ce834f0ddd1a463bc85dd0f561bd425583ff0b3a1a44251834f0f191a4618c83ff0dea12ac2ce86908cd31c3433487ab0ebe0d3e242834f06aa31ac2c28bc48ebf1bd4255859d0f391d5e2ca8b188e1b17743bc46f588361c8a334c41b07d20fe43bc87930f120d3c1a883530e461fcc0658483015a0ecc334866f09460f8226ac34f06a631dc24187568837106c2ee8779083613543c486f5094e122c3478b7f0f4632ec3af830b0db21c343b0847f0f391bd626a83f90f1119c61ff86f489ab1ddc254841b0ce2122c26a86f48eef129c3d18cbb0efa1b62376c2db1a9d19c607c83a5094e0d441a986ed0eee1e4c1f086710efb120c3b04777819e1e4a3b8c6d919411db61868d0e8d231a443ce46ed8f261e241f686f48d230d541a9847d0cfa3792347c4891731118604881a288371eac348841b094e1db41f483f907fe12141aa835308c21a3c31085f70ee21df46e186ec8ee30d441a983e1019e1bd23b6cbe70f45106e3ce84a708351d9e1a783550b0a11f45e28d2c883711f420d469189420d541a885a708761a2c36d8cba88370d3c1aa83530b0a106c34847638ec6034406688a28ec7257c067887a8e9300f400f470396262c3438144598e921164600401980322df4382476186a60d5433c475f8c3219543438617161a0cbc65089c68d4712346c18b23025a1b446c586a28ebb0c346a98d5a8eb7122c2e84755807611740a9475188ee31cc65f474f893212da3a4c33907de1d1e2b38bf681df03bc69d401988ea00623a1c0e704d100260048d1480ff002403f4537801214da005c00900151cfe0048d8c8c57002431540bb801202ea389c0091779178e00485e28e1f00245884179801205e22c9c00915c91636004859289c3002452741f5801216320e7c00909c1007e004801e82cf015c0fa401b87f6046a004c01b0012059a00dc7770e26006c0e7870e8e7b0ffc08d47398916189a39ac5ab1595002611880088e6716a456547318b4e2b2a397cc6919751c961a0894e8a83) (ReplayFast.packedGroup 6 0x215c34e8497054d1c7e43d8d0912891c5e5868789106508be3d2822e8e0f000c40f466586721c9a27ec33509f918de2468706854f11d43a541a7854e03e40d341f787d607da30fc3110e2d17662ec89ca8c1f0c8466143d188660f421e3c363078d167e029877883f708240fd457985ba157a2b5cbb3044a0cf418e876287a7128c1e94521865a18da28ec4790cc90a5614a8e630a390e3e167838e852b30a414a435d892e0d7228ec29509db27541f589dc899b342c48844b3866e24f2200c49914290cae1108400852b0a54259832b12a6125c23c84b70d4e196c49f432b8656213423c860e896711d414a84b309da20c424c84cd096d13b6195885689670a5423a84970e9612cc41984cd85b6357a259c4750e3d0cae19582db09721a9c1858d50871f0c2c7114295852a251c4e7849708f20e9a14ac475052a252424b84b30d3a2c341c7429588ea0a5419c87468823138459c4401862a09f430f43a78672159c5dc438f89321ea41d34353997e20a2153c95104e2246214accfb13450a0e40085470fb908be3c687fa83cf0e8411741a79a3609d4477418f8622063a029c1e700a63914257840119b635145ed81a717920cf4112831d16ee1d9470841e79c8a014c19e831d095e0a0c70182dd03ce0a54112829904861d9c73742839c8a014c25782a705060a545d94283854e3914029833d044a0c745d983031132005400382831792030c1a942a79c8a014c5d981e79c8a014c19e831d104a079a102ccfb0f6106be2dc8af280bf00e41b54053835e014c3e9403580be00d404b41f58af21e4a0d7c1af1c8a081418e81f4840b100472281af069203cc72282dd05c612b40e3817716d613b415385550abe0e3a0fac34d067e03ca0d7c4011c8a0c7425781af08220824102834d05fe2f6c12241af88023914029831d095e104423c849901ea13345ed85df168607d425a869f0c3214741a68c1305fa0bfc0538d99035e04b40d587ae8a3b0b8c16e82030f5e2abc12341f586c607d2208c05301ea1cec3f1438f80a637cc3d78155071d02de05b856a8803014c257840113962af21c7c62d14f10a9e6f98df9054e05421b2c365071d08a65ef8d0283b3076429941f7892e3232068ca4d048502fe65f883c816f08a46bc4053895e391402980bf01a2069c6a280b719fe019c5e68bdb16ed02de2578e4500a602fc06881a719b63514112831d0bbe2f6c4808b77082202dc3cb8b63179a01a428e8450834f2e443bf852119b6089418e85df16c22f6c5b18b4312022ddc122859f08220b8c0fb80b71cd2164c3cb81a681a3391402980bf19b6351419e8225063a12bc66f80d116ba2f245728e110efa219a068c31d19be2e443bf85211b4e100450b40bf81a2391402984af17b62ddc05f8bb303920a565ed8b77044a0cf470880bf063a09142ef8b611ab207b4101877f179222644a740d19c8a014c257829517660cf4112831d0bbe10044a780d116ba2f2444c82991c31226619e8225063a0ba41428b6319fe38444ae429580a6079e722878f01d20724256833d038e089418e84af0bbe10044a787150b9e154c2048441052a371c0f3838c903f001c0f2881e8e2b089418e87148b9f173c2a68c4090cf0cf4112894f0bbd209611281c9082202fc3b182e88e1f01945ce40d197222a3c50b405b81a2219a029c0531c8a0c7402d80f311ae2dac256833f1afa085c387834d0ec70a64121405b9c8a1e3c029847900b518ae4128c6b104117ee67d88cc8a7313c471641d986e6145c228405b83b2016a272c393071a13d45e143c1814214e210bc33f1a8a0ba41a641dd89922d9a02dc05b0bf621aa02dc8bd0c46218a029ce45063a014c1a6833f01e60bfc17e84af0bbe03d46cc81dd0802155412284ef06fe081402d41dd81e6285c04a84e50aaa09140ee82170781139627283c0844f089c0524035807200d4214405f80be018c64741f583ea0dcc297839089db0c74256878f1b76071c0bb8b6b149a18aa080ca65020228aa272c3f107de213444c8277135911763088e6b08b90f063b18a5c80a7014c079805309da39141a482dd063a12bc25684011ac235f411380a1159e09241e0846e80a713b4257840109de08241c485df01ea15545628ac309ca2a7c52f8053158d13b6722834909da03cc55e810514bd13b618e84ad0f1e071c0bb84ed011a083c38781790136090a38acb770e2a091222ec45d02f52c0e01c8b5e960321644308dd310712b96112831d19362dda0c1c18314492ad655a887a95bf1e3c722421787de39b47398991042e26fa36bc4c50dad2b5661e824695a30cf418e8b910efe2b445b18b610a221b12568c33d044a07fc5c8800f0ef92b3e14a8302956b042c4514aa9881e0a546c381ce8c831904353493d81b224f21aec4b506ba1a72551cc0916fa34ea550c48f18392a661c58039072527ae18582db13d52a262918517072529de0a38df694af1024225806d17d5293e13988c0927f0c2c49f49b9997e26e249fce55127d292665f89c28e2712443894a3b9476389a1f0c49707320fac1f04a41825a37e251dc6190d3e3022509c3ef132103f623c80fc8f6b12647284725844a1c923d7c7af0f6a04dc3f749cb900e0fac401499d90120fac402493d893632a2485c53d119702841d1484f85a6232a40fc28509a22fca40dc32f0d3a))) (q (ReplayFast.packedGroup 6 0x259c4fc833b0732159c06c867311ca0fa46714007844a0cf466f8ae50486253c0038707050a2d8c67f443d865e35ba161c49f127d00de0d0808f006d0ab629e86c485270c3c11082928547327c06385931b2d076e0708d00837f23944e481db037e27144f48cdb12ce0b7c18f808f16162d3417e88a90b5234e462f8a0b0db61b7c3458629087a283c156808f14060a8c06c86a2837f217447281db138a27a44e48b0b18360cfc4b382d30b5222a462f815f0db61b7c32386290586094c0df41db83b62392384c33d1269076e4e289e903b624cc4cd830f063e337c5a6896713921c2445441db93362174499830f139216a40ed89670442280c2518cd883b716445078e0903b622a22fec6d517121d0a2c7c3fb19cd149616585fc864708842518686855b0c8c156821d042a163c28d85251b1e2e7a49cc9430f3224e22fec2d912e90bbe17785fc940316546f946858bd61a1447e4713826605aa2a8c5510e2527161a285e6918f120c16a4159887a0564463460f812206a2208c5b5138a2b2a149c5670525050e112841080fb0b8403e81430c1d1cd605984e10f2e01dc0d445db8e6a176a47ec31111f9276e4f88ca50bd5216e67c8bb08823070c1a080e702da05c442684e1188901f6112807d0821215617f82fd05c236620e9c1d103a61922189c2cd0625214e0ad8689893e169c5978b7918d910d624f85a70d122cba1f3c43507cd21462f58ca518a5212e04d80f68ffb10143fe4847882e06d2418c6810bd5004e6298405002509462d482cd0d0e09f41284817890e10aa3c5c319165503566d880d48f03215442446939b26332215bc2b710b91a1e1888cd8856f0adc2ee8686823b120c6fe40d59c1e322c62f811d01aa16a40b546878d2620cc3438653161a1e22349c69310a2212c3db832f1cce0b44421472d8b521e02349cc4f1032210c42a86868cb32b2c5a08ac88c630c942e88e0d184114661ca851907190ade42e8851056e18c4430842f105918c6428865910c21edc6e180ad0c2e362458985430d2620643f987150c611a4e3db89e513b620ca32cc85110c20ffc32c883301ea215c46d85670db2393c5604659989e279440c4141823a0502318c78b106512060ad867a856f214415b884b0f6e2184421832f04e609d40568e67106620b46c48e53059208942a1869310710ade15b884b10c22174421832f085e20b4240885b15c61b646e788390c62078c411448190c2313c419884b10ae1204251839911b61b6430c8b17058219e43968d5b082e216215bc81710320adc40c88431b66216a15bc65910862184240884b10ae0c3421782b7161e361441680a71066307c41846599086218442e884b10722c041648658902f214c423883b102e129c2f4478585961e1463a46bf8b561afa4e9c16302c2221222bc499066a16bc43384571a5d272e23c81f70efe27dc721869d161a2b8c4da486795c6058c43349bd8456007a4aec03b1c791e1609b8784927f058c2d78b2e84db185c30d826d0cf924f60d38d1c9217392c50644b387d612ca3bfce630efd09b6341826c9203342c3ec489985da0f0a433c5af19891dfe3bf887710ce0fc444c869490cf21dc433849908ea12c444cc69d161a2b8c3fb4867893211d4258869d161a1a7c30c886690ef07dc3bc486787860bb4650477f913221dc3bf849508ea12d434e8b0d15c626a23bfc49508ea12d434e8b0d15c611d425a869f0c3226fc37288670efe251244cc1f711311dfe073833f063a08945d98b910efe21345b18b6115ce080c6a4489988ea280439d89c690ef21dc24c847510521ec423a84b10d3a2c345718829111921de0fb8475114e34244e3486788ea1c9a40fcae3103d21360738def038520f62da873090530cec6f0481f9b6221da38cc5a71b89100638c8e5483ef07dc200885083ef07dc40f84011c12126402988289007200c67289229053200c6798922903f100444f827713690d5659f86c716260d523bdc4970e971dec15344018e961764200874b103d10063a5882908ea1002414c0530fbd1ea648587a907451d2e3a584ad09ba07da3a5c8290e962062343c84b0d0e210a414c8291c8920c643089d3109520a63a588290d3a07dc34f8619067a0ed41128d0b105920a624d8475185212da412c8750a8e22b240fc053095e03144de45db961a2c4c70785db02b636423e9c0b10f791ec61f588a28f5308b4133479381c2039400f478d8d0e22323a5ce450e961df623a876599f622323a5c74b03ed1d8e5948d590aa62cb46b284e101ca39c23a7c49b1a7d1d2e24d833d0e961a7434f8b13076a18645df82250dc91d2e24d847509691d1e08b81190066031a39dc3eb0ee51c9e1f583a683730ce40dc46618cc2130a0fbc1f712b211e419c89f30ace2eda38fc49716fa0a9a38bc567114507de0fb8703895e177a29fc53f07451b96685890c8cdf051c0a7801e83ef19bc0fb46a184ee26fa337c3eb08ea0a5667d89be83ef07dc24c805309720a543f18cf311dd0a5634f86190d3a2c3446d8d0b125507de0fb871709721a7423a8b0d0e3e236c38188a283ef0a54257833f095a1e3c0e380cb01be056c72e8179058e19bc0fb453f8a7e0c0a337c4b90d3a1a845868615032604b43378139149119be24786e483ef11d40fb869d0e9d07de586866f017e2f640fb47178e2e) (q (ReplayFast.packedGroup 6 0x3184042837301ca0d945ca43df850e00dc01180bf05760fec13c854b058a0f7c0e7858d0afa168c47381191b4e09a21efc3fb04f20b1424d837306060f7c12e8117014e11e425a869f0c3238ec67d890c87bf09a429480cb1aed0b1623c876484f3158424c827918121a745868b1f10d50aee26284c70aa109e6466882104ee21a205fc3cb017e12bc135ca010bbd098623c8dde817f12bc2f382611ce612e405f87b7092e16aa130c287006e306c31b84b90d3e186423c85fa84bf0cf472e40ef982a1a7a075c4331079036e4de81fe812f08b4135406180c2025a060c31508f206c2039c52f0a62073a036c52709a609a2011c4af0bce008c1438c1b006d008e01189cb1045008e25785e7050e00dc60d80ef0866008c2da8a87159610e455b8527153e0aec4694023850e00dc01180e7183601b2011c023050e00dc1a080ef08662c2c4268e030bfa1d0c55b850914be0154039825f158e0f7c46e407381f20d141278279153d01b601180ef08662d1c07784330dfa0a1c01b80eb01d20c6c1a28341144a2d941f1826104ba2f8c5638a9f14860134083850e80470a1c01b8c1b095e008c6eb84690bbe16546f8402381de10cc14380370682008c3548abd168e01b41f1863680db01ac03684e504d1008e0778433095e0a1c01b8341036e093c1f484b90d3a190c16282c70d52297c2ef8b47144a13bc01182250aaa3562011c04908662f2c37e81cb018229d452180250132036c303860100e6008c09c8d9f0fe90b16143803706363772077c287006e03bc704877881df21dc3bc859f1c8a0a1c01b82c515be03a40758525050e00dc2598c1b01dd12ce2598e728a4b37e42d7877c81df12e434f8b170c3218ac07788df19ee34ec45d40ef8faa03bc3e842c5895a0a1c01b8e450b3e14943c780e901d60b1431b8abc858b19bc162477d828e007a31bce73093218dc23c84b50d3e18643ef8c5d101514965008e450b3e0fa4143803709721a7c30c8c1b0ef902fe34f86190d3a2c3405f89b908e63174292477d88f2208c2fdc77d027217ea3bec1b1062a33ec458474381ce0d04293874309a709945b18b610a3e134a2e7c225064222ba2d7c409171d12ce2e784990b5d0a560b48a90806f06843be803708ea12cc14a477d806e0d743be477f8d3e395a19bc119022e01dc05d40379c8a21e442a81a10efe1c0c01b8079961e27ca01bc2df00f211e419b849b1a2612d406c892b0d3e186434e8b13062a38ec0d880a7006d05060a081ba8eff21540d084790efd21e642a81a110f2036423c849b096a1a7458689bf1a1202fa43cc33708f2344a3bfc33714721dfc6894873801206a23ccc7990f8d21560d0835d067211e438b8bb68f3312647368cee8f07045c643811a8eff036440347138db2236a0eacb0f13b906f673687c682670c2c23c832d093630240998c5103aa0a8434f80d701a60b4430c8713036504f630c87988037024400d4037825a00da099c479065a126c34e869f1626186457e81bd15fe37f409e813301b91a660de814180a205040d841a188f21e0a01bc2df063606ec0de815b0196068401b807701060c0434c8b9482cb126c5898b0d1c162bf40de8b1f174213640b283d90efd1e6618a8e3b01521c4e0d8802b0e251e0e67d8944822b02f408a477f805603721aec35d075e24ec4a8833f161623023bbc8390efe2622268c4d11c391c9647f89891776267a2bdc57b05091c1e05680ab11e91bae678897a8d8b09c447f463799e62bda2e7c3ef0b7727fc6ea8a068b5f204c551880a8b5733cc416443b99e624921edc479080a0f6c1e9c3d3087515de2cf8479042d154e1698cbc86bb154c23c835c8aa711e414a452599f62412158c2d105610b1624882c4879716d41dac36915950ebe1a28e4486d3169c3bb42c58b2a383420482c5170d0af61fd85ba856316ac37542a5892a332a019c03317c5085e7218b530d3907e62d78ae30d1a34f20f8c3371939071e24283af167a2ab45d041bf891a0da20bbc36317820e741e58df50c6d04960028bf0810b021c03d801e80f3005c17f83250699001e0df8007024a179a003c085000e061c0df85e711ca0c940f182dd0aee0ac405c817704fe01e20bbc2dd1b320bfc585407982a638342ca85771922138414080790f0607e465a4085837e02140bb8225189a1c940e18b631c2d05de00381c702ee25d20e3c007054a021419e81bf044a071c3cc88a8838f26cc4458483076a2dd2042c085133505de13b887e810b06fc1528007064a14943628707067e12b43c78217038e36ec06f815b02ee05e427081e5010a091c12185530b9e087c554852f043207c41888873139209f415e47078a4a1c1c49c88788e0f272418888b70f32185c5c9889c8d8b001c5078591139118c60018150854b27a4003832f13f2231c4cd40078bce001c0df81258aaa02f41238b4318260a9400d4007837e179c15b8007161221544724007837e0c942f382b7000e02e40928631044a0cf466f824503da1a8e2628b611ad518c647281bf16622d3c19388a91406259c4e4899b094e236c36d864704a104960df8325047e0904318833d19be253c56880e5022213845d38125034518c647282e3043b023c10a821d0a362e7c03581a88823123c3184007837e0c942f382b7000e179c15b86a31a8a1042351c8a91406) (ReplayFast.packedGroup 6 0x175c36c86dd162e17dc2e4828307ca159c1f087e081d3004c0b88779019208d206dcd450ef10326009806d02e2008c3bc81c5019209b420484ad02e6113403480f11be60e7c04d84f9079d032620484ad02e611341a080c900d203a406d426d881212b40b9844d17d6148c5d7839d0e3508d6256817317d61024226848f087e148c2d984d7074602840e2411d99de11e43f587e9016233b408e4223861e0cbc11a835a83f3008c3f884bd0ffd074646189be82e30f4403680e68227148c5fe40e78fee26fc678890c81c7284c3f840db8b2637da036c0db02e201b4089801301c626c4217890881b7036c1ae86e900d9036e24a817100da11dc089802301ce036c11181f911e2074448241f9892a11dc5dd854701621b3c3358cfd03f225ba111c49508ee25b40fccc2f07d204620e8c3eb185d05c603681710ea20d720b8c17100da044c00980e3004613740e1849302b607440b688fa83a305b41f1898682e301b40b8850f06b905c603680e701b62b8c36f8651092a11dc0b8406d8026038c0e889c703a2044c00980e3054a01b423c8495136a251439389be80db26a403689cc83a3044c00980e300460f4423c8499066a1c740fc835d04fa09b415382cd0b5232fc343816d0db21b6c36e815b0c32191c2fb86a9057e032c02b81d111da199449341d183a20c440588223044206d437c895b0cce0dc41f042a792421da44ab426d922a1da44a641f98386056c0b6899900da25f2071c1c501c6037c2c9817308c105c608c83e9096105b6166827d09f901b60e1816d02e2036c18f880d169a01b2089c7030226004c05d835d095e07e419c85e71a8a0c7c5258b4d04661b644e381b9116907e600980bb06ba12bc2f3831f169a234c57186d9037222e2089c01301760ebc4a8831f169a004c46080bb89ba070c05a846902e205b40df402f90121f943328804802700bc0098499087633c44974013805e004c405402f802600bc24c8a3b0176008c6a287e90dd623ca05dc0230176044c47d8cf11319044e24c802319e623dc1ed88f081771494407402f802611cc017813f05ae1362017c30b004600bc13a840111e100be185802308021f9a009c0bb06ba004c0178d450226270449689fd06462582089c01308f2044c1b0832a8227004c05d802f08f21c64272402f86ba044c01784b9129500be1ae802f059207e2017ccf505fa05cc0e2847909b204b4095802f0345044e1ae811309a6252a089c113125a09bc4b04113822607e6483826f1281044e5718b050e1902ee009802301b6039c24c8479096602ec08c811307d2029c25b8b7d0ee102ee4b8898b0e762612009c01306ba020e71386190efd00be04186ee802711cc06d80e70932004c259802f04da07e2009c1c302da05c4378849901ce036c23980230176004c1d3839b07a6389c30c86550d3e1c3415389ba87a7008c47d874b13190e9e239839b130e26c409f86f2873711cc34a869f0c323804089436186c227fc24a83eb074e258a1b0c49501b6039c08c83e909621a745868ae313850cae4f7891f004626141958955052626ba195c49501b6039c4d7811915c60fa464141f99a8a008c4c3898d0e7625ca017c49903f20cac277802f07d62144495402f827e00bc4a983390cfd00be09f84050622256419c88db0db21b6c30c86811a0a106434589f10dfe10741cd83d30b06162c01783608657036c073826d8232044c1f480a709622df44f841f9880a1264011835d01b6070c073815b02320fa4258869f03f234144b7839912d9004e00984990a12008c13687ab0a9614a41f5891113460cac4a4454b939e26844878323128d14a624c84b10afa1a7c4a3855111d51426011826d0de2274448a89d918a60fac676426d86ba1bc44be40138a96008c294813f080a1254009857d0a12273c488826d18a5142601185090a5115f625883a70d3e273c48885518c32314a009c94711d6004c4a4454b804614a424a81c302b607e44d089a30026240a294c49512f60f6c4b54525892a1f9c1ed87ec86c30d842d686608a1f0b3435f43c9827e1b6436f86190d02341432889f1083a0e5c25880a706be0fa41e4450991b620c436c44ef896220c434f44e5896635144b1849912ca25141ed895e8973275c25c871289a7244c4eb89df05262692263c27d059a1a1225cc91303722692259c0db0386039c0b8816d017702ec089443991061cec44941498292022c0d543db8b522b8c34683da87c72d5462c4337816a0cdc07280bb199a007a011c287006e008c2578cdb0bcd0ae648d87d91b86243a0b2c49b08f2206c25b80fd065a05940e882b887bf02540d443658c4624aa162c0ad015621ba15dc43117e6146c1c940db838605c40b680e70682020c04780da80db070c07383410226036c2fe806d007e0e4213cccf5079509ae48087fa80473914011826b050e00dc3818e03067a0c84112876284d7008c075859e83ef04b406040238046272c0fb826181d616d4399883e83b7103453b40bf8a320e5429984f309e23532011c1db050e00dc05f80b5004609840bf85ed04d502d611580e1073e02d4052426b87f6021408c811b01ca02ea130c4af04d6076e1e584af0bce177c15d8287006e306c01181db0daa347c13480cb04c20b120edc0bf07f60a1c01b8c1b067a0c6c011827903b60f7c180827f051e))))) (q (q (q (ReplayFast.packedGroup 6 0x50c0e340d78002000c0a1889500020c4400181430802223200dc0bd00350356669864111f9000e06a80d701aa068419c84990002000c04884790e2e08cc36f8651096203761f487b1023602f444f40d59c8a035404880dd161e26fc0b6815b11ba0b8c30740dd893611e44af8945037e05b46568e4081ab126406a8e4501ba0ce4070871704661b6c323833904a22232070c001063a35145a688e281bb000418e887b1a8a2d3445f40d581aa0ce419a894481ab000424a8311012211e465086d90dbe186432884b107d2046408d80a7017202cc0da812d01aa068a06bc1a1006e2c3c4c840d58bc634aa04cc49908f22c82015c479093200040a184b50d3e186434e8b0d162633ec127818701f21d9419d8e0f1976322c3b589a90056271c09989771542270a015cb0d18be2c7c589849908f20c4404187711c82074c04c802b02620354069c0dd07ba035c069867d0be210dc2b9840680db089419e831d19be336c24784110b9a253c568806d01c203942c9842a824711f43fe411d893e219a074c47f1b9102fe61482b6811f02e42e74079846201e201bc287006d01b6094857a8027061c4e5400382860d72000c08f093601e400184790046000447f8b6f0da2194403684b68003000403c89368003004c0478001063e01e44958001093601e40018479161e01b449888ef017e12da009c079002611e4721869d161a0472001c00308f2004c03c80e910e9047665d887480a3386c1aa40038046004c000800300a102fe34e8cdf0bb5023e03c801310e901e605f8079011e11e424d85d9096e1a7c30c8d0b100502fe03c808f08f2014419d8217017e33dc30b8619161a1a7c65f81d0817f11e424d8807101e06fc0fb8df880f3004c00080510046000c04780791a160a2c660861680f3008c05f831500f20a2c38482a4817f11e424d8989023a342a001c003017d03f6048836304da0e3473a8394817f02441fd80bf02ee0b8c057858e817f0fec1b180be80070c7c07e82e319be000c10e411d837e2642047c0130f32000402880130046220418a8499011e22b418f811d19be21ec2e5888c823b004c435408f885e0af444f403d95c22b4a001c08f063e136c0f78005000600f468c40fd8122136c1b183fb01df1464299839480a3014449780510106008c47f40e986ca1f7a073c31108e604fc05440db83d2302c0d540b190e606aa057c09110e60832033c067057502a624d80ef09690146074849b016210cc0c380db061e11e425a80830d3a1a7c3cd8b130c3233ec7078c8b036606c402880a9015e04c40b540db81d202c421981870046126c23c875913260cec25a8cfb1a260a8434f8051027902c606d80e7093611d4058859a81cf036c00980231102229c00988a5002630e44ed40db8046036c23c801301ce05c424d84b501061a7c58b8b3f1419039e23c888109360c5425a869f162e267c636899281b7036c073849b08f212d4041869d161a32ec50440e781b611e400988a50002004c2c4849901ce1e5444440e78b120c7c26384050bd6221434084910b4e0f2435e85c119ba207a06dc013004622040118479093612d434e8b0d1976265a036c92307d624aa000c0db0026000407e822f093211e407384b70d3e186413581bd00d903f600080db0026008c091832d01fa047440087dd0d4a350208ec0130002036c091849b01fa047423c81650bf1047601187d70fd60fac08e412388f2126409182c51bfa186434f88c30f4612da091c49908f2008c3df87bd0f8a048a0dec4790c4505960ea841a81b7000406d891913ba33c43ff40e790da224c67887c081b7000407380fd08f2036c01187f103f208d43bc40e788f2004c01181bd1102126425b869f0d4e186432d8aff1bfa088c43a40db8026036c07e87df01ce09bc3f140e7849e03f401187f102ca039a06dc479004606f4440849901b612da0eacb13161a1a420c7c30b065e0a0a091c4b70d3e1a9c32d86191bfa088c57f400180020a9c09181d512a1000607c818f082a048c153824f08f2126c25a869f0c321a74589802313021dd448c87711c8204ec098833b176e34bc7078c8b0152014406e800107ba341421b85730bdd0a9e009812311290a964af877b12b10a2e4da89bf0e3e1b92141c2d70ae109b6048836307f637e41c683750b2508d616b8a4109b1048e11a8479065a126c25a86a70cb6217c0118122846b004c0e3c0231b7a22020dfc6170c322c4c586869f0d2212da0c7c18f13c6063c23c80230026225424d84b50d3e1864713898082cb0c2c38681650ca5063e074830b08f20cb424d851d054212d4163815b0d3e186460281b081d3004c074801302e311e40b8818e81b71a7c353865b01b5063e25a8497010622820b8c69f0c32389c452412389360cb428e82d112ed03a6011888081b7186471387711c82088c43840c98246055a036c4cd139d00be246846f073e06fa009c17101b6004c0b8806d0ef212b40b98beb019203a4017818f07de0fc43d282751239063e23c85a3093212dc3da869f0c3233bc15c402f8192004c0b8806d0ef203a423c8023031e12b40b98beb0b4600bc4ce822f065e38d436c8b0d162e172414183eb0fb61fac2ea828b038d00be064801302e201b43bc80e908f2008c0c784ad02e62fac2d18409089a0db424c81c5019633d43788327005e) (ReplayFast.packedGroup 6 0x189462f81bb0b46120206ac001133617745ac899e8047008c20a818702ca220406a877901ae0004250899b0eb217744cf8319090a0cec2d38ca118f61b6436f86190c52050206ac00102ca22044cd8487082a061c3ac84a9081203544c085dd133e0c6424284a706761e2c6a186250c2e1a640dd40d582ca035444041658fe205ac6a28165130105ae000899b12ee12ac3bc816b13021fcc57186d9162e00044cd85dd133e2c542a187f113220c244c48725078a1c5449d416b8fe20596000899b12ee0ca42438bd107f219c44c4415d87a225da011c0011336121c01186271101008e000899b090e264406b85dd07fe267c5f384c1063212144cb846906761cbc650857f00461b64215831d0c322c5c0968977162a06d43948543014e2d2449d41438582264a09fc98100f200044cd80c187fe2f9a011c0010afe266c4cf858507fe264c5f389970b4e008c3638b0d18be04ec44040238002266c1ff8be7132e23fc4cf83170e4a121458a8543018224ec62780b511020cec65d86df0c5234c441c8337001e008a060c00113360ffc5f38997090e36c436c8619018104ee00080dd1335008e243870b0b26008a09ac09b0222335a099c6550dd904c61128929169104be44c8d5c825312a4347411589e21932085c0ab015a22ca074c2f71821039e00082f281c7122434d40838732236c36c86dd0dbe19e42fb862901050376243862681a701a435b40c18e16029c37b8022817f34dc56540a989122f1a04cc0011335020e24f81f10ace03641f340798bc201e441e899680f301e425e88a70e5a271a03cc0010e72001a03bc1af0afe07842dc8af480a7014c47085871189014e2c28589119100de3b08c5e80472fe42168469077e130200cc4ab0e55004e6dc85c6800707ac000c0230002006401b80131c12000c4cb845712ed000e0018099106d004e00c88810152014c23c8019006e20a403b89e50eb223fc009899080ef02a424c8479000201dc07c8019006e093c4cf80bf11fe0c544c881bf0182372c0d98135025e034c69a4053803202a4440801903162602009c3170676126426f8bb70e4634bc1508d130be61a742b285630b4a05741ee85450986192c33e4001803200040098053093203a403c87770ebe23fa03cc01301063912009c019133e03a40098499003233cc47f401381d2391418f849900a611e401b859f002615542d38b49096a34bc0538ab2802711e400c80131c8620d434f80ad0c321dbc10b4017961a2b8c4bb400181ce11dc24c8019096a1a7c30c8dbf002e020c00087af19e623e45518826802f039c24c801913262a8c06e80e708ee126425a869f0c3219d418c85f31b7e2c5c59180191326105c68283a90a6a1604275807901c61d644c080170a9238a42b2834e81d300643f840e788f2126400c84b50d3e1a040548013133e03a42cf845701cd03a623c8499096a1a7c30c801902661f5c62e87ee81cf2d0c2bf80e912e102a60548019107102a623c8499096a1a74586813f15c625dc00cc479093212d434f861919121a7418880a90032000c01b80e7066a09f45db86490ac2087c626816481cf205470482608153006407c849b006e093c23c831101ce02a425a813b02621a7434f811501a72c34589833b1916383c58f8c5f03a6034a00cc0190216126423c84b50d3e186458b8c8916de126423c84b50d3a2c343dc884519e62b8c2cf882e821700dc2578001027e11e434a869d0d3e2c3430c8771014e2b8c085808316ee1fe45ed8128821704fc374813f0d2a1a745868ae30d4e196c42489aa810700dc2cf831d0e9a1a5200cc4991c8a014c23c84b50d3a1a7c586861919121dc4053820519e600641a980370b3e2ddc57185551075014e00080530b6a1cc409f4037893200dc041810b106604fe00080030b3d042e0418833027e3912041c083093200de01b8d3f06b9020e041810b10ae020c722800101f2167c09fc0371a8a20f2041c13f0106050c24c87890db21b7c30c865108f200dc03b835d096e0fa43b88e41014e04b47154143867211e43d985671ce62fda041c03706ba020c09fc3390002000c2bb40378342050c01b8881027e0ce40a1802b04661b8c36c413f828604fc0b2c0031031050e0d0813f006e050c587874f1321050e587800310ad04fe09f8ab50f8e04fe09f8143067633ac4af4143827e03340798a5e827f1f8c5878806827b202c13a892e8107020c42c41338046264467888fe82531c144db41158c321dc2070c1630f090266001809901bb008c41c40998dd2026205fc0bd0aaa0c945a440998006218403b800310ae210c0b6879502b615fc0e18b4310660a4c416407d867238c203bc00308f2004c05f800300261dcc421406d834a06a403b859280571c5c43d401793fe374c4c84003895e177c00080030056336c00d833d002e0894036807d131226441f5809880fb020c4f089c28057005c23c802b00fa26a41998001012216a463d8bb501960fa408a84ec80fb005c000800301220cb40c7864505a2037403e88d281bb391c4bc402b8056000a06bc98101ab1cb44bb401780020244001801719b6050c06e8bb3058e12bc2ef806d11021264446827d01aa229200bc0010006050c0708017112e035c43e8321110632fc5ad86d8802f0004001814301c2089423c801708722242070c0010006)) (q (ReplayFast.packedGroup 6 0x5946d981b0817704c40df800701b206cc0b2833515c61b6430c8b1703da05c466d8bb3002e0c640c7827d18fe121458a8b2302d60bd40ea80bb046e06c40da82910f4107b609880d9036605940f6818f16a205dc19f8729036107b60b280d903662b8c36c8b170c3204c40df833504420c5c2428b1516460bd40dc857f04f6005c18d82af025a08f40da4131800e179206cc0d902e204c40d786f103621cb40b2413181b2097c0b840d98262032c0e281b101b205da098c24f000204c40038501036235142f24131801609cc0d78d4503621404127800081cb000c00540a585b2005a047c22b1a0202941328b6116c60ab200dc33d0bba0c741128bb30036023c121820f040632bc0988266811f03045d9801b05c6306c0aa831d067a177405e80e50212023c27883ff01260e52072cbb300360b8c05e81e90182306c0aa8225063a313c19e8245041e080c13280e506062e740c4408f83d2313c2ab853b0a221c3c08881888037023c1ff833d044a1a8c18e80c119b608bc048801b01720a2c6e3879303da019c1c68841048a14dc133428b844a07fc6f78c430345023e19e82250d462ecc2ee82e91652023c2b580bd15d219346ac40c181820f2a144c5a70e89081610289d3136100de43588df006e23a2141c587050502be1178091015e0462141c589141909be09b8139132909b664c801684d7122c0034259802622e42a388e884a3153c0218b18846b04dc00b423385ba0aaa117c0910e79088e0b08be8843f237461b886a81530ff4054421d88561ae43ad421788ca305a109c2db109d08366ea89ec840b274c0af889a831329d45128189150d03ae0758a08810722544ee84a5002625444ee889513ce120c04141f988ce19da0fbc46316fd05b62448c951971004e00989f707a226d2009c01303d205b40fb89fb136a0c6416985a9189227d416086d918b627ca0fbc16d026617744ea4133826627ec0b681f7002607a416d832f0dda18e432989f5161a07e4664845505aa136426a801683f316a44da413383ee004c0f4816d1baa27d4160813283ef07dc4fb401383f226d40b683d113ee35142ee889f13f6004c0a089f483ef0c2c24f85a703ee0b444da41f983f2005c4ea89b505a223641708aa683f30a1c0fc816d13aa08142ee89fb1a8a227c70d89b4840b27544da89f704fa11ec44f82cd02da3a145fd405186b201420fcc017068a212432a86191c4e27d44ea89b503f2005c13e82d106161c3432984bd0f0209644fb889f0de225620fccdad11b1004e242831918d616143638013161a27dc6588d45113d06fe00381bc801706fc00588130bba1ffc0fc82050fee16a40fb84a3100d08160df800b1026177418587fe83f30b443fb41f7865e1a4a005c00b02bb17142f0400b8016005c2c381f90f6e0b6409b848519561fda005c00b101607dc3e381f90f6e06fc5fd815b02ba1fda005c7f7037e0c642428205101e002c58c857f0b8e1b1c5868c5b100d002e0df81f70f8e08144078409090e1fcc19f84ab029e002c050846e840b07e40df81f70f8e121c18c848517f61fcc0328433002606042bf811f024e10aa0fcc1f70f8e0cfc0fc8b09002d07e60fb87c70fee35144078319090a161c00940d782be161c06b41f7837e07e43ff81f70bba204a0fcc72d0fed035e186876d0a42035c32a41f7837e07dc4058141101e36cc3fb41f7863231b43638b0d19621fda0f8c6b1098107be22184cf08dd07ae01f811a82bb0b4c2d483350b0a154c62482ef0d7504ae0b781450255050e1e3846b061104fe412889e8277142c2ee81be81c705840b1888c81af115465140d5890a0c4a04cc2f91b6901861048060802f026400b899f01aa17744c040d58132035444080d7107225dc1948017133e122c0ae89970de22dfc0e2893b07d2032c07187f107fa26446b9898881c7035444080d7107205740f840d785b6035c1a2818705ce264c0c38a7281af026406a88810956008c41c82db01ae1fc4197868f1cce262206bc345027d005e18c80e3132e0354440809901ae26045fd815b002e1a244c9401781c6265c06a88810632050c4c4813b0fe20f0c00b86168287026406a888109560c2206bc0d7107207ac071c0d71072171406a8881013225dc19a80e313022fec2d48dd5159607745f089930886121c68b40e381ae20e404c82cf071e18e40a1865481af035444080d70fe207bc4c080e303e3265c37882731275038e0f780e3130107be04c80d511020c6401189931a8a2fec429899681c7008c4c982b112ed035e06b80231325035e23e80d713020c3404c80d5110225dc627893b066201e40e280cb1322038c25185671312236c1cc86d90ce6186458b86791b42211c59140d781aa220404c84ab1a8a2fec1ff899702b6167421a899281ab035406b41eb9bb6265a000c0011a95001e000800683d3000415b41e180020fda0eac00112d1074e000828883a300045c141c780020fca0dfc001102106f60008a10837700041fa41b38002283a0d8c001115106be00089e88343000442e418f800224ca0c5c00111c905de0008a0282e300044b3416d800227e20b5c0011415059600089c881ab05ac41c80231326059406a899682d705940c381b7132e25dc2da817f05290596000899b0bba00044cf899b0282264c2af821282830cec25382c10db2) (q (ReplayFast.packedGroup 6 0x157c0878aed07021962087c35715f102d600c82df002d022e1bf837b18310066048808b000202d400c88d5149e002a05ac3cb0002043c0488129058e02d40538895065e04bc3a087c2825f399c43240b58252290c05a87c1015a224205ac129016a002a035c0c500d5043e0c8810f025e1de20c8c091021e002c3bc87310b4631ec06789dc825f0b1c2e9410f800206741638197025201c40c889d513ba02b406783ed021e18243058b130c3204ba0c8c4a91a9e194c5868d4318be085c2d18190832f0244005418f890e340c254838506f6063a0c8c37f08a1063e10b844c8317279c00b88950f4226a203cc07916b905b61fe816c82fb0c6c119402980520782019c111006505de2218412815f02bc71c40b981721cd20b8c0a10f5103f61fd80fc82d7085c6fb400f801e18c20a9c1250106054a0b4c239051900be2048a5717d605bc01740bf817e2a1a0b2c225063a0cf418140cd8a7e11ba02dc0cd00b6218a066c0cd019e22f2091ce650246161423e82ed0d061b3209fc3bb175d01ae2ae806b026f04fc522412197aa2dfa07dcbd10001008e0048182800f001c1ff8022816306ac0c181e8814b068c030402380460484052800700e209ac5e884c10952177407d80b1026d03ee0be80fb026f02440f440fb82ca2a1c4f58136814b0484011800702d202941c380fb0dcd034627080d081f704840b480a500461654003838703d201c41358217085204b407d41698122008a090ccb3000d0296003802303d2004c2ee80a517ce16d432c40a5800e2f9c241807104d615fc2ca8017046a02941888bd11c82186c30a863d03220a5c09b82f1118d03ee0098017014a120c0cb8e40816312740b2402380460e5405880fb1cea046207dc00704d62dfa058c0230719020e00a800f01ed008e0b481190046046c1358325017a13fa011c023010638342ca854d016232441de828100e502c601180b101f62a9a041c0230162020c1d88aa680f302e403c4083800e008c058826b17a20c9409080b9010502c6058811a8243001c1358bd100460c9408d80b3017a07a40c1842502a217440078121048208fc07b894f04c60852011c0230235020e0f2807997560492011c26b00462d0c19284ff0172001c2ee8119042e087403c8793028a051c173407980460c945a180b904d6001c10b821d0ba22dfc11f84ff17a217740b5814d00f2020a0b5c1f30686253a011c2c7000e09ac1928bd1023602f427f859502d205ac5bf80790232032c01189e7112a329c4d4416b85ce05a62ee800682cb278c6ed8a08826f22540b089e682670eac00940af84d6122c05740fb84262072073c0a10f0d035619a80d481cb02b448b40d98c7e193a06bc5dd0001035616985a90aa6319435e845508b502d60568132812f1c1c691406b858a1f4c3e14061831207a2018c16102be233a012c06b17120354018802502de018408d81190136156c00f406181aa00940b78031171201ac030801f0016156c6d240618062002c6d2809b01ad009600080d5171200c41c98447004a01ac04b817b002a18441ca8061173e2dfc347811b17ce04645d680c704c609746ac801b05cd0096035809702f62e6c308800101aa2e240188393088e0e540308bf304062f245bf868f17ce122c5d68b5f08ba091c07d802505ba04ec3d7862d1501009603080311712035404b806b02f62f240008b7f072a18445ea84e317e6080c5cd82e7050e009204bcb8901aa01840358b9f012e156c0e44097806200040358061173e313c6d2800a80eb0e8c29e809680c300c406a8b891bfd012610b800080630354035819d041207ec61580310a8212a42568db7181a2e745cd8d2705d20bac0038015098a082419e831b16520c0c61a825d1b4635fc1b1874680630674035812702f603542048209185613140fd824d17122a64693817900c202d41b54025942e03940128a7f14de28cc06c8ad8804b00c45168a7b14ce012401281d3088a2b5c283844915b500c603a8031004e286203ac1cd0c5e2ea430186af1866351c28380e700ea28bc2248a3481cf29a42248a7081cb2bbc54a8a7d14d628c427480d9806230c465b40d78232285c00540d58a4e2e241c9819d0412397c0fd817f1bd202ee6278000815f039c00540ab8506005a051c3ff015d000e0518302800302ec0b281a1000209dc0d8400182ca035405d81a102ee00040b888db0db2186431d81b90c3e063c2bf80d50176068422c8c75037a120c001400181aa02ec0d081650b2206cc0bb84a3066a000418881371c12002c06b85a30bae1b6430c863b08b21c140d6861f037a004c055857f063e074439040d78e660592001cb430025000606a80bb0342059400081710006002c06b85911c1206ca06bc003001606fc06a81af02ca02ec0d082cb01ae06c2000c0d5035e0c1c0b280bb03420b2c127817700021aca06ac01701ce002c00385de817703940b280bb002e09f406c81710176035400b40bb81760b840c54131868a01e206cc0bb058e059406c81b31c3e05940ad8169038606c206ac1bf01aa059206cc1bf0176059437881b101b20b7c70d801681b306bc0df86f10362129c2f481648177059406c81b30176002c57186e10cb604c40b281af01ce1c3400b413181b206cc098816b02e20d0472e416b81b206cc05d81310016315413981ae8263) (ReplayFast.packedGroup 6 0xe140df40cd819a0dec00c8aa4819b06d41bd838715d607b458185bf15d9030e27a81208173004c00583ed13b901fe204821480df03343dd405f80be066c0e1819d031e066411581bf00be08841c684f101de1c442ae8115036a06a405c806f176607c2037c11b071a06a40b78b7303f201bc07982271cee01fa05cc16f001202e401d8c2d0482030c5028e331a0201ba0ccc1c3037e017c1108395033e06640fb8bef0cb9015e02b860c80bf070c0c7819d043a08ac02f81bf043a04bc5f7807c80bf087409781a50386063c0df805f033a08ac114838a84571b5c04a86c08453112403b421d843a070c0c7819d0aba13ec0df8109184e07ec18e8ad4843b06ac0e1818f033a0e5436b821c8337070c0df812f033607dc5448221043a0e52110c0431759087636082e303f5086e100809b023100067248000842f1e7c00042158d6a000205ac0b5000100ce019800082d705ac000412982520002109cb810001083e35580008413205c000401b80360002101c2510001030606080008147028c00041f783ee00020b6c16d00010486090800083f307e400040dd81ba00020f8c1f10001080611780008283050400040a9815200020fdc351000107d63ad800083e719ec00041ed8d1e00020f5c3cd00010796313800083c31b9c00041d5963600020e8c73f000107362a7800083932c6400041c797f600020e2c7f30001070e5bf8000837f2f9c00041bd861200020ddcbd5000106e62ce8000836b12a400041b3890e00020d8c4ab000106be1ff8000835b0fe400041a3898200020d0c4bf000106762458000831f122400041038206001c36b40d381a604620c6cbfd0a4e09a20b8cd2104d105a600083fd02360e1c0b641638f5a00020b0c0010076047c6d58be70395052e017800a828b384c213406380c61ada05bc515016d050e18d82b2827f1b5c3604039807207aa091c16302c2223c091888682632a9c0c68a868117022c1b7405f89f6017a066c7cd0f96386c3ea400380060332095c31b05ba2c2c0f18e3308a62f5a093c0bb1181043e0268632821b0b8409841079cea0e32074c3d907aa296a001c00308dd039e2da8e5b1595008e088802281b70e7c3c1409d84c2000409481e88053043401440898a1a0f54087403f824e36da019c48704522c62017c001006600bc008803f05c6022406d8aca81130b8c07c85b509521e741008095097606a4502811f088603cc020801f142e03fc25f8bfe807f000401785dd007e2b2c0ee8de71b5a2f8201fc001005e00cc2d18369007e0b8c2ee80890abe35fc6f181e308be12ea044cb1b00de025410d403f85c617743ce803f16360df45f3403f8abe35fc5cf809509760aa410a402f8066000401f8acb0bba00bc044807d1c0e036a044c0010bba004407c82df0032157c055809c805f00cc0ce8001090e0c7401f80f9079612a433d840902de039c1a682ff08de00bc04440e7800200fc1e58be71636102433d848703360de4214403f8066000407c819d03ba36bc2ee803f170a039c1a4865c81cf067418e801101f22c241a680ab003202760798100807f16d42048be7090e1774254846f007e0bf417f83490256022409f83b901d1022618e86051826091404e8e6b0e9100fe2da84a90bba077418e8b09069a2f8458c825103360514647837503e900ce000833d1612177401f834d05f600cc2438089079612a4204846f01ce07746d78be10cb9039e20484a9163600bc227843102e237ba044c033000200fc04484870cba036c56585b516fe0e0c2a740db968a2b22044c033000200fc5d9833d0bba2c2407c84f902860254062819080fb2b2c55385bd158500ce01f803309760cf45848bb3002203e445580db011201f206dc33d1612055c08f83de8067000419e85dd1612157c01f834d05f62ecc07c83cb015600cc4558a470252042a019caab01b62a6c0d281ab1bde00cc53c8169148d00fe000833d0bba2c24171803f0abe014c564403f820e0c741128001067a2c2417183cb159e006407c8be7007e066c0d080e6807f08940d186b51bde011401f8242820f000419e85dd1612052c083818f09a2260c1e58be708122c6c1bc86b4831f2c641e5410782960b8c00c8001067a1774584855f031e004407c8a2b0202041c6ca8bcd148d052e171801900020cf42ee8b0901f2066c0d080e70abe28ac08081071056291a073c19b05c60064000833d0bba2c240a2814b079612a433d81dd17c2039c08041a180020cf42bf818f079612a45f3854f06f2323a0c7c0010bba2c24055417381e603fa01fc03f184901f65ae80fe802300040c780f9002224f403e8173079506465128107148505ce2558cf502e607145b588d705ee0bfc0c882e101ce055c0d187010d85039e2438409191e039c237419182e60f7a03eca4f11a90046000818f1a8a37442ee8bfb0ef2056c0c8801104e21b1403e89368023005c0088944833b230413888b8832300045fd815b1a8a1de419f8dd116620c741a682c7002e1cdc469418f868209e2087c10f06dd04be04a8018821f198c0dd40b581e603c40328bfa8117198c0e34037806e095c1298a8a806f294c12a8a548033000400c819f033a2fec05a808b0bba063c08785a3006d043e228837f03ed022e0ce80010032067c2da810f011602fc3bc410f85be06742ee87790156)))) (q (q (ReplayFast.packedGroup 6 0x1c07c8027152e140c090817f150e06bc068806f144a2b140148ab10072140c0908007013a008c041406f81a2024c46e8085012601ec037837b035e07e4107808b00260f6437d80630a3e15a407a81fb045a0cf40ff408b94c204cc52c406f8796021c049806e810b001c0d7811103d607a40658093010a0eb41bd81af0092008c4358c7b131e168c0b188e2810b04440d781eb0025008e011807382520f2a011c0bb01ea01cc0d781e5033a021408d81d1014e008c19f8471000e07a406e808b1616157c02880ab1505022e06e812711be23a409c85850672333c3d34085838a037c0e3815b01ba024c04388df02f2238c21a88e8804702ec011809318e1008e03981c703ca067400381e9017603740d7811b03a2008c638857905ba01d602880ab14f101ce0d881af03e1008e0d781190046046a037c1af0092058c6d780cc80db006404e405580aa0f5c0454067881a085202fcb1d16d1016e06d8212808b01145948c0e80a70c6418589ec80a308d404e403d82ca2db46b3402f805e004c497842f01ae2832017c9e3035e04f2003c0190bc206bc017809107260e54051819d000e070c05c85270432039a017c091035e086c02481190402006401781b301fa178400382a2805f06bc00c81fb0a56028c163803d00a215fc017819d03ca014c197830b068e195c2fa85c280a702440d78119019600640754051812206bc08c820100a2014c0578109020d014e00c85e080a300f4051801905c900f605182e1035e0b1c00c81f1036204340c5401d83620072017c02f1c5e13cc03c8598807701440c781a2806f135c468402f89923812010c08f00e900660108019076900862da8019805e035c00c81b300f206fc204837d070605140b185750399006601780950252035c6a2803701f206bc051821b0232017c16f82e300ce1b546d7885b03ee00643cb802100a6096457d8add021e28da01bc02f012a00ec16f82e300b604a401b885b01ae3514029803d033e2f3c12c807280b700bc01d82e305be216c04a80d71a8a2d7401ec0530202002a01dc02f012a06ac0d4816f00de00bc01e809501ae04a409f806d0356052401d805b04b2014c039c0b714a1016e09f8c12807b00bc04a81a902de05d40d5812901ae00f42ae812b1766055c6ec8e76807b00bc04a81a902de06ac09480d7014a00bc2988129012a06ac0d480d71a8a016c232846d02ee103c0398599018a02145ae803d01fe04ea042c1b50f2e03240f38c1b01e9016e017805b06fa058c2978095035606a40b78129036a16cc04284d7074600140374085834211ba02dc129005e02540d58051035205bc06b805f00b602940428af11b4a04ea052c12b185a304a02dc02f012a06a409481ab00a2010c224805f01ae351436a806d001600f412c8bb30152016c6388a6c80df02940ab402f80de00bc0cb406f805e02fc01780bd05be0b8c06b8d4500de0e4c07181291a8a086c100811900720dd4063801b01ed038e0178395017f06bc00540bd8146052a052c02f05be028c0054079829a02f405280bf05be15bc061838500f201fc6e88184818706cc0e183ca817f02fc1e540a5814a04bc0d240bf9542178205ec1ad02d502e660782e117c902de08587c880870e4c1c6804301850216062803b0436031a028c08500a102ce0ce81c2813f165409681c8810b0214009405187d2014406b80b9033a03ec009800b114631dc30b8b13020a322a028c013010a02cc05b81e9013e002c3c88a0711461d5c028895f19b6005a05bc0b3002602140058a0711460c641e18617162602dc6258778816f004c0428a070166228c0a080b6816702cc0f481b107d206e405bc013010a16ea059c013013e35141e5409f810a02e44df800b010a31dc30c86550dea281a042c3ed0015020e07189c702be229a03cc1b3028e075a036ce2f17620b7c07740378d82035c36b401980da06bc00d81190126006427b8381035e18d436a80910092058c0bf80bf158d00660d7806d0232045c05e8093070e02cc00d8007063a02dc041801903d201e403d8085048a07f4180809f025a058401b8e2f03c2055201bc1af02320e040248217070e17b46d780bf01e6048c01b896482471bec10240f382462a3205fc049042e02fa04fc049070e085404f8e070285027e00c82e881070c741a68d3300f313c40ac406d80f2026c04f80f3024a020c6958bed017a0444054819b033e01840ab806d02a1067e04f80f300f2026c5f681110152066c05e8d2b01060494171815100c1066e16e8cb48153066c04f80f300f2026c08880f700d202a20cdc09f00f2026c69580f700d2131428b851503b2066605f8ac6815306bc5fa8532813f01e418e801b067a0894708809f01521b2c71b40a9844a0cf470186cb1ab1027e00d833d00f20894708816517922ecc5b18b6c80f30c7403c801b16ee08945ae82430ad6081c34b8cfe80f30c740798083035e1e0c29c811b001a028404f8079049208440548159820614ca054c387015103ae07589a913ce056444a4027804e077c2ff851281a306bc55e40bf817e292a03cc07901a10186230806081df15bc6bf40cd836a068c024838b037607742254095812a03341b681b5071201240cc40cd812a0334077819b157a07e402f820f02662b120cdc0cd156106666d7844a81df0dfc55b40cd819a) (q (ReplayFast.packedGroup 6 0x21c02e8037007200ee00580d7093a242a01cc00b01ae15745624037800a002c0e280170ad602b2019c07f00660dec0ea401d806e232a005c03b001600e400e80a51b9a18843698d2d010a24da01cc00b007608344f1401d801600ec0c3801d0abe055403a401d801600ec00e88df1b9a18843698d2d11d1007616d800b007610f40298a0d090a270c19480391c45002e01d801d009a278c09c803f0c2618640058013168615fc06a89a8807f013400e803b13c611fc46a803f0db6186c32f8c75014e005c5b889dd11b6254201fc04d0076278c09c868b00961de4364819302b600fa025c2c3135100fe00e804d0076278c09c847f064a013c2bf81f51686150c009804b007e2772027c5f50d06107c20189a7009d013601d82db00be005c026818700a20b6c37684d90ca611545868cc90b52270a02fc01d007610f416d83250dda0cbc3298083161a004c2aa88df03c635244b188db13fd007601d801d087a0292026c2b51add007600c803b112a278c48c83150d9239640ad801d014100ee01d82db006a004c1978082807700d4009848300761de4026801701c226a2026c15d13da00ec3bc80131c1a16542a1804d025a017c30e866b01562772026c209080604744d4403b802606cc2048045072e013430d863d0c3a19ac0258483007627744d483b301560d7c2a1807f039a04b42bf8d830c3e27b47068016809b0184044805f13da027c00b4019816e1de409480130096006402681b714be024452140b7803201346e0401980e6006435081e8803300641968073016e020c16889be816f1cb44d640198032277205ac1e302f900fe01f80ab061619b44f186210cbd015e1d08044807f015c62380aa803f00fc0b1400b947a002a00dc01f0035001e005800702e502c600380d8815f064400540118022002a056c0070169000e00f800280d7001c0354097800e025a055c0e5001502a600f81f0814b001c09e40a3858a002a02ec00700b902860d3800a8137001c38a4095800e1172049c0070c7d02460038766811f001c3aa408b800e0702044c7050015021e0038558810b09d400540839cce002a03ecc77001501ee07f800a80f336940054071800e03b2037c007168d01a60038cd680c7007c6dd40619b86002a02fcd070015016e00f830480b3001c00f8d7c80af0f0c0054055803e2cda027c01f089d0136067800a809702b40054049800e0312023c00701e1011600f846e8047001c00f80228077001c00f83e9007500e63ae8b3d174219542bf8543014e18643a9824a806b007c0de40318366345a016c01f036600dc2118c40805700ac1438c9904de157c00c8155099500ae64c8a0c803f06d41e5400d836601e40da8409005600b42378129003e00340f78a56803f047c5cd801f01420712016c1bf036a102403f81c9063606cc23783b701620d2414e80028057053c1b3807e8053102c21085b10a2e0e42013c1bf03e60004291837913060732011cb9708dd006e00381b3081200d2005c007001500260468081003d001e0d78009005a001c0118abf159a006c6928ab88037006c01680308047006c003802d0056009c2788171022205a40ac401b800e00b4004801b005206bc08c8a231452289c73a8d251441001e0168009003600a40118007035e03e40498119144628a45138e751442022402c817f143500b600d8027007200b40498697008900b600d803901a215840048027004603e434b8ab91746141408183a510d601542804009800e14ac0048045005a02742b080930036008c471822310d501160d78392805b0024015824f0036009c011800701f2024c043804902221e4c0238ac7009628fc0168a931b520114118826302fe2a7402b8a848097349406840498126002406888dd01d22aec0e98a62808f06bc004852b0715002600d8039001100c61bd8030807306bc03180d2801300a4004837b1449002600d8527005609a40898acb031a141401480270062287450f84e70a5a1ab42b6800902ce286a018c02b0036149c134818d004e04440b681028057001c00d802302fe009c018802b0702024c278863501ea006c0cc402b8062024c01c802b06f6034446e83d5156d00ae06881af004e00c400d80230056044402d804702062ff2023c1af071500ae01c8031012600ac07488dc805700c4049802b00f6006c5c6807c807303d456340318052009c0d780f90232288c01c8069008e28840448a290f9e0e4a015c02310d6001c00d809d0062008c014801b058e001c04e8be9043e00ac0ca8a4a8073008c0d781191096046a00dc1af037e04a40138023000e006c01c81190012054c0304039804e04a408181af037e070c0ce8c3b0092024c01c87110b66196201cc4f1070218d40b1401b835e009c0e1819d0252157400d81fa8053009c0118007035e01c408c811b005200e402584f1079604a40e181bf00c206744ae81530c9a017a025c1af00e2046c01383950182042201cc071004e00e40d7811b07260e542ad852709f6048201cc029004e001c28d809d041604c2014c071004e00260d781190236026c0118d2b001200a409481c3037e02c40ce8109004a0e5408a805f0ab900a6011800702fd009e0d7806f0232046c5128027009601340278a87153e2adc00480250a4e04a40584027835e03440378a25158a00a455880390046) (ReplayFast.packedGroup 4 0x2c40118007067a0082002c04b0007002c06b8001030e071c00181550b4200d4002802d040600c43bc873106ee00a2001c00b038e061c08f81c500ca0604005831b038e071403281d1067e00040c3800d0252072c2db80050082011c2b58c1b00060024021800b01ae157411d802f1baa22ea004c00106fa01e2001c12907220e5422484410342000c14d829f00ed000600c80170012030c0008017070a07340254009914a002c06b80328003061c01f80010036007c0278de680030064028803f003e15d400b800b030e013c01b8597000200540a3827f03b601a405a855d0099000620481b3010200240008057039d00061b9817b000100de00c804f006d014600580d70032005c13688ac809f035c005404d814604da01fc5b5003f005c025801f03aa0dfc061401f802e061c01f80b306fe007c228404b8cd20064144403f803200de00b88a50067006400b8dd51159005e00581c7002e0a1c0c38037011a168406b802b018600cc1c280671b5500de00580d7002e061c0e38087050e00ac019806e802f002c0e38187006e005c094806e802f002c0e38037030e04a45e581c5015a306c00b403780160cfc01b80171616002c0e38187003601ba01bc03700160cfc58580168073002c06b855d04b6025c52240378016071409a8187038e))) (q (ReplayFast.packedGroup 3 0x2c0048007067e06840e280d70002000c0c48183030e157461d86d712fe0f0402a800d01160c0404c82990509003601e8cfe8013002c19f81c501ae00040018183009201640498165013630ec36b897f16da0a3a003c00b067e071406b8001000606240c18079004a012402c8b6912fe026a002c00b038a035c00080030312060c0d9834b000a001c104801d0089001e0d9800b067e061c236840900b500160d9800b067e018c0008187001a1bf402d8bcb18de2d92001c0030002061c0028129000e023c05740078002002c00680268007061c0aa8005081206cc0228005030e055420481b3001e000c0058001006a) (q (ReplayFast.packedGroup 2 0x186403e80128003000404e400780321e32002c0a9000701b4000c00b0006061c0028001031201cc04a800700f601c43878164800f0064005800500e6035c035400580e6002c06b80050056001c18d831d009200e2003c003000a00040c48009000e003401d8ac4801b002c0e281870492026c180808a800f) (ReplayFast.packedGroup 0 0x200440018019112a001c00281ad0caa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20039 : (runProg 6 (evenMask 217) (s20039,get4 s20039 0) p20039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h20 h44 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u24 := (R (R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s20039 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4868 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z988 u91 91),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z988 u91 91),(R Z988 u91 91)⟩,(R (R Z2080 u103 103) u120 120),Z3353⟩,⟨⟨(R u100 Z177 100),(R (R Z5243 u56 56) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1287 93),Z7284,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2337 45),Z3708⟩,⟨⟨(R u24 Z359 24),Z5441,(R u24 Z359 24),(R u24 Z359 24)⟩,(R u93 Z1493 93),(R u113 Z2557 113),Z4066⟩,⟨⟨(R Z562 u91 91),(R (R Z5604 u56 56) u120 120),(R Z562 u91 91),(R Z562 u91 91)⟩,(R u100 Z1854 100),Z2952,Z4599⟩⟩,⟨⟨⟨Z35,(R Z4945 u20 20),Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2171,Z3458⟩,⟨⟨(R u65 Z233 65),(R Z5285 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1344,(R (R Z7418 u16 16) u80 80),Z1344,Z1344⟩,(R u45 Z2395 45),Z3760⟩,⟨⟨(R u65 Z440 65),Z5475,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1531 93),(R u113 Z2614 113),Z4234⟩,⟨⟨(R Z612 u80 80),(R Z5654 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u109 Z1917 109),(R Z2998 u124 124),Z4676⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4997 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z6938 u16 16) u80 80),Z1140,Z1140⟩,Z2230,Z3570⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5336 u20 20) u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1383,(R (R Z7464 u16 16) u80 80),Z1383,Z1383⟩,(R (R Z2483 u80 80) u108 108),Z3861⟩,⟨⟨Z483,(R Z5525 u91 91),Z483,Z483⟩,(R u93 Z1593 93),(R Z2731 u125 125),Z4370⟩,⟨⟨Z767,(R Z5687 u91 91),Z767,Z767⟩,Z1964,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5052 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R Z7077 u16 16) u80 80),Z1190,Z1190⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3639⟩,⟨⟨Z329,(R Z5401 u20 20),Z329,Z329⟩,⟨Z1453,(R (R Z7713 u44 44) u108 108),Z1453,Z1453⟩,(R u113 Z2521 113),Z3886⟩,⟨⟨Z519,Z5566,Z519,Z519⟩,(R Z1735 u36 36),Z2787,(R (R Z4482 u91 91) u103 103)⟩,⟨⟨(R Z907 u20 20),Z5733,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1999,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4881 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5839 u56 56) u120 120),Z1023,Z1023⟩,(R u109 Z2110 109),Z3392⟩,⟨⟨Z181,(R Z5252 u91 91),Z181,Z181⟩,⟨Z1310,(R (R Z7305 u16 16) u80 80),Z1310,Z1310⟩,(R u109 Z2357 109),Z3718⟩,⟨⟨Z366,(R Z5448 u91 91),Z366,Z366⟩,(R u29 Z1502 29),(R u49 Z2578 49),Z4114⟩,⟨⟨Z567,(R (R Z5621 u56 56) u120 120),Z567,Z567⟩,(R u100 Z1863 100),(R u60 Z2962 60),(R (R Z4607 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4954 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2184 u108 108),Z3465⟩,⟨⟨(R u14 Z255 14),(R (R Z5303 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1353,(R (R Z7439 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2409 109),Z3769⟩,⟨⟨(R u65 Z452 65),(R Z5483 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1554 29),Z2626,(R Z4254 u20 20)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z5659 u56 56) u91 91) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1934,(R u63 (R u60 Z3006 60) 63),(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5007,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z6956,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2235,Z3589⟩,⟨⟨(R Z299 u78 78),(R Z5350 u20 20),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1414,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1414,Z1414⟩,(R u113 Z2508 113),Z3874⟩,⟨⟨Z499,(R Z5534 u103 103),Z499,Z499⟩,(R u128 Z1639 128),(R Z2757 u56 56),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z5698 u56 56) u91 91) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1972,(R (R Z3182 u61 61) u64 64),(R Z4784 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5201 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R (R Z7138 u44 44) u108 108),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2318 109),Z3671⟩,⟨⟨Z340,(R (R (R Z5413 u20 20) u56 56) u120 120),Z340,Z340⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z7749 u44 44) u108 108),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u49 Z2526 49),Z3998⟩,⟨⟨Z531,Z5579,Z531,Z531⟩,Z1756,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z4496 u91 91)⟩,⟨⟨Z930,(R (R Z5743 u56 56) u120 120),Z930,Z930⟩,Z2030,Z3319,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4894 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R (R Z5864 u56 56) u120 120),Z1031,Z1031⟩,(R u109 Z2122 109),Z3427⟩,⟨⟨(R u100 Z185 100),Z5259,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1323,(R (R Z7381 u44 44) u108 108),Z1323,Z1323⟩,(R u109 Z2363 109),Z3735⟩,⟨⟨Z380,(R Z5456 u103 103),Z380,Z380⟩,(R u29 (R u14 Z1506 14) 29),(R u49 Z2590 49),Z4202⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R u100 Z1868 100) u108 108),Z2989,(R (R (R Z4633 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4971 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z6856 u44 44) u108 108),Z1095,Z1095⟩,(R Z2188 u108 108),Z3498⟩,⟨⟨(R u14 Z267 14),(R (R Z5315 u20 20) u91 91),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1357,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1357,Z1357⟩,(R (R Z2456 u44 44) u64 64),Z3800⟩,⟨⟨(R u14 Z465 14),(R (R Z5495 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,(R u29 Z1564 29),(R u100 Z2670 100),(R Z4278 u20 20)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5674 u91 91),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1943,(R (R Z3046 u124 124) u127 127),(R Z4739 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5025 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1149 24),Z7028,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R Z2239 u108 108),Z3613⟩,⟨⟨Z310,(R (R Z5358 u20 20) u91 91),Z310,Z310⟩,⟨(R u60 Z1420 60),(R (R Z7480 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2512 113),Z3878⟩,⟨⟨(R Z506 u78 78),(R (R Z5538 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u49 (R u1 Z1675 1) 49),Z2777,Z4426⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5719,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1976,(R Z3209 u125 125),(R Z4792 u20 20)⟩⟩,⟨⟨⟨Z141,Z5215,Z141,Z141⟩,⟨(R u24 Z1204 24),(R (R Z7156 u44 44) u108 108),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2329,Z3682⟩,⟨⟨(R Z349 u103 103),(R Z5431 u91 91),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1473 29),(R (R Z7798 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2549 113),Z4032⟩,⟨⟨Z543,(R Z5591 u91 91),Z543,Z543⟩,(R Z1789 u36 36),(R (R Z2839 u103 103) u127 127),(R Z4506 u91 91)⟩,⟨⟨Z936,(R Z5791 u103 103),Z936,Z936⟩,Z2045,Z3327,(R (R Z4834 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4933 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1038 u88 88),(R (R Z6757 u44 44) u108 108),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2156,Z3452⟩,⟨⟨(R u1 Z195 1),(R Z5277 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,(R (R Z7406 u16 16) u80 80),Z1335,Z1335⟩,(R u63 (R u45 Z2385 45) 63),Z3741⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5460 u56 56) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u29 (R u14 Z1510 14) 29),(R u113 Z2604 113),Z4226⟩,⟨⟨Z593,Z5641,Z593,Z593⟩,(R u45 Z1873 45),(R Z2993 u124 124),Z4656⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4987 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1107 24),(R (R Z6886 u16 16) u80 80),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2209,Z3563⟩,⟨⟨Z285,(R (R (R Z5323 u20 20) u56 56) u120 120),Z285,Z285⟩,⟨Z1376,(R (R Z7455 u16 16) u80 80),Z1376,Z1376⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3854⟩,⟨⟨(R u14 Z472 14),Z5516,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2713 113),Z4318⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5680 u91 91) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1953,(R u60 Z3054 60),Z4749⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5038 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,(R (R Z7072 u16 16) u80 80),Z1161,Z1161⟩,(R u45 Z2299 45),Z3618⟩,⟨⟨Z320,(R (R (R Z5386 u20 20) u56 56) u120 120),Z320,Z320⟩,⟨(R u60 Z1429 60),(R (R Z7546 u44 44) u108 108),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2516 113),Z3882⟩,⟨⟨(R Z511 u78 78),(R (R Z5555 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2782 u120 120),(R (R Z4453 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5726 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1987,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4802⟩⟩,⟨⟨⟨Z173,Z5230,Z173,Z173⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R Z7199 u16 16) u80 80),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,(R u45 (R u14 Z2333 14) 45),Z3703⟩,⟨⟨Z353,Z5436,Z353,Z353⟩,⟨(R u93 Z1485 93),(R (R Z7830 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2553 113),Z4043⟩,⟨⟨Z556,(R Z5596 u91 91),Z556,Z556⟩,(R u100 Z1845 100),(R u113 Z2934 113),(R (R Z4539 u56 56) u120 120)⟩,⟨⟨Z972,(R (R Z5807 u56 56) u120 120),Z972,Z972⟩,(R u100 Z2067 100),Z3337,(R Z4847 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4872 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1017,Z1017⟩,Z2083,Z3357⟩,⟨⟨Z178,(R Z5247 u91 91),Z178,Z178⟩,⟨(R u93 Z1299 93),Z7287,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 (R u14 Z2338 14) 45),Z3710⟩,⟨⟨Z360,(R Z5443 u91 91),Z360,Z360⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2558 113),Z4070⟩,⟨⟨(R Z563 u91 91),Z5606,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u100 Z1856 100),Z2956,Z4602⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4948 u20 20) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2172,Z3460⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,(R (R Z7419 u16 16) u80 80),Z1347,Z1347⟩,(R u63 (R u45 Z2396 45) 63),Z3762⟩,⟨⟨(R u65 Z441 65),(R (R Z5477 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1533 93),(R u113 Z2615 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5655 u91 91) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R Z1920 u103 103),Z2999,(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4998 u56 56) u91 91) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2231,Z3572⟩,⟨⟨(R Z295 u78 78),(R Z5341 u20 20),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1384,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1384,Z1384⟩,(R u49 Z2505 49),Z3866⟩,⟨⟨Z488,(R Z5527 u91 91),Z488,Z488⟩,(R (R Z1604 u91 91) u127 127),Z2734,(R Z4374 u91 91)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z5689 u56 56) u91 91) u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1967,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4775⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5194 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,(R (R Z7078 u16 16) u80 80),Z1191,Z1191⟩,(R u109 Z2313 109),Z3642⟩,⟨⟨Z331,(R (R (R Z5404 u20 20) u56 56) u120 120),Z331,Z331⟩,⟨Z1456,(R (R Z7715 u44 44) u108 108),Z1456,Z1456⟩,Z2522,Z3974⟩,⟨⟨Z522,(R (R Z5568 u56 56) u120 120),Z522,Z522⟩,(R u100 Z1749 100),(R u63 Z2801 63),(R Z4490 u91 91)⟩,⟨⟨Z920,(R (R Z5734 u56 56) u120 120),Z920,Z920⟩,Z2001,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z4822 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4885 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R (R Z5843 u56 56) u120 120),Z1024,Z1024⟩,(R u109 Z2115 109),Z3393⟩,⟨⟨(R u100 Z182 100),(R Z5253 u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1317,Z7328,Z1317,Z1317⟩,(R u109 Z2358 109),Z3719⟩,⟨⟨(R u24 Z369 24),(R Z5449 u91 91),(R u24 Z369 24),(R u24 Z369 24)⟩,(R u29 (R u14 Z1503 14) 29),(R u49 Z2579 49),(R Z4190 u20 20)⟩,⟨⟨Z568,(R Z5625 u103 103),Z568,Z568⟩,(R (R u100 Z1865 100) u108 108),Z2966,Z4615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4961,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2185 u108 108),Z3467⟩,⟨⟨(R u14 Z261 14),Z5305,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1354,(R (R Z7441 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2412 109),Z3773⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1555 29),Z2628,(R Z4258 u20 20)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5661 u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1936,(R u60 Z3009 60),(R (R Z4715 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5008 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z6994 u44 44) u108 108),Z1146,Z1146⟩,(R Z2236 u108 108),Z3591⟩,⟨⟨Z300,(R (R Z5352 u20 20) u91 91),Z300,Z300⟩,⟨Z1416,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1416,Z1416⟩,(R u113 Z2509 113),Z3875⟩,⟨⟨Z500,Z5535,Z500,Z500⟩,(R u128 Z1645 128),Z2768,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R Z776 u77 77),(R Z5700 u91 91),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1973,(R Z3183 u61 61),(R Z4786 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R (R Z7145 u44 44) u108 108),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2319 109),Z3675⟩,⟨⟨Z343,Z5420,Z343,Z343⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z7776 u44 44) u108 108),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u49 Z2527 49),(R Z4002 u91 91)⟩,⟨⟨Z536,(R Z5587 u91 91),Z536,Z536⟩,Z1763,(R (R Z2836 u103 103) u120 120),(R (R (R Z4497 u56 56) u91 91) u120 120)⟩,⟨⟨Z932,Z5745,Z932,Z932⟩,Z2032,Z3320,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4899 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,(R (R Z6716 u16 16) u80 80),Z1035,Z1035⟩,Z2133,Z3433⟩,⟨⟨(R u100 Z186 100),(R Z5260 u103 103),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1328,(R (R Z7402 u16 16) u80 80),Z1328,Z1328⟩,Z2382,Z3737⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5457,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u29 Z1507 29),(R u49 Z2591 49),(R Z4206 u91 91)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5634 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R (R u100 Z1869 100) u108 108),Z2990,(R (R (R Z4635 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4975 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1096 24),(R (R Z6863 u44 44) u108 108),(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2189,Z3505⟩,⟨⟨Z276,(R Z5318 u20 20),Z276,Z276⟩,⟨Z1358,(R (R Z7448 u16 16) u80 80),Z1358,Z1358⟩,(R (R Z2457 u16 16) u44 44),Z3813⟩,⟨⟨(R u14 Z466 14),(R (R Z5499 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u29 Z1565 29),(R (R Z2676 u120 120) u124 124),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5675 u91 91),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1946,(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z4743 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5027,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),Z7055,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R Z2240 u108 108),Z3614⟩,⟨⟨Z315,(R (R (R (R Z5359 u20 20) u56 56) u91 91) u120 120),Z315,Z315⟩,⟨(R u60 Z1423 60),(R (R Z7481 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2513 113),Z3879⟩,⟨⟨(R Z507 u78 78),(R Z5551 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u49 (R u1 Z1678 1) 49),Z2778,Z4436⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1978,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4795 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5217,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1209 24),(R (R Z7191 u16 16) u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2330 45),Z3684⟩,⟨⟨(R Z350 u103 103),Z5432,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1477 29),(R (R Z7820 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z545,(R Z5592 u91 91),Z545,Z545⟩,(R u100 Z1799 100),(R u49 Z2907 49),(R Z4507 u91 91)⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z2052 u36 36),Z3331,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4939 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R (R Z6764 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2157 u44 44),Z3454⟩,⟨⟨(R u65 Z221 65),Z5279,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R (R Z7408 u16 16) u80 80),Z1336,Z1336⟩,(R u45 Z2386 45),Z3756⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5462,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u93 Z1527 93),(R u113 Z2605 113),Z4227⟩,⟨⟨Z594,(R (R Z5643 u56 56) u120 120),Z594,Z594⟩,(R u45 Z1885 45),(R Z2994 u124 124),(R (R Z4657 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4993 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R (R Z6932 u16 16) u80 80),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2210 u44 44),Z3564⟩,⟨⟨Z286,(R Z5325 u20 20),Z286,Z286⟩,⟨Z1380,(R (R Z7457 u16 16) u80 80),Z1380,Z1380⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3858⟩,⟨⟨(R u14 Z476 14),(R (R Z5517 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,(R u63 (R u29 Z1569 29) 63),(R u113 Z2714 113),(R Z4322 u91 91)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5681 u91 91) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1954,(R u60 Z3056 60),(R Z4768 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5043 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z7073 u16 16) u80 80),Z1167,Z1167⟩,(R u45 Z2302 45),Z3619⟩,⟨⟨Z321,(R (R Z5392 u20 20) u103 103),Z321,Z321⟩,⟨(R u60 Z1432 60),(R (R Z7550 u44 44) u108 108),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2517 113),Z3883⟩,⟨⟨Z512,(R Z5560 u103 103),Z512,Z512⟩,(R u113 (R u65 Z1704 65) 113),(R Z2783 u120 120),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1989,(R u63 (R Z3237 u61 61) 63),Z4804⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5231 u56 56) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1254,(R (R Z7208 u44 44) u108 108),Z1254,Z1254⟩,(R u45 Z2334 45),Z3704⟩,⟨⟨Z354,Z5437,Z354,Z354⟩,⟨(R u93 Z1486 93),Z7843,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2554 113),Z4054⟩,⟨⟨(R Z559 u91 91),(R Z5600 u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u100 Z1848 100),(R u113 Z2939 113),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R Z983 u91 91),(R (R Z5812 u56 56) u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,(R u100 Z2069 100),Z3339,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z5830 u103 103),Z1018,Z1018⟩,(R u45 Z2084 45),Z3359⟩,⟨⟨Z179,(R Z5249 u91 91),Z179,Z179⟩,⟨(R Z1304 u91 91),(R (R Z7298 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 (R u14 Z2339 14) 45),Z3715⟩,⟨⟨(R u24 Z363 24),(R (R Z5446 u91 91) u103 103),(R u24 Z363 24),(R u24 Z363 24)⟩,Z1500,Z2575,(R Z4074 u91 91)⟩,⟨⟨(R Z564 u91 91),Z5618,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u100 Z1857 100),(R u60 Z2958 60),Z4604⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4950 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2182,Z3462⟩,⟨⟨(R Z244 u77 77),(R (R Z5294 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,(R (R Z7435 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2397 45),Z3763⟩,⟨⟨(R u65 Z446 65),(R Z5481 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1535 93),(R u113 Z2616 113),Z4246⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5656 u91 91),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1924,(R u63 (R u60 Z3000 60) 63),(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5000 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R Z6941 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2232,Z3574⟩,⟨⟨(R Z297 u78 78),(R Z5345 u20 20),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1385,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1385,Z1385⟩,(R u113 Z2506 113),Z3868⟩,⟨⟨Z489,(R (R (R Z5528 u56 56) u91 91) u120 120),Z489,Z489⟩,Z1606,Z2752,(R Z4375 u91 91)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5693 u91 91),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1969,Z3158,(R Z4776 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5199 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R (R Z7079 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2314 109),Z3649⟩,⟨⟨Z332,(R (R (R Z5408 u20 20) u56 56) u120 120),Z332,Z332⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z7716 u44 44) u108 108),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u49 Z2523 49),Z3983⟩,⟨⟨Z524,(R (R Z5573 u56 56) u120 120),Z524,Z524⟩,(R u100 Z1751 100),(R u63 Z2804 63),(R Z4491 u91 91)⟩,⟨⟨Z921,Z5738,Z921,Z921⟩,Z2002,(R u128 (R (R Z3314 u120 120) u127 127) 128),Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4887,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R (R Z5848 u56 56) u120 120),Z1025,Z1025⟩,(R u109 Z2116 109),Z3417⟩,⟨⟨(R u100 Z183 100),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1321,(R (R Z7379 u44 44) u108 108),Z1321,Z1321⟩,(R u109 Z2360 109),Z3722⟩,⟨⟨(R u24 Z372 24),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,(R u29 Z1504 29),(R u49 Z2587 49),Z4194⟩,⟨⟨Z573,(R Z5626 u103 103),Z573,Z573⟩,(R (R u100 Z1866 100) u108 108),Z2978,(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4962 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2186 u108 108),Z3489⟩,⟨⟨(R u14 Z262 14),(R (R Z5308 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1355,(R (R Z7442 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2421 109),Z3793⟩,⟨⟨Z459,Z5488,Z459,Z459⟩,(R u29 Z1556 29),(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z4262 u20 20)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5672 u91 91) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z1937,(R u63 Z3016 63),(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5021 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z7009 u44 44) u108 108),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R Z2237 u108 108),Z3595⟩,⟨⟨Z308,(R (R Z5356 u20 20) u91 91),Z308,Z308⟩,⟨(R u60 Z1417 60),(R (R Z7475 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2510 113),Z3876⟩,⟨⟨Z501,Z5536,Z501,Z501⟩,(R (R Z1653 u80 80) u88 88),Z2769,Z4415⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1974,(R u128 Z3195 128),(R (R Z4787 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5211,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z7148,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2322 109),Z3679⟩,⟨⟨Z347,Z5425,Z347,Z347⟩,⟨(R u29 Z1468 29),(R (R Z7779 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2528 49),(R Z4019 u103 103)⟩,⟨⟨Z539,(R Z5589 u91 91),Z539,Z539⟩,Z1765,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z4498 u56 56) u91 91) u120 120)⟩,⟨⟨Z933,(R (R Z5748 u56 56) u120 120),Z933,Z933⟩,Z2034,Z3321,(R Z4830 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4925 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),(R (R Z6733 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2136,Z3434⟩,⟨⟨(R u100 Z187 100),(R (R Z5264 u56 56) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1329,(R (R Z7403 u16 16) u80 80),Z1329,Z1329⟩,(R u45 Z2383 45),Z3738⟩,⟨⟨(R Z402 u88 88),Z5458,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u29 (R u14 Z1508 14) 29),(R u113 Z2602 113),Z4218⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5636,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R (R u100 Z1870 100) u108 108),Z2991,(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4982,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1098 24),(R (R Z6867 u44 44) u108 108),(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2204,Z3545⟩,⟨⟨Z277,(R Z5321 u20 20),Z277,Z277⟩,⟨Z1359,(R (R Z7449 u16 16) u80 80),Z1359,Z1359⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3823⟩,⟨⟨(R u14 Z470 14),Z5501,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u63 (R u29 Z1566 29) 63),(R u49 Z2687 49),(R Z4306 u20 20)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,Z1948,(R (R (R Z3048 u91 91) u124 124) u127 127),Z4744⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5031 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1155 24),Z7064,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u45 Z2297 45),Z3615⟩,⟨⟨Z317,(R (R (R Z5369 u20 20) u56 56) u120 120),Z317,Z317⟩,⟨Z1425,Z7520,Z1425,Z1425⟩,(R u113 Z2514 113),Z3880⟩,⟨⟨(R Z508 u78 78),Z5552,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u49 (R u1 Z1679 1) 49),Z2780,Z4450⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5721 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1983,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4797 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5218 u56 56) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u24 Z1215 24),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2331 45),Z3689⟩,⟨⟨(R Z351 u103 103),Z5434,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7821 u44 44) u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2551 113),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z547,(R Z5593 u91 91),Z547,Z547⟩,(R u100 Z1800 100),(R u113 Z2921 113),(R (R Z4537 u56 56) u120 120)⟩,⟨⟨(R Z960 u20 20),(R (R Z5798 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,(R (R Z2055 u36 36) u56 56),Z3333,(R Z4842 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4940 u20 20) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),(R (R Z6780 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2158 u44 44),Z3455⟩,⟨⟨(R u65 Z227 65),Z5280,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z7414 u16 16) u80 80),Z1337,Z1337⟩,(R u45 Z2393 45),Z3758⟩,⟨⟨(R u1 Z408 1),(R Z5473 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1528 93),(R u113 Z2612 113),Z4230⟩,⟨⟨Z599,Z5645,Z599,Z599⟩,(R u109 Z1905 109),(R Z2995 u124 124),(R (R Z4659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4994 u91 91) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R (R Z6936 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2212 u44 44),Z3566⟩,⟨⟨Z289,(R (R Z5332 u20 20) u103 103),Z289,Z289⟩,⟨Z1381,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1381,Z1381⟩,(R u128 Z2469 128),Z3859⟩,⟨⟨(R u14 Z477 14),(R Z5521 u91 91),(R u14 Z477 14),(R u14 Z477 14)⟩,(R u93 Z1581 93),(R u113 Z2719 113),Z4350⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5682 u91 91) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1956,(R u60 Z3061 60),Z4769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5047 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z7074 u16 16) u80 80),Z1186,Z1186⟩,(R u45 Z2303 45),Z3620⟩,⟨⟨Z323,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z323,Z323⟩,⟨Z1450,Z7624,Z1450,Z1450⟩,(R u113 Z2518 113),Z3884⟩,⟨⟨Z513,(R Z5561 u103 103),Z513,Z513⟩,(R u113 (R u65 Z1705 65) 113),(R Z2784 u120 120),Z4462⟩,⟨⟨Z883,(R (R (R Z5728 u56 56) u103 103) u120 120),Z883,Z883⟩,Z1993,(R u128 Z3306 128),(R Z4805 u103 103)⟩⟩,⟨⟨⟨Z175,Z5236,Z175,Z175⟩,⟨(R u29 Z1255 29),(R (R Z7265 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2335 45),Z3706⟩,⟨⟨(R u24 Z356 24),Z5438,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u93 Z1489 93),(R u113 Z2555 113),(R Z4058 u20 20)⟩,⟨⟨Z560,Z5602,Z560,Z560⟩,(R u100 Z1850 100),(R Z2942 u125 125),(R Z4591 u103 103)⟩,⟨⟨Z985,(R Z5817 u103 103),Z985,Z985⟩,Z2071,Z3341,(R Z4851 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1019,Z1019⟩,Z2107,Z3385⟩,⟨⟨(R u100 Z180 100),(R Z5251 u91 91),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1307,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1307,Z1307⟩,(R u109 Z2356 109),Z3716⟩,⟨⟨(R u24 Z365 24),(R Z5447 u91 91),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u29 Z1501 29),(R u49 Z2577 49),(R Z4091 u103 103)⟩,⟨⟨Z565,Z5619,Z565,Z565⟩,(R u100 Z1860 100),(R u60 Z2959 60),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2183 u108 108),Z3463⟩,⟨⟨Z247,(R (R Z5299 u56 56) u120 120),Z247,Z247⟩,⟨Z1349,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z1349,Z1349⟩,(R u63 (R u45 Z2398 45) 63),Z3764⟩,⟨⟨(R u65 Z447 65),(R Z5482 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1553,(R u113 Z2617 113),Z4247⟩,⟨⟨(R Z615 u108 108),(R Z5658 u91 91),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1925,(R u63 (R u60 Z3005 60) 63),(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z5003,Z88,Z88⟩,⟨(R Z1144 u88 88),(R (R Z6943 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2233,Z3575⟩,⟨⟨(R Z298 u78 78),(R Z5347 u20 20),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1413,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1413,Z1413⟩,(R u113 Z2507 113),Z3873⟩,⟨⟨Z495,Z5533,Z495,Z495⟩,(R (R Z1629 u16 16) u64 64),Z2754,Z4402⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5694 u56 56) u91 91) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1971,(R (R Z3181 u61 61) u64 64),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5200 u20 20) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R (R Z7088 u44 44) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2315 109),Z3651⟩,⟨⟨Z334,(R Z5410 u20 20),Z334,Z334⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z7741 u44 44) u108 108),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u49 Z2525 49),Z3990⟩,⟨⟨Z529,(R (R Z5577 u56 56) u120 120),Z529,Z529⟩,(R u100 Z1753 100),(R u63 Z2807 63),(R Z4494 u91 91)⟩,⟨⟨Z926,(R (R Z5739 u56 56) u120 120),Z926,Z926⟩,Z2003,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R Z4826 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4890 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R (R Z5853 u56 56) u120 120),Z1029,Z1029⟩,(R u109 Z2121 109),Z3424⟩,⟨⟨Z184,(R Z5256 u91 91),Z184,Z184⟩,⟨Z1322,(R (R Z7380 u44 44) u108 108),Z1322,Z1322⟩,(R u109 Z2361 109),Z3733⟩,⟨⟨(R Z375 u16 16),Z5455,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u29 Z1505 29),(R u49 Z2588 49),Z4198⟩,⟨⟨Z579,(R Z5627 u103 103),Z579,Z579⟩,(R u100 Z1867 100),Z2979,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4964,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R Z6849 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2187,Z3495⟩,⟨⟨(R u14 Z264 14),(R Z5314 u20 20),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1356,(R (R Z7445 u16 16) u80 80),Z1356,Z1356⟩,Z2435,Z3794⟩,⟨⟨(R u14 Z460 14),(R (R Z5490 u56 56) u120 120),(R u14 Z460 14),(R u14 Z460 14)⟩,(R u63 (R u29 Z1557 29) 63),(R u100 Z2664 100),(R (R Z4266 u20 20) u91 91)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5673 u91 91),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1940,(R u63 Z3018 63),Z4738⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z7017 u44 44) u108 108),Z1148,Z1148⟩,(R Z2238 u108 108),Z3596⟩,⟨⟨Z309,(R (R Z5357 u20 20) u91 91),Z309,Z309⟩,⟨Z1419,(R (R Z7479 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2511 113),Z3877⟩,⟨⟨Z505,Z5537,Z505,Z505⟩,(R u49 (R u1 Z1669 1) 49),Z2770,(R Z4422 u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1975,(R u128 Z3198 128),(R Z4790 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5213,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),(R (R Z7152 u44 44) u108 108),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3680⟩,⟨⟨(R Z348 u103 103),(R (R Z5427 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1469 29),(R (R Z7797 u44 44) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2529 49),Z4023⟩,⟨⟨Z542,(R (R Z5590 u91 91) u103 103),Z542,Z542⟩,(R Z1788 u36 36),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z4500 u56 56) u91 91) u120 120)⟩,⟨⟨Z934,(R Z5789 u103 103),Z934,Z934⟩,Z2039,Z3323,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4928,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1037 u88 88),(R (R Z6741 u44 44) u108 108),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2146,Z3451⟩,⟨⟨Z188,Z5266,Z188,Z188⟩,⟨Z1330,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1330,Z1330⟩,(R u45 Z2384 45),Z3739⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5459,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u29 Z1509 29),(R u113 Z2603 113),(R Z4223 u103 103)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5639 u56 56) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1871,Z2992,Z4651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4985,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z6875,Z1105,Z1105⟩,Z2205,Z3546⟩,⟨⟨Z283,(R Z5322 u20 20),Z283,Z283⟩,⟨Z1370,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1370,Z1370⟩,(R (R Z2459 u16 16) u64 64),Z3830⟩,⟨⟨(R u14 Z471 14),(R (R Z5504 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,(R u29 Z1567 29),(R u113 Z2708 113),Z4314⟩,⟨⟨Z724,(R Z5678 u91 91),Z724,Z724⟩,Z1951,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1158 24),(R (R Z7069 u16 16) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u45 Z2298 45),Z3616⟩,⟨⟨Z318,(R Z5385 u20 20),Z318,Z318⟩,⟨(R u60 Z1426 60),(R (R Z7532 u44 44) u108 108),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2515 113),Z3881⟩,⟨⟨(R Z510 u78 78),Z5553,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2781 u120 120),Z4452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5725 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1984,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4800⟩⟩,⟨⟨⟨Z172,(R Z5223 u91 91),Z172,Z172⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z7197 u16 16) u80 80),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,(R u45 Z2332 45),Z3691⟩,⟨⟨(R Z352 u103 103),(R Z5435 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z7824 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2552 113),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z551,(R (R (R Z5594 u56 56) u91 91) u120 120),Z551,Z551⟩,(R Z1817 u103 103),(R u113 Z2933 113),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z968,(R (R Z5803 u56 56) u120 120),Z968,Z968⟩,(R (R Z2056 u36 36) u56 56),Z3335,(R (R (R Z4845 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4941 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z6783 u16 16) u80 80),Z1042,Z1042⟩,(R Z2159 u44 44),Z3456⟩,⟨⟨(R u65 Z232 65),(R (R Z5281 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1343,Z1343⟩,(R u63 (R u45 Z2394 45) 63),Z3759⟩,⟨⟨(R u65 Z434 65),Z5474,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1530 93),(R u113 Z2613 113),Z4231⟩,⟨⟨Z605,(R (R Z5648 u56 56) u120 120),Z605,Z605⟩,(R u109 Z1906 109),(R Z2996 u124 124),(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4996 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,(R (R Z6937 u16 16) u80 80),Z1131,Z1131⟩,Z2229,Z3569⟩,⟨⟨Z292,(R Z5334 u20 20),Z292,Z292⟩,⟨Z1382,(R (R Z7462 u16 16) u80 80),Z1382,Z1382⟩,(R u128 Z2475 128),Z3860⟩,⟨⟨(R u14 Z478 14),(R Z5523 u91 91),(R u14 Z478 14),(R u14 Z478 14)⟩,(R u93 Z1582 93),(R u113 Z2726 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R Z750 u13 13),(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,Z1963,(R u60 Z3067 60),Z4771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5049,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1187,Z1187⟩,(R u45 Z2306 45),Z3635⟩,⟨⟨Z328,(R (R (R Z5399 u20 20) u56 56) u120 120),Z328,Z328⟩,⟨Z1451,(R (R Z7712 u44 44) u108 108),Z1451,Z1451⟩,(R u113 Z2519 113),Z3885⟩,⟨⟨Z518,(R (R (R Z5562 u56 56) u103 103) u120 120),Z518,Z518⟩,Z1712,(R Z2786 u120 120),(R Z4478 u91 91)⟩,⟨⟨(R Z906 u20 20),Z5732,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1996,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5242,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1286 93),(R (R Z7272 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 (R u14 Z2336 14) 45),Z3707⟩,⟨⟨Z357,(R (R Z5439 u56 56) u120 120),Z357,Z357⟩,(R u93 Z1490 93),(R u113 Z2556 113),Z4062⟩,⟨⟨(R Z561 u91 91),Z5603,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u100 Z1851 100),Z2946,Z4596⟩,⟨⟨(R Z986 u91 91),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u100 Z2074 100),Z3352,(R (R Z4855 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20039 ok20039)
