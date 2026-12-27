import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s33904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877533110681628) (lf 1153022670682914852) (lf 57349)) (node (lf 7046766601) (lf 7084360459103108497438) (lf 7046766601) (lf 7046766601)) (node (lf 129757137707210) (lf 90170355646476) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 8707538817509052563464) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79174032212100) (lf 1080962877555081268) (lf 8781695105466144456742) (lf 79174032212100)) (node (lf 1482805) (lf 918839882200645672) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1044920335634071572) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 140748628738060) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087049461892) (lf 1179688) (lf 8707836089169320017990) (lf 954862087049461892)) (node (lf 105565532897460) (lf 7822338317239982850094) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 1098969578946330662) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 1153052356020912142) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552459918) (lf 8264916049926136627228) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 138004682096720) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 9076536757075279380502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 963877533244899358) (lf 972867685371740196) (lf 1204363)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271052884099148) (lf 129752774836236) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 131957436235950) (lf 747672310303211528) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 43433863536651) (lf 963882483530252364) (lf 8560181064089500958776) (lf 43433863536651)) (node (lf 134702591025301) (lf 1008922871206674472) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 85222218137622) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 17180524556) (lf 7047159865) (lf 7047159865))) (node (node (lf 118208171532423) (lf 12080775220) (lf 1108004263508508752) (lf 118208171532423)) (node (lf 2056383) (lf 131953073193006) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 1130533261190987832) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 1153011674492731412) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 864776895597117468) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 123159530176596) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 1130538760896692312) (lf 15638257863) (lf 15638257863)) (node (lf 3309933) (lf 891795194960723990) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11074084997) (lf 123156241842216) (lf 9076843009546522525732) (lf 11074084997)) (node (lf 105015105872015) (lf 117658348077086) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610133) (lf 828747553117241358) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 9076626821371245559816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783713206245908614) (lf 1135030264486920288) (lf 8781695115361749106744) (lf 783713206245908614)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 90165322481691) (lf 1810643) (lf 1810643)) (node (lf 141304224719069) (lf 9076473702282449567758) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5972877321) (lf 14362476630) (lf 140753998102608) (lf 5972877321)) (node (lf 12953559221) (lf 105565330604086) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1062957274601717828) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1044916484390387732) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 698139315229851656) (lf 14564253833) (lf 14564253833)) (node (lf 7449976939) (lf 1108015258624950299) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 9076770944255903072278) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 963864889196724268) (lf 9076626837863919976486) (lf 9597689991)) (node (lf 7583670313) (lf 918829986595848232) (lf 7583670313) (lf 7583670313)) (node (lf 8117540287063797563540) (lf 1107970730014720014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 1153049057083326472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946329107) (lf 783713206245113886) (lf 8707836088069808390212) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 828753601303609382) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 8781397854696597929998) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 86871887822876) (lf 9076870068527682142312) (lf 1269907)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437)) (node (lf 3244369) (lf 9003083046053221351444) (lf 3244369) (lf 3244369))) (node (node (lf 22542605918217) (lf 1008893184392364062) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 1044920334828765192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 1044909887320064008) (lf 132507057873101) (lf 132507057873101)) (node (lf 878288799225069596) (lf 7969741127546529169444) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 90119) (lf 1134996726765027356) (lf 8560172045895129923620) (lf 90119)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806791) (lf 101165472088076) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1153003977105915912) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 12215148598) (lf 9076861025044543668262) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 1135012667535654952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1071941933398343700) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 1062950674377408524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691241495) (lf 1135001673762045996) (lf 9076843028238220197958) (lf 3691241495)) (node (lf 12886417588) (lf 954858784151945262) (lf 12886417588) (lf 12886417588)) (node (lf 6510338127) (lf 140748629696550) (lf 6510338127) (lf 6510338127)) (node (lf 3359007) (lf 7969669061156398088212) (lf 3359007) (lf 3359007))) (node (node (lf 6509813789) (lf 7084333436405832597532) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 1080980466318344270) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 138005219033168) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 9076545764274534137878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 1098968476817162276) (lf 7158066364012550996100)) (node (lf 129753983303844) (lf 112160789856286) (lf 129753983303844) (lf 129753983303844)) (node (lf 5839167571) (lf 134150821412876) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 8781397851398063046664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961593105863866925062) (lf 1135019269370642508) (lf 1044936275599687736) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 1080981565829988392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729173) (lf 1071941933532561430) (lf 729173) (lf 729173)) (node (lf 1693417238545760312) (lf 1071984262045827084) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 963857191810515078) (lf 1080969473349779520) (lf 1099005860212703312) (lf 963857191810515078)) (node (lf 1400987) (lf 8265006135112823734324) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 1130537659237564472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 9002758786880050085908) (lf 3309873) (lf 3309873))) (node (node (lf 29140078338053) (lf 8855301932278463594524) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504854511682) (lf 8855446079352376918102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 1130533264412213352) (lf 16040911015) (lf 16040911015)) (node (lf 3309935) (lf 9076689879462610255894) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 138551552344104) (lf 9076870031144286797860) (lf 13221798021)) (node (lf 855780147877691534) (lf 131951999451166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 1130512367651176462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663525096) (lf 891787498379329544) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731948680) (lf 16913031292) (lf 9003074058645175894072) (lf 9731948680)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827027) (lf 972867689868099620) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 7231862345302922264590) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 729109) (lf 16912613500) (lf 8781713147352444665944) (lf 729109)) (node (lf 12685058221) (lf 116560447045686) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1098986071620747332) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 1107966880113098772) (lf 3293509) (lf 3293509))) (node (node (lf 88859811084653856798556166) (lf 9298122869240100470812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637979273) (lf 747682759421771784) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 1099009161364930670) (lf 16040943819) (lf 16040943819)) (node (lf 3383707) (lf 1153049058022850582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 1080958479508570156) (lf 1153029267886997542) (lf 10134610055)) (node (lf 1369155862459154472) (lf 11677319208) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 9003002018649834291348) (lf 738675560972320788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 1153052355618258952) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704687637) (lf 1008893187614048286) (lf 8781713136357328388164) (lf 5704687637)) (node (lf 3825655861) (lf 9298167914032467279916) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 891803996086911014) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8781478919489890746382) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 819740897712603164) (lf 1153056760107286632) (lf 85837127663780156267462668)) (node (lf 532537) (lf 8855446067257749012544) (lf 532537) (lf 532537)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 1153055654958497812) (lf 3539285) (lf 3539285))) (node (node (lf 7046766631) (lf 6641602572536254922782) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 1071941932593037320) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091621) (lf 8559928836122088685576) (lf 139104396091621) (lf 139104396091621)) (node (lf 878296495806578716) (lf 9002758795676143108132) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 1138821) (lf 89620801191966) (lf 1153029267752779812) (lf 1138821)) (node (lf 15771984011) (lf 100066161770526) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465414) (lf 108862053597196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666798638) (lf 7969732104954111623176) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 42333143932939) (lf 954870336271843392) (lf 1153056755678101542) (lf 42333143932939)) (node (lf 101716973740197) (lf 1008918473160097832) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 140747891441684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 1044942872669356044) (lf 7986913369) (lf 7986913369))) (node (node (lf 30238650327059) (lf 95667175931950) (lf 1153051260267364422) (lf 30238650327059)) (node (lf 1564861) (lf 8265096203806836424750) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 891813891691561016) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 1153003977911222292) (lf 3195173) (lf 3195173))) (node (node (lf 532509) (lf 95667980976156) (lf 532509) (lf 532509)) (node (lf 11953940565910645915652) (lf 14362001486) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 17181925456) (lf 7047274535) (lf 7047274535)) (node (lf 3178857) (lf 828744800177422358) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 98966985670696) (lf 8707836070477622345764) (lf 2483101701)) (node (lf 1433647) (lf 10603839518) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 17181138956) (lf 16309215443) (lf 16309215443)) (node (lf 7584211025) (lf 7231952413996934955016) (lf 7584211025) (lf 7584211025))) (node (node (lf 87420906365063) (lf 138551552344142) (lf 1107986671322398776) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 1135039055815114792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 1130538756467507222) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 1099008059235991564) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 1080976070419546188) (lf 1099008059235991632) (lf 7896026205551422750854)) (node (lf 1548349) (lf 12080234548) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 8560117993903508357140) (lf 3522869) (lf 3522869))) (node (node (lf 88255274414894044026257412) (lf 8855355975473992138780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 9298240000213807661152) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 1108013062084804712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424633) (lf 1062931982679932950) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2617319431) (lf 810742501865848876) (lf 7231952430489609371686) (lf 2617319431)) (node (lf 1071961176664227982) (lf 864785690750451752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 1044920335231418382) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 1062924286098538504) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 783712106733486108) (lf 9076897063737167347768) (lf 1543675923)) (node (lf 135802102669463) (lf 8855355984270085161004) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1130533259848810532) (lf 1728715) (lf 1728715)) (node (lf 141303419248833) (lf 8560027918612425900046) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 729097) (lf 6715326497336932417564) (lf 9076897081329353392216) (lf 729097)) (node (lf 16980091053) (lf 9298077853035035983936) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 140750642962500) (lf 1892515) (lf 1892515)) (node (lf 3227975) (lf 8781623037976501747732) (lf 3227975) (lf 3227975))) (node (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556637982856) (lf 882790748243132424) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 140753461534830) (lf 1941613) (lf 1941613)) (node (lf 107213927612460) (lf 1153051257046138902) (lf 107213927612460) (lf 107213927612460)))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 1062940778772955174) (lf 13355901063)) (node (lf 3691421747) (lf 954862082686615592) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 1130504671472320532) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 828752495148040204) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 98965710602280) (lf 972886377069412422) (lf 117110136283283)) (node (lf 4362543157) (lf 8264952088618760306734) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 972868789379727398) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 140747018469390) (lf 3227913) (lf 3227913))) (node (node (lf 120958896808090) (lf 954848888546983964) (lf 1153055660864077932) (lf 120958896808090)) (node (lf 1153027620231151800) (lf 131954281152576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 118757658394704) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 7231862349700968775702) (lf 3490135) (lf 3490135))) (node (node (lf 3825541157) (lf 7895981169550786134046) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 1107970729612066824) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091565) (lf 7969660047360073564168) (lf 139104396091565) (lf 139104396091565)) (node (lf 878300893853155356) (lf 7305739405685070168100) (lf 878300893853155356) (lf 878300893853155356))))) (node (node (node (node (lf 1138823) (lf 878307491057238046) (lf 8781541981979301953572) (lf 1138823)) (node (lf 7315234853) (lf 7896071241543333707806) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434573) (lf 118757658394636) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268774) (lf 9002749773083725561864) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9887797121270128132100) (lf 112161125417036) (lf 9002893914660080746552) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 117653516173352) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 828747553654112278) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 140750776483852) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615985488019) (lf 11678122030) (lf 1044953867785797712) (lf 100615985488019)) (node (lf 2056381) (lf 117659421818926) (lf 2056381) (lf 2056381)) (node (lf 123160269340830) (lf 1130522266074546232) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162407) (lf 738671708118220820) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 9297969746852769595420) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 16912449614) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 1130533263338471512) (lf 7986798631) (lf 7986798631)) (node (lf 3342697) (lf 8781478923887937257494) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 13086867496) (lf 1153040262869221412) (lf 2483200005)) (node (lf 61026049777679) (lf 9298113863140357341214) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 738675560569667598) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 8560117987306438590472) (lf 7584161873) (lf 7584161873))) (node (node (lf 6420178585566483398790) (lf 1135023667417153620) (lf 8781623057767711047736) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 828752501791981604) (lf 778323) (lf 778323)) (node (lf 14020088513050675216444) (lf 140753461166092) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 188425) (lf 131951059927118) (lf 1108016358136594512) (lf 188425)) (node (lf 8389107765) (lf 123157382692916) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 972885282054144068) (lf 876647) (lf 876647)) (node (lf 3522871) (lf 1153029266679037972) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682631049378) (lf 1080949679992717340) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564253893) (lf 85221278056456) (lf 14564253893) (lf 14564253893)) (node (lf 16175145191) (lf 1071986464089030764) (lf 16175145191) (lf 16175145191)) (node (lf 3187075) (lf 140747555340310) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 94568939372588) (lf 8560118003799113007142) (lf 4764852231)) (node (lf 4362461225) (lf 1080958476085461032) (lf 4362461225) (lf 4362461225)) (node (lf 119311307415701) (lf 1071941932995690510) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 140746615816200) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 954848892573876252) (lf 972885277557784644) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1008900880974069804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 1130537657895387172) (lf 1663131) (lf 1663131)) (node (lf 1157563658807279808) (lf 9076536752677232869390) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 237595) (lf 7895918118056491204636) (lf 9003074085033454960744) (lf 237595)) (node (lf 4228243487) (lf 7896161332227578953792) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130522267014070342) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 9076843000750429503508) (lf 3359055) (lf 3359055))) (node (node (lf 1035927981061849222) (lf 864777994169024542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 85221278613512) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 140753998405750) (lf 62129722466349) (lf 62129722466349)) (node (lf 138549405024380) (lf 6789149506826970382372) (lf 138549405024380) (lf 138549405024380)))) (node (node (node (lf 2751537159) (lf 11678277678) (lf 140748629082150) (lf 2751537159)) (node (lf 12282388627) (lf 864791188308672552) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 1130512368053829652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 1098968476816801804) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 117657408553000) (lf 1098987168514834502) (lf 117110136283269)) (node (lf 4362543145) (lf 8264961095818015064110) (lf 4362543145) (lf 4362543145)) (node (lf 14832804045) (lf 1062940781927301158) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8781695092272004923406) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 1134992876326158364) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 8265096220299510841420) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 138004279394384) (lf 15638241445) (lf 15638241445)) (node (lf 3473755) (lf 8560027923010472411158) (lf 3473755) (lf 3473755))) (node (node (lf 57728185999397) (lf 94568603549726) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 85221680726028) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 6789077433839769534472) (lf 130307497500845) (lf 130307497500845)) (node (lf 89620667285532) (lf 8707691955289546227748) (lf 89620667285532) (lf 89620667285532)))))) (node (node (node (node (node (lf 90117) (lf 1008895937198424092) (lf 7305793448880598712356) (lf 90117)) (node (lf 57728185999369) (lf 7822230222052832739358) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097464516) (lf 137999715434508) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 8781325793804024987656) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 1135006073083625524) (lf 9003056034351061729318) (lf 1138699)) (node (lf 31339638464533) (lf 954868679756480552) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1130531059751780372) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 882806686598234124) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7822230220957683957892) (lf 918828891647868972) (lf 8781623065464292442182) (lf 7822230220957683957892)) (node (lf 105565532897460) (lf 7896125293534955274286) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353181) (lf 1130537658029604902) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 1153056754067488782) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140077751713934) (lf 8855211860285916020764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 131955086458956) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 134150821412944) (lf 16443547813) (lf 16443547813)) (node (lf 3440993) (lf 1153011674626949142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 1008913529518686238) (lf 1044925280483409956) (lf 1597579)) (node (lf 130304812884133) (lf 8265060166213724373022) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078771788) (lf 138004547862540) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131407344877742) (lf 7969741112153366380552) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863667727) (lf 1008918479804039244) (lf 8707755016679445807160) (lf 43433863667727)) (node (lf 103915996881045) (lf 1080980466318344232) (lf 103915996881045) (lf 103915996881045)) (node (lf 729175) (lf 1044920335768289302) (lf 729175) (lf 729175)) (node (lf 1693418338862825528) (lf 1062968266563715084) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782210711) (lf 12214992950) (lf 140751984590928) (lf 118209782210711)) (node (lf 1466539) (lf 138550143057966) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 1071957876786708536) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178801) (lf 6789149498030877360148) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 7822284264148849655836) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 9298239993616737894484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 140751985139800) (lf 15638257831) (lf 15638257831)) (node (lf 3342701) (lf 7969885235038023893014) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221568645) (lf 123158389325864) (lf 1153049058962374692) (lf 13221568645)) (node (lf 131404458746023) (lf 8855446048566051340318) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132995510293) (lf 1130504671069667342) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990184) (lf 882780299124572168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 783713206178758790) (lf 15033983072) (lf 9003056044246666379320) (lf 783713206178758790)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 90170356006948) (lf 1810635) (lf 1810635)) (node (lf 139104127525053) (lf 1153003977508569102) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5973155863) (lf 15033565280) (lf 8781695132953935151192) (lf 5973155863)) (node (lf 12953559213) (lf 112162400469046) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 1062930883168305172) (lf 3178821) (lf 3178821))) (node (node (lf 30239724216359) (lf 9298113862040845713436) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995657) (lf 698140414741495816) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 1108015261108060268) (lf 16040960235) (lf 16040960235)) (node (lf 3441021) (lf 8707908120375079010326) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10134560903) (lf 963877534184423468) (lf 1153022670817132582) (lf 10134560903)) (node (lf 7583834157) (lf 95662746484776) (lf 7583834157) (lf 7583834157)) (node (lf 9003002018649834406036) (lf 1130538755930636302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 8781713103371979554824) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509587) (lf 819742003264143390) (lf 9076770969544670511172) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 8855401020266358947884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 1130504672680280102) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 1153012773601722382) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 774704900767809564) (lf 1153052362060709992) (lf 1269899)) (node (lf 12819292319) (lf 8265105220901695832128) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1071965573368102982) (lf 7852597349) (lf 7852597349)) (node (lf 3342673) (lf 9076870022348193775636) (lf 3342673) (lf 3342673))) (node (node (lf 57727112241189) (lf 1080950779504033822) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 6124958618387998687240) (lf 132507057873069) (lf 132507057873069)) (node (lf 89620666974236) (lf 8560036937906308562980) (lf 89620666974236) (lf 89620666974236))))) (node (node (node (node (lf 548871) (lf 1135014318951071772) (lf 8781532974780047196196) (lf 548871)) (node (lf 15772000427) (lf 7084369466302363254814) (lf 15772000427) (lf 15772000427)) (node (lf 44535523106831) (lf 138001057775628) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 6125057697579801018376) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624500363) (lf 13087719478) (lf 9076870032243798425638) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 12885426216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1130534358286712852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805122822326) (lf 1098979471933243404) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5838725143) (lf 11543904300) (lf 1153049061244076102) (lf 5838725143)) (node (lf 499739) (lf 963865983540903982) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 8707538824106122330132) (lf 3440927) (lf 3440927))) (node (node (lf 532511) (lf 7527055294175667142684) (lf 532511) (lf 532511)) (node (lf 11953940565911115702338) (lf 14227767374) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 17180524571) (lf 7449944167) (lf 7449944167)) (node (lf 3162467) (lf 1153012774138593302) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 94568939094056) (lf 1107975676206120996) (lf 1089541)) (node (lf 129754989961386) (lf 963857187447881758) (lf 129754989961386) (lf 129754989961386)) (node (lf 14430150867) (lf 138005084798988) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 9002758780282980319240) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961593105864873598982) (lf 13691805772) (lf 1062950674377605176) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 14362001448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794713) (lf 1130534358420930582) (lf 794713) (lf 794713)) (node (lf 1024123) (lf 1108013059601661964) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851410) (lf 12886081600) (lf 1108013059601662032) (lf 963870386419851410)) (node (lf 2056363) (lf 9298023803242437673012) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 1130538758749208632) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326257) (lf 9076545763175022510100) (lf 3326257) (lf 3326257))) (node (node (lf 88253503491431971867082756) (lf 105563585773596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027664488512300269574) (lf 123159664394326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 1071984265065775208) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 1153030366324899862) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 1335336) (lf 9076897052742051069988) (lf 1105927)) (node (lf 1071961176664260774) (lf 138549069316126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974708232082422267924) (lf 85221681266702) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 7969885227341442498568) (lf 1990771) (lf 1990771))) (node (node (lf 1187982) (lf 711654512695427100) (lf 9076861034940148318264) (lf 1187982)) (node (lf 135802505339063) (lf 918828887218683948) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 1044925283906158628) (lf 1827019) (lf 1827019)) (node (lf 141304224686305) (lf 7305649321597894688782) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3825377289) (lf 711654505716105244) (lf 9076861052532334362712) (lf 3825377289)) (node (lf 12685058205) (lf 123157516910646) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 140747421122580) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143113) (lf 1130494775062216712) (lf 15638143113) (lf 15638143113)) (node (lf 16040943787) (lf 1130537662861443182) (lf 16040943787) (lf 16040943787)) (node (lf 13086556195) (lf 8781713111068560949270) (lf 13086556195) (lf 13086556195)))) (node (node (node (lf 11208351879) (lf 1080971124496269356) (lf 891803991053746214) (lf 11208351879)) (node (lf 1369155863667130412) (lf 819754091852234792) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 140747420631052) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 10604380190) (lf 9003074065242245660740) (lf 46732801187861)) (node (lf 4362543159) (lf 123156845821996) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 1130512369261789222) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 1153022669206519822) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364308) (lf 864776894657396764) (lf 9076870070726705397868) (lf 103364630364308)) (node (lf 141300197744825) (lf 9298167925027583557696) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 1153056754470141972) (lf 3359063) (lf 3359063))) (node (node (lf 31338833174537) (lf 7084324430306089467934) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 5534689829625983565832) (lf 132507057823949) (lf 132507057823949)) (node (lf 783715955829489692) (lf 9076545771971115532324) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1204357) (lf 107212987236382) (lf 891802891542118436) (lf 1204357)) (node (lf 8633859947400709554314) (lf 7527136360068471586846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 138001997414412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143398363182) (lf 8560027915313891016712) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 882806687403638840) (lf 42334217805837)) (node (lf 101716973740181) (lf 1080976068271767592) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 738675561106538518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 1107993268392067084) (lf 7986913337) (lf 7986913337))) (node (node (lf 47830836371475) (lf 954858788178526254) (lf 9076870049835984470086) (lf 47830836371475)) (node (lf 1548467) (lf 8855392014166615818286) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1130512370469748792) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 6125057704176870785044) (lf 3227941) (lf 3227941))) (node (node (lf 794653) (lf 7084360458003596869660) (lf 794653) (lf 794653)) (node (lf 97926681115943859833552900) (lf 15033172046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1044953871208480856) (lf 7449927751) (lf 7449927751)) (node (lf 3211625) (lf 7969822184643240591382) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 100059182333987) (lf 8781623046772594769956) (lf 4630585349)) (node (lf 3154436111) (lf 7896161313535881281566) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 17181925388) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 7305739390291907379208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96216999387271) (lf 1597518) (lf 140749837041720) (lf 96216999387271)) (node (lf 1499191) (lf 16107044904) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 140754333909014) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 1108015258624950284) (lf 2072701) (lf 2072701))) (node (node (lf 188437) (lf 1135019265948090444) (lf 1108015258624950352) (lf 188437)) (node (lf 8389140541) (lf 8265096207105371308084) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1130512371275055172) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 9002839851673342902292) (lf 3359031) (lf 3359031))) (node (node (lf 99517413499013) (lf 9298077833243826683932) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 131956428636256) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 1071939182068891670) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 918828887084204067) (lf 7305739406784581795878) (lf 4764803079)) (node (lf 3154485289) (lf 918828887084204072) (lf 3154485289) (lf 3154485289)) (node (lf 134705007239381) (lf 1130531059349127182) (lf 134705007239381) (lf 134705007239381)) (node (lf 9224480056519836713138) (lf 1071931485487497224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 810733704497758236) (lf 1153055657374416952) (lf 10134659219)) (node (lf 100617327796375) (lf 112161729380396) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403)) (node (lf 141304157569248) (lf 8707601871202370748430) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 729145) (lf 7084261378811794538524) (lf 1153055659521900632) (lf 729145)) (node (lf 16980091037) (lf 112163071557696) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 140754334285892) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 9002983966861419020308) (lf 3293511) (lf 3293511))) (node (node (lf 819750800901554310) (lf 138548935098396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874094915720) (lf 1130511267736879112) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68726792478797) (lf 140754334629998) (lf 68726792478797) (lf 68726792478797)) (node (lf 98966986424372) (lf 9076870023447705403414) (lf 98966986424372) (lf 98966986424372)))) (node (node (node (lf 13356032135) (lf 918829992434565166) (lf 1071947978161913894) (lf 13356032135)) (node (lf 12282405043) (lf 1008905279020367912) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 882790749048438804) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 891802890870751244) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 105562780467240) (lf 1044943972181082182) (lf 99516339626117)) (node (lf 3825639465) (lf 98967723868206) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 1130522264866586662) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 8560262105793049591822) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 963856087935942684) (lf 1153056760375722092) (lf 1302559)) (node (lf 1153027620231151800) (lf 138551351017536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 118755510911056) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 7305649325995941199894) (lf 3359067) (lf 3359067))) (node (node (lf 2751766537) (lf 8264916051025648255006) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 1130538755527983112) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 9002677715489687502856) (lf 132507057627309) (lf 132507057627309)) (node (lf 878301993364799516) (lf 828752496758816804) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 1204359) (lf 918841536971112478) (lf 9002902910864219226148) (lf 1204359)) (node (lf 4094009357) (lf 8265006123018195828766) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 138003205521420) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 9076536749378697986056) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797121271134789642) (lf 112163272900684) (lf 1153029269094957112) (lf 9887797121271134789642)) (node (lf 134702859493557) (lf 123151745400872) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401685) (lf 882790749182656534) (lf 5973401685) (lf 5973401685)) (node (lf 7852597337) (lf 118753162035212) (lf 7852597337) (lf 7852597337))) (node (node (lf 118208171532435) (lf 864790094165835828) (lf 1062968266563715152) (lf 118208171532435)) (node (lf 1564851) (lf 8855446057362144362542) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1044936279022436408) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7969732111551181389844) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 8855401042256591503444) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 1071975468972752984) (lf 6912794663) (lf 6912794663)) (node (lf 3178861) (lf 9076626829067826954262) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 116561319460904) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 96218744414351) (lf 116558836432926) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1130493675953225742) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 8707691939896383438856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 711647915559436422) (lf 14228676692) (lf 9002983986652628320312) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 95669054717996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 882795697320525860) (lf 680011) (lf 680011)) (node (lf 14020088513050138345532) (lf 140753863868428) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 466967) (lf 1179726) (lf 140753461166160) (lf 466967)) (node (lf 4094009373) (lf 131953475846196) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1130522266879852612) (lf 843843) (lf 843843)) (node (lf 3440955) (lf 891794095449096212) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 10469621788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 137997836189704) (lf 15637995717) (lf 15637995717)) (node (lf 16175145189) (lf 1130534364192292972) (lf 16175145189) (lf 16175145189)) (node (lf 3219847) (lf 8560262110191096102934) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 107213927071788) (lf 8707691956389057855526) (lf 2617434119)) (node (lf 7583686697) (lf 1135001672419213352) (lf 7583686697) (lf 7583686697)) (node (lf 134704738771093) (lf 1130534357884059662) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 8781623031379431981064) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 1008892088102420508) (lf 1044942872669454404) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1080958476085739564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 1107975678689460260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 1153011674090078222) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 8264852999531353325596) (lf 9076861061328427384936) (lf 253979)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 1153049057888632852) (lf 3457359) (lf 3457359))) (node (node (lf 8486322024707295297670) (lf 918821190502776862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 137997836746760) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 140754334695542) (lf 68726792233005) (lf 68726792233005)) (node (lf 138551552508028) (lf 7231871364596804927524) (lf 138551552508028) (lf 138551552508028)))) (node (node (node (lf 1188972292462395396) (lf 954862087988478004) (lf 8560262118987189125158) (lf 1188972292462395396)) (node (lf 16308953267) (lf 963870381587218472) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 85222083919892) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 140748494503948) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 123154966773800) (lf 1107994367903793222) (lf 810733704834072708)) (node (lf 532537) (lf 100067235512366) (lf 532537) (lf 532537)) (node (lf 16980353237) (lf 1130533259983028262) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 1153049057485979662) (lf 3162383) (lf 3162383))) (node (node (lf 855771350710796430) (lf 10469310492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 129752774836304) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 8707601875600417259542) (lf 3490139) (lf 3490139))) (node (node (lf 57727112224777) (lf 7084333437505344225310) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 85222083428364) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 7305586267904576503816) (lf 139104127393965) (lf 139104127393965)) (node (lf 107212853329948) (lf 8781478931584518651940) (lf 107212853329948) (lf 107212853329948)))))) (node (node (node (node (node (lf 286725) (lf 1008913529384468508) (lf 882795692287361060) (lf 286725)) (node (lf 3154485291) (lf 8264952079822667284510) (lf 3154485291) (lf 3154485291)) (node (lf 129757137707204) (lf 91269867290636) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298226494919463764140) (lf 9002686722688942260232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 12080930868) (lf 1153049059096592422) (lf 1006739467)) (node (lf 64325255864357) (lf 1008911876090232872) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1062934734143586324) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 101160438923276) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 954862087519248516) (lf 94567664304172) (lf 8707908146763358076998) (lf 954862087519248516)) (node (lf 12416630964) (lf 8855355985369596788782) (lf 12416630964) (lf 12416630964)) (node (lf 9298167940976408625308) (lf 1107976778201088038) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3424537) (lf 6789077440436839301140) (lf 3424537) (lf 3424537))) (node (node (lf 253981) (lf 94568469331996) (lf 253981) (lf 253981)) (node (lf 1663171) (lf 138552156323916) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 138005084799056) (lf 15369543845) (lf 15369543845)) (node (lf 3473761) (lf 747680006884605974) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335443) (lf 1134996726899245086) (lf 1062939679261327396) (lf 1335443)) (node (lf 103365704237220) (lf 8855355976573503766558) (lf 103365704237220) (lf 103365704237220)) (node (lf 1513271053890756686) (lf 130852286480396) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 9961448981879698046982) (lf 1080976068271767587) (lf 9076689898154307928120) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 1135023662652096552) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 1130531059885998102) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862694456) (lf 1108004263508508684) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782145159) (lf 954868683783176256) (lf 1062977062656868432) (lf 118209782145159)) (node (lf 1466523) (lf 7084369478396991160372) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1130534360702631992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211569) (lf 747678907372978196) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 7896071240443822080028) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 140754334449752) (lf 16577847527) (lf 16577847527)) (node (lf 3162479) (lf 8560181045397803286550) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 131954482479144) (lf 8781713118765142343716) (lf 11074183301)) (node (lf 131403384938639) (lf 123155906297886) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541484) (lf 8781532959386884407304) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948680) (lf 1135039058432458864) (lf 9076843020541638803512) (lf 9731948680)) (node (lf 135802102669491) (lf 7527136367765052981292) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056413) (lf 90168208523300) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 6125057700878335901710) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 172041) (lf 1135039057157390448) (lf 9003056061838852423768) (lf 172041)) (node (lf 12953559197) (lf 963870381587415094) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1071964473856475204) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 1071938082557263892) (lf 3195205) (lf 3195205))) (node (node (lf 88858040197222780681601030) (lf 116558702215196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143173) (lf 738675560167014408) (lf 15638143173) (lf 15638143173)) (node (lf 15906726091) (lf 1108015258960576620) (lf 15906726091) (lf 15906726091)) (node (lf 3473789) (lf 8781695096670051434518) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11208302727) (lf 1008900885470511148) (lf 882796791798988838) (lf 11208302727)) (node (lf 7583834153) (lf 1008901980485435432) (lf 7583834153) (lf 7583834153)) (node (lf 9002984002601856041108) (lf 140754333843470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 9076861008551869251592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557007381) (lf 864777999537930270) (lf 8707908145663846449220) (lf 3557007381)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 828740402130911246) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 783712100156768284) (lf 9076897090125446414440) (lf 1286173)) (node (lf 12819226783) (lf 8855401031261475225664) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 1153052356423565332) (lf 3391829) (lf 3391829))) (node (node (lf 3825541159) (lf 1134993975837786142) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710789) (lf 1062934733338279944) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 6789041405042750504968) (lf 139104127639757) (lf 139104127639757)) (node (lf 107212853018652) (lf 8707610890496253411364) (lf 107212853018652) (lf 107212853018652))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10940022812) (lf 9002893903664964468772) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 819741998834958366) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 107762541953036) (lf 61028331806735) (lf 61028331806735)) (node (lf 61030076637231) (lf 6789140484234552836104) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 909820593553129611) (lf 918841539252813888) (lf 1153052357631524902) (lf 909820593553129611)) (node (lf 93091568025198314593337364) (lf 112155421147176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1130537656821645332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 140749836845068) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838659591) (lf 810743600102408238) (lf 9003074066341757288518) (lf 5838659591)) (node (lf 516147) (lf 1080959575597367342) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 882806692436803640) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 9002686729286012026900) (lf 3473695) (lf 3473695))) (node (node (lf 794655) (lf 7822203199355556839452) (lf 794655) (lf 794655)) (node (lf 11953868503918561476612) (lf 1008923970718318670) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 17181139024) (lf 7986815079) (lf 7986815079)) (node (lf 3195235) (lf 7231952421693516349462) (lf 3195235) (lf 3195235)))) (node (node (node (lf 872488965) (lf 107213926793256) (lf 140748494864420) (lf 872488965)) (node (lf 1062952877763674276) (lf 1080950779504345118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 135250333057036) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 9076545756577952743432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365067) (lf 116561319460942) (lf 1071957873766563896) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 1080987063388209192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 1098963531296833558) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072827) (lf 140753058463756) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 112159850348620) (lf 140753058463824) (lf 963870385950048390)) (node (lf 2056347) (lf 105565196386356) (lf 2056347) (lf 2056347)) (node (lf 140752589668568) (lf 140749837656120) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391797) (lf 828743700665794580) (lf 3391797) (lf 3391797))) (node (node (lf 88255274378863047984037892) (lf 918820091125661724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 131955757547606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 972859988790345750) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 1597480) (lf 1153055656032239652) (lf 1006706695)) (node (lf 1071952929991475342) (lf 783720896249823272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400518164) (lf 972862741193359374) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 972852292208951304) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948680) (lf 85771570970652) (lf 9003083065844430651448) (lf 9731948680)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1130531060825522212) (lf 2056415) (lf 2056415)) (node (lf 141304224686273) (lf 738668409583337486) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5972860937) (lf 6346391615862070296604) (lf 9076870059731589120088) (lf 5972860937)) (node (lf 16980091061) (lf 131953610063926) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1107993270875504708) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 8560262109091584475156) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845958852) (lf 828747552714588168) (lf 127557845958852) (lf 127557845958852)) (node (lf 15772246187) (lf 1108016360619688046) (lf 15772246187) (lf 15772246187)) (node (lf 107212853870620) (lf 9003074039953478221846) (lf 107212853870620) (lf 107212853870620)))) (node (node (node (lf 13355835527) (lf 1135001675037114412) (lf 972868784883367974) (lf 13355835527)) (node (lf 1369155863667130408) (lf 864790088797028392) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 65426915254343) (lf 1130494775867523092) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 828744798566531084) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516339626131) (lf 94567664025640) (lf 9076861041537218084932) (lf 99516339626131)) (node (lf 3825655849) (lf 131952938975276) (lf 3825655849) (lf 3825655849)) (node (lf 6241755165) (lf 91269867634726) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 1153029266276384782) (lf 3178761) (lf 3178761))) (node (node (lf 120956816408724) (lf 918820090991149084) (lf 1153052362329145452) (lf 120956816408724)) (node (lf 141300197728441) (lf 123158187999296) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 3408215) (lf 6125057705276382412822) (lf 3408215) (lf 3408215))) (node (node (lf 57728185999399) (lf 7527046288075924013086) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 1098963530357309448) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 6789068426640514777096) (lf 132507057823917) (lf 132507057823917)) (node (lf 878297595318222876) (lf 1153012775078117412) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1335429) (lf 774708756708950046) (lf 7969885242734605287460) (lf 1335429)) (node (lf 1417261) (lf 864777995108745246) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 10402529292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 8707601867903835865096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887652997285959254020) (lf 12886237248) (lf 7969876246530466807864) (lf 9887652997285959254020)) (node (lf 134702591025331) (lf 1135019264605519912) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 747682760361295894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815065) (lf 140750642249740) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832446984211) (lf 963865987433283630) (lf 1153055658313941062) (lf 47832446984211)) (node (lf 1548459) (lf 116559910174766) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 101165472284728) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 6789140490831622602772) (lf 3309861) (lf 3309861))) (node (node (lf 6510092317) (lf 7822230220953321111580) (lf 6510092317) (lf 6510092317)) (node (lf 14295867589) (lf 1135039055815114830) (lf 14295867589) (lf 14295867589)) (node (lf 7449927719) (lf 1130531064315183192) (lf 7449927719) (lf 7449927719)) (node (lf 3228009) (lf 8560117995003019984918) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483134469) (lf 112161125400616) (lf 9002983975657512042532) (lf 2483134469)) (node (lf 7449468967) (lf 8265096195010743402526) (lf 7449468967) (lf 7449468967)) (node (lf 16309182611) (lf 698139315632504846) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 828737103596027912) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938927759) (lf 1008922877850550356) (lf 8560262128882793775160) (lf 96217938927759)) (node (lf 31339772698647) (lf 16912449576) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 747687708499165220) (lf 123159866687700) (lf 123159866687700)) (node (lf 14020088513050675347548) (lf 140753326931980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1543675913) (lf 13691387980) (lf 140753326932048) (lf 1543675913)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 107762542051396) (lf 827459) (lf 827459)) (node (lf 3424567) (lf 9076626827968315326484) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 112160655638556) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 138553498501216) (lf 15503777927) (lf 15503777927)) (node (lf 7584161833) (lf 140753058881640) (lf 7584161833) (lf 7584161833)) (node (lf 3506553) (lf 1098960780235767830) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 828753596270444582) (lf 1543626759)) (node (lf 4362461229) (lf 94563234840616) (lf 4362461229) (lf 4362461229)) (node (lf 121510599237781) (lf 1062934733740933134) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007157) (lf 1098953083654373384) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 864776900026302492) (lf 891820483728162884) (lf 12013707411)) (node (lf 105015642742935) (lf 954857684640317484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 1130534359360454692) (lf 1728667) (lf 1728667)) (node (lf 141304157569216) (lf 8781388847497343172622) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 5973155849) (lf 7526983236581629083676) (lf 1153056759033544792) (lf 5973155849)) (node (lf 4228309039) (lf 1080969471202017344) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 108862053679174) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 8781695095570539806740) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981531652258) (lf 774706000279437342) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127557845958792) (lf 891797947497889800) (lf 127557845958792) (lf 127557845958792)) (node (lf 68727060930637) (lf 1130538762775740532) (lf 68727060930637) (lf 68727060930637)) (node (lf 112163273441356) (lf 1153052356557783062) (lf 112163273441356) (lf 112163273441356)))) (node (node (node (lf 7305658333200028598407) (lf 918841538044854318) (lf 1098969576328790054) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 1135006070465789992) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1130511268542185492) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 90165322481676) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 112159850332200) (lf 1062958370958999622) (lf 117108525670533)) (node (lf 3825639465) (lf 819750794927980590) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 1044926383417786406) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 8781623034677966864398) (lf 3326217) (lf 3326217))) (node (node (lf 2080563215) (lf 1008892084880736284) (lf 1153055660998295662) (lf 2080563215)) (node (lf 140750441922748) (lf 1080976068271784012) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 138003205521488) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 738672807629848598) (lf 3391835) (lf 3391835))) (node (node (lf 7046766629) (lf 8855211861385427648542) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 140747891343368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 9076464691784659927048) (lf 139104127590605) (lf 139104127590605)) (node (lf 878307490923020316) (lf 7969822192339821985828) (lf 878307490923020316) (lf 878307490923020316))))) (node (node (node (node (lf 1335431) (lf 107212987547678) (lf 9076689887159191650340) (lf 1335431)) (node (lf 7315234829) (lf 8855301933377975222302) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192781) (lf 127553751547916) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 1153011673687425032) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797121271134789636) (lf 954875276826345507) (lf 891813886658396216) (lf 9887797121271134789636)) (node (lf 101716973625493) (lf 131948912164904) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 891797948437413910) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 127550328799244) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782145171) (lf 954862086713409588) (lf 1071975465952673872) (lf 118209782145171)) (node (lf 1564843) (lf 9298167915131978907694) (lf 1564843) (lf 1564843)) (node (lf 6510288977) (lf 1130531062167699512) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 8560027921910960783380) (lf 3227943) (lf 3227943))) (node (node (lf 1351843) (lf 100066027552796) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 117661971955796) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 1130534362850115672) (lf 16040927463) (lf 16040927463)) (node (lf 3195245) (lf 882787995705966614) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630814725) (lf 117658683621416) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 131403384971431) (lf 8855401012569777553438) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 747682759824424974) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363565) (lf 8781478916191355863048) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783705509597364358) (lf 14362894422) (lf 9076770962947600744504) (lf 783705509597364358)) (node (lf 93696104703966975552176150) (lf 7822230229749414133804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 891802896575283236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 6051198666989325418510) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 729111) (lf 1135023663994601556) (lf 1108019656671526992) (lf 729111)) (node (lf 8389107757) (lf 138550545711156) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 1044942876092203076) (lf 843811) (lf 843811)) (node (lf 3506491) (lf 1153030366190682132) (lf 3506491) (lf 3506491))) (node (node (lf 1026919682161262724) (lf 7896161312436369653788) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13356277897) (lf 698136016694919176) (lf 13356277897) (lf 13356277897)) (node (lf 131957033582820) (lf 1099008061853302892) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375485) (lf 8707836062781040951318) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764917767) (lf 954857689941966892) (lf 8781478932684030279718) (lf 4764917767)) (node (lf 7583834159) (lf 819750793317302312) (lf 7583834159) (lf 7583834159)) (node (lf 134704470204565) (lf 1098963530759962638) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 9076770936559321677832) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 10470162460) (lf 1107993268392165444) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 11543363628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 140748495478820) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 747675608838094862) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 8855148809891132719132) (lf 1153051262549065832) (lf 1286299)) (node (lf 12953575599) (lf 8855392024062220468288) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178833) (lf 9076861015148939018260) (lf 3178833) (lf 3178833))) (node (node (lf 2751782949) (lf 86866653413406) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 972862740790706184) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 747672307484426248) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 1335440) (lf 7305658340891777351716) (lf 1335440) (lf 1335440)))) (node (node (node (lf 9731907719) (lf 963869287243235380) (lf 9002983976757023670310) (lf 9731907719)) (node (lf 16308920467) (lf 1008906378532012072) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881943) (lf 137998642053140) (lf 122610110881943) (lf 122610110881943)) (node (lf 65428660084791) (lf 1044926379994693644) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 954848892909928580) (lf 131951059927080) (lf 140750776565830) (lf 954848892909928580)) (node (lf 466985) (lf 8265006131814288850990) (lf 466985) (lf 466985)) (node (lf 14832803997) (lf 1071947981182058534) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 9003074035555431710734) (lf 3244303) (lf 3244303))) (node (node (lf 999886538786652302) (lf 7527046286976412385308) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 116561923440716) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 138004547862608) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 8781388851895389683734) (lf 3318163) (lf 3318163))) (node (node (lf 3825541129) (lf 783713201815928862) (lf 3825541129) (lf 3825541129)) (node (lf 120960038027460) (lf 137998641561612) (lf 120960038027460) (lf 120960038027460)) (node (lf 9298240007368016167116) (lf 675614716265152520) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 954852741669879836) (lf 9002839860469435924516) (lf 954852741669879836) (lf 954852741669879836)))))) (node (node (node (node (node (lf 548869) (lf 1080953531236483100) (lf 7969876235535350530084) (lf 548869)) (node (lf 11745468587) (lf 9297969747952281223198) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139655) (lf 137999849668620) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007367613317292) (lf 9076473698983914684424) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476787339) (lf 13087703092) (lf 8781713119864653971494) (lf 11476787339)) (node (lf 64324987297813) (lf 1080969471201902632) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 1130533258775068692) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 972878680487821324) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1237015) (lf 1080958478233501740) (lf 8781695123058330501190) (lf 1237015)) (node (lf 12886417590) (lf 112161863598126) (lf 12886417590) (lf 12886417590)) (node (lf 6510338135) (lf 1130538757541249062) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 675621313334919188) (lf 3490077) (lf 3490077))) (node (node (lf 4362330141) (lf 6641611578635998052380) (lf 4362330141) (lf 4362330141)) (node (lf 1728707) (lf 963886874261880910) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 135250333057104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490145) (lf 8781397859094644441110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1071946878650286116) (lf 1597587)) (node (lf 1062952877763674276) (lf 9298077834343338311710) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271053890756684) (lf 138004682096652) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946281) (lf 8707610875103090622472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593097067773902854) (lf 1080976073842098252) (lf 972878680488017976) (lf 9961593097067773902854)) (node (lf 6936804533563976614036) (lf 14227767336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 1062934734277804054) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 1062977062656868364) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 819742003734659206) (lf 1008911879311720512) (lf 1071984262045827152) (lf 819742003734659206)) (node (lf 2056371) (lf 7822284277342989189172) (lf 2056371) (lf 2056371)) (node (lf 123709958095064) (lf 1098979474550980664) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244337) (lf 7969741118750436147220) (lf 3244337) (lf 3244337))) (node (node (lf 29140078370853) (lf 8265006121918684200988) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 138552693194836) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1062977065811017832) (lf 16040911047) (lf 16040911047)) (node (lf 3244399) (lf 8707754997987748134934) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 138549404860456) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 131404458745999) (lf 9298239963929923944478) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632900) (lf 891797947900542990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663541480) (lf 1153029265873731592) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731948680) (lf 16912769148) (lf 1153049060304551992) (lf 9731948680)) (node (lf 105015777091751) (lf 8855301941074556616748) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810587) (lf 137999715794980) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 6789140487533087719438) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 466965) (lf 16107307120) (lf 9076843038133824847960) (lf 466965)) (node (lf 16980123837) (lf 12214452278) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1098959680724140052) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120685952419553314) (lf 8855401011470265925660) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14564237449) (lf 1130493675550572552) (lf 14564237449) (lf 14564237449)) (node (lf 15906726059) (lf 1130538762238869612) (lf 15906726059) (lf 15906726059)) (node (lf 3506557) (lf 9076843001849941131286) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355786375) (lf 1008913530458210348) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 1369129474180087848) (lf 1135002771930857512) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9003002017000365523092) (lf 698140415546802196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 9076870015751124008968) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704491029) (lf 86871082909726) (lf 1153049061109858372) (lf 5704491029)) (node (lf 3825655861) (lf 8855446056262632734764) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 8707691943194918322190) (lf 3482023) (lf 3482023))) (node (node (lf 1946329101) (lf 810733698323644444) (lf 1153055660595642472) (lf 1946329101)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1098987171132375110) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 9076897043945958047764) (lf 3424597) (lf 3424597))) (node (node (lf 2751782921) (lf 10603528222) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 1130533257969762312) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 639585919246123016) (lf 130307900154029) (lf 130307900154029)) (node (lf 774708756574732316) (lf 8781397866791225835556) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 9076680879959936892964) (lf 1106053)) (node (lf 15772016811) (lf 8855256897381701435422) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 138001863180300) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 738665111048454152) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740957888523) (lf 107215269249088) (lf 1153055656166457382) (lf 24740957888523)) (node (lf 93091568025198314593222676) (lf 954875276826345512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 1130538756333289492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 972885277557686284) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838921751) (lf 864786795630952494) (lf 9076861042636729712710) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 11677581358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 9076473705580984451092) (lf 3178789) (lf 3178789))) (node (node (lf 6510092319) (lf 8264925057125391384604) (lf 6510092319) (lf 6510092319)) (node (lf 11953940561512599404548) (lf 1080981565829988430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 17180876880) (lf 7047274567) (lf 7047274567)) (node (lf 3309923) (lf 7305739397988488773654) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409359877) (lf 95668450738216) (lf 8560262117887677497380) (lf 1409359877)) (node (lf 129754989961380) (lf 1134993975838097438) (lf 129754989961380) (lf 129754989961380)) (node (lf 14295916691) (lf 138005219033100) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 1153012773199069192) (lf 7584211049) (lf 7584211049))) (node (node (lf 96216999387275) (lf 131954482479182) (lf 1098979471933440056) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 15033172008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 1130537656955863062) (lf 14564384981) (lf 14564384981)) (node (lf 2056435) (lf 1071986461069115404) (lf 2056435) (lf 2056435))) (node (node (lf 963870386419851398) (lf 954875280852942924) (lf 1071986461069115472) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 112162266251316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652184) (lf 140754334187576) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424565) (lf 7969822183543728963604) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 7822338307344378200092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 138552827412566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1130537662458789992) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 1044917583902015510) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1543577607) (lf 783720904101576748) (lf 1153056755543883812) (lf 1543577607)) (node (lf 1071961176664260750) (lf 810742494416699432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 1130522263255973902) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 1044909887320621064) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187976) (lf 774704907478728732) (lf 9076870042139403075640) (lf 1187976)) (node (lf 135802102669479) (lf 7896125292435443646508) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 1062939682415673380) (lf 1826971) (lf 1826971)) (node (lf 141304224555201) (lf 7969732108252646506510) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 466953) (lf 6641539521041959993372) (lf 1153052360986968152) (lf 466953)) (node (lf 12684992669) (lf 138550679928886) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 8707836061681529323540) (lf 3211591) (lf 3211591))) (node (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760544960648) (lf 1130504670667014152) (lf 118760544960648) (lf 118760544960648)) (node (lf 9224444023324234301610) (lf 1130538762373087342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 94567664214060) (lf 9076861016248450646038) (lf 94567664214060) (lf 94567664214060)))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 1044926379995037734) (lf 11208417415)) (node (lf 1369155863667114024) (lf 918833285130780712) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 48934106488855) (lf 828747553519894548) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 140747554865164) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 95667175669800) (lf 1153051260133146692) (lf 117108525670547)) (node (lf 466999) (lf 138550008840236) (lf 466999) (lf 466999)) (node (lf 8389369885) (lf 137999850012710) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 7969885230639977381902) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873428) (lf 85767141785628) (lf 9076897092324469669996) (lf 990895282651873428)) (node (lf 106115624304824) (lf 9298239982621621616704) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 118753162035227) (lf 7852564517) (lf 7852564517)) (node (lf 3424599) (lf 6789140491931134230550) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241161) (lf 774706002561171486) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 1130537656016338952) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 666607517010395144) (lf 139104396091597) (lf 139104396091597)) (node (lf 810737553593761820) (lf 7231952429390097743908) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1597573) (lf 878296495940796446) (lf 8560181053094384680996) (lf 1597573)) (node (lf 3020201997) (lf 7822284265248361283614) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412365) (lf 16844980236) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 8781388844198808289288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797112474035109892) (lf 13087801408) (lf 8707746009480191049784) (lf 9887797112474035109892)) (node (lf 103916265447589) (lf 13690830888) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1130494776001740822) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 108857020432396) (lf 7986815033) (lf 7986815033))) (node (node (lf 47832447049751) (lf 1135002773273673774) (lf 1153056757825585222) (lf 47832447049751)) (node (lf 1548443) (lf 8855401021365870575662) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 138001057972280) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 7305649324896429572116) (lf 3326245) (lf 3326245))) (node (node (lf 794689) (lf 8264952078723155656732) (lf 794689) (lf 794689)) (node (lf 15369609413) (lf 16107044942) (lf 15369609413) (lf 15369609413)) (node (lf 7986798663) (lf 1062968269717995608) (lf 7986798663) (lf 7986798663)) (node (lf 3309929) (lf 8707691947592964833302) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 112163272884264) (lf 9076770951952484466724) (lf 4630618117)) (node (lf 7449468943) (lf 8855392005370522796062) (lf 7449468943) (lf 7449468943)) (node (lf 8929188018558074372242) (lf 698140415144149006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194641) (lf 7969822176946659196936) (lf 7584194641) (lf 7584194641))) (node (node (lf 96217938911371) (lf 1135023665269669972) (lf 8707836081472738623544) (lf 96217938911371)) (node (lf 65424767508519) (lf 783720898397323308) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1130494776941264932) (lf 761939) (lf 761939)) (node (lf 14020088513050675347516) (lf 1108016358136594444) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972877333) (lf 117657408553038) (lf 1099009158747635792) (lf 5972877333)) (node (lf 4094074909) (lf 9298167918430513791028) (lf 4094074909) (lf 4094074909)) (node (lf 827427) (lf 138001863278660) (lf 827427) (lf 827427)) (node (lf 3506487) (lf 9002893894868871446548) (lf 3506487) (lf 3506487))) (node (node (lf 810742502000967812) (lf 963856087936253980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 138554572243056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 140754334580840) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539321) (lf 1107967979624726550) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617368583) (lf 918841537910636588) (lf 7969822193439333613606) (lf 2617368583)) (node (lf 7583686701) (lf 1008900880973791272) (lf 7583686701) (lf 7583686701)) (node (lf 134704738771141) (lf 1130533258372415502) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566579) (lf 1107960283043332104) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161191059) (lf 85771571281948) (lf 1153030369411907652) (lf 14161191059)) (node (lf 135801968320663) (lf 963864884029276204) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1098968479434702884) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 9002749776382260445198) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330573028832359645192) (lf 711654508266242076) (lf 8781713156148537688168) (lf 10330573028832359645192)) (node (lf 4228309023) (lf 12885540928) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 138001997496390) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 9003056024455457079316) (lf 3457357) (lf 3457357))) (node (node (lf 1035923583015338118) (lf 783713199668396062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557845942408) (lf 1130512367248523272) (lf 127557845942408) (lf 127557845942408)) (node (lf 68727060930605) (lf 140754334679156) (lf 68727060930605) (lf 68727060930605)) (node (lf 13087408206) (lf 1153056754604359702) (lf 13087408206) (lf 13087408206)))) (node (node (node (lf 1122313) (lf 107214061289518) (lf 1107976775717748774) (lf 1122313)) (node (lf 16308936883) (lf 12080021544) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 891797948303196180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 972867685371379724) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136348821) (lf 9664315432) (lf 1071965570347958342) (lf 117110136348821)) (node (lf 466997) (lf 7896026214343152943150) (lf 466997) (lf 466997)) (node (lf 15101304989) (lf 1130531060959739942) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 8707908115977032499214) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572064459407374) (lf 1080949679992406044) (lf 1153056760509939822) (lf 86441664369572064459407374)) (node (lf 140750441922744) (lf 13690847308) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 127553751547984) (lf 15638241477) (lf 15638241477)) (node (lf 3440987) (lf 7969732112650693017622) (lf 3440987) (lf 3440987))) (node (node (lf 31338833158153) (lf 9297933719155262193694) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 140754333794312) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1153002877594271752) (lf 139104127590573) (lf 139104127590573)) (node (lf 918841536836894748) (lf 8560118002699601379364) (lf 918841536836894748) (lf 918841536836894748))))) (node (node (node (node (lf 1597575) (lf 954870333990141982) (lf 1153030367264423972) (lf 1597575)) (node (lf 59926403915789) (lf 9298023791147809767454) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076940) (lf 138004279394316) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 131957436268718) (lf 6789149491433807593480) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1171471) (lf 954875284275494988) (lf 7969885253729721565240) (lf 1171471)) (node (lf 134702591025317) (lf 639016) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 1130512368188047382) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 129749620490252) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615985488007) (lf 1135006071808557108) (lf 1098997064119550032) (lf 100615985488007)) (node (lf 1564827) (lf 123156980039726) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 1062950677531951160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 9002749779680795328532) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 7527136358968959959068) (lf 1368227) (lf 1368227)) (node (lf 15369543813) (lf 9298167936022699835476) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 1130537661385048152) (lf 16577798375) (lf 16577798375)) (node (lf 3244397) (lf 1153029266813255702) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10000343173) (lf 117660831105064) (lf 9003056033251550101540) (lf 10000343173)) (node (lf 131403384971407) (lf 9298122870339612098590) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 1130494775464869902) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 9002839845076273135624) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206245908618) (lf 1135030262339436640) (lf 8707908139066776682552) (lf 783713206245908618)) (node (lf 93696104730989123407757334) (lf 8264952087519248678956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 1130512369127571492) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 6051207674188580175886) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825393673) (lf 14228258900) (lf 140753863868496) (lf 3825393673)) (node (lf 8389107741) (lf 8265006136212335362102) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1130531062973005892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 972858889278717972) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 8265096193911231774748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143175) (lf 1130481580922486792) (lf 15638143175) (lf 15638143175)) (node (lf 1925227) (lf 1130537662727225452) (lf 1925227) (lf 1925227)) (node (lf 3391869) (lf 8781623039076013375510) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4765048839) (lf 954870334929666092) (lf 9002839861568947552294) (lf 4765048839)) (node (lf 4362444841) (lf 864786790262095912) (lf 4362444841) (lf 4362444841)) (node (lf 9003002018649834406084) (lf 1130537656418992142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 9003056017858387312648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 86871082598430) (lf 140750642348100) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 140754334023716) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8560036925811680657422) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 9297870667660967264284) (lf 9003083092232709718120) (lf 1302683)) (node (lf 12953575583) (lf 9298113881832055013440) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1062958374113345606) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 1153051256911921172) (lf 3211601) (lf 3211601))) (node (node (lf 31338833174565) (lf 963857187447570462) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772246155) (lf 1130522262853320712) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 74772159496200) (lf 139104396091627) (lf 139104396091627)) (node (lf 1597584) (lf 747687703466000420) (lf 1597584) (lf 1597584)))) (node (node (node (lf 9731907717) (lf 1008905283517022260) (lf 8707908129171172032550) (lf 9731907717)) (node (lf 8929043885775664726162) (lf 12214255656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 972862741596012564) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1107976775717404684) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087519248530) (lf 138548129792040) (lf 8560262136579375169606) (lf 954862087519248530)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1130534359494672422) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 9076861011850404134926) (lf 3293455) (lf 3293455))) (node (node (lf 999903581552459926) (lf 7895981168451274506268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 117661435084876) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 130852286480464) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 9002749780780306956310) (lf 3375457) (lf 3375457))) (node (node (lf 7046897705) (lf 95668115193886) (lf 7046897705) (lf 7046897705)) (node (lf 129756131049668) (lf 85222217662476) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298240007368016167084) (lf 7969669054559328321544) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 954870333855924252) (lf 9076626836764408348708) (lf 954870333855924252) (lf 954870333855924252)))))))
set_option maxRecDepth 524288 in
private def p33904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc37a86f30f761cfc3be878d0eaa1c7c1d781cb039219f4118853f0b7e1704813859d0c454b6e1e29004a5a7483496952d98466072296bc37f0d12467c23590270b260eba96ac37f0336166c0e583af056611ac34452d382823dd2968c23101854b3e1bf859708da0eba966c46b0d0d4b2e8e3874ea593116c1508100a58f1df438f52c58336072c95281c9056640ac11892c38b4a467c2a9861aa58300cc1c752bf8b4a1a3423ec5530c4511ee23e847b09b5001e9108790800b01bc7ef80712026166c0348ecd00060004002800704664a8c0e481730e421cfc3aa83af08d611b409592bd85a240aa95dc033257340141e292b782a2408295ac23503914ace2a98668a5630df42b6843d07214abe1e28e0f0927055481044918922132424952ad8c9e16042ae52ab887e0e42952c2b925494aa6350869b1fe60a8481452a78b2e11d41d742e18efa1bca16fc2df06360b82952c19b05614a8e0cd823303920294950c71d0dfb1eb437e529f8026003c093529d801e04a2158c59100b6072a156c2b106260ab294dc4f1238b144c293412f80e64712095c12f003604aa94cc0d301f519ce27884b30a4d19b633985450cd9181e010878a8c07181c2a18602a52f13d4365852a96bf196c32e8b5ea52b05b4069878aa5271b5429652918b86186a947c64f0cd54a36311864283030c5c188851503014a2e27a86d4a5130d8c1b281daa50f034c09452858a82150c30d528382a6052479652818e7e1e6293fc57d235d49f63dc874d24bd49ee2c7859120d506b60cc8035043e06b293cc0d302011a2e35686d68d0f1a1c2a6868aa323057c8c884daa4ef16b40ed527586ba477a939c31d044d14be1c084f109e60e8a296c52f097e14b239ac7b30e6949c6168848ca4df05740b8526d8a2a149a216c42d0ca549ae0d08209005149a63478d82a477014c91d52678b3a1862932c2b70395498e1ae836ea4c3166c92fc37f0759497692e869d0d3642f292ed0d10d42454292dc5a70c3149661bf805f075d495e139832ea4ab1a4c34890b4a4a70c5c1948224a4a3011c07e524f833e16a42ae524d86d61b52925c61f0dd9492606d847b086d491e376807aa48b16a403281d6927b08c4060491f927a247c32c891c927b196c32e893c8e2301ec38892438f761bba393c7ad0e4d49062db81c9247f187c3c847238f721c8a91bd22b246e01ea91ed2210eb948ee1bf83ad247301ec3a692378f721bb291ac01b004202ea919cd8524631a3c6c4522f840e0922916c7c30ecf1ecc3b346518aba1abc32884daa4570dfc0cd87190e9a072c33d83aea45316742de5227833246f40d847b18f861a94372c6e50f61489627186b4a4470df41c743a986fe0ea2910c7b90e99487e26384d907f948760cc81ac8d6b1aac35a521b990205140998be100c6328a90cd219178604cc5e05219828a04e463346b78d560ce435b51878c7a15ec35f91870bfd485e1be8565071d485637c8712a30f1b541a180c1234a461c8ce82070cd60a7c112521381a603f2908c17f06ca0302907c4f9072a0ff28e1c33d0bb61aea0bfc15f02fd1b868e1870a8d8f13fc36341058d5a1b14363864f0af6157207fc0ff002604121bcc19d0082160c14f81bc86ef0de418883768dbf003437086de876f01c41db47058f661c121dbc383091216ac1db520d833e0b340ec520b8ace06b2904c5a303b1481e2ba85bca40b16ac32782d10d11480e13d832ea40309cc16d51ff808e04028fed1fd214e42a434a90b0a3fb47f488c8699225547f63508697224147ee0108128a3f30d341a881bea3ef034c09651f5870206740248028a3e715f41fc83a2a3e3081c11247a58f721e9262ccc5b18b2136a3a4c77d0e9147be3dd87108e2f035419746e38dc61c5a046c163011947b62d385af049547ae11d832e8e1b1b9c38651e98b8618628f3c5ad03b147960cf81daa3c7036409351e181a6049a383c4f70e0d03d607a80ef0051477e103824ea3bb16ac8edc383076d47661c185af076d47060ae91c0a3af067c2d781daa3ab0d141ba51d38e8e1be63d686f8a3a30d1c1ba51cf82ba46fa3acc7c90eb11e7e3d6879ea39b193c334473189e60ff2375c6eb0e61472e27a834d23931ab436351c78f761d128e2c5af03b1002e00580010ad217741c7879f0f5a1d1a3b5c77f0eb71f243b546e78dce1d6a3b8c7890ee1470e372876e8e6f1dc43c48736a36705748d951c18a0246fe1a28170a37b1d243be8714a3770d0c8cc51b98a0245f28d9c503236546de3a287bb0f2546d60af8163017546ce1a98170a363196c19c86b8a35f170c2ff51ad8e5e1ecc3e151ab8b4a18628d4c2070495469e2a08684a34b15342a98618a34715042a18618a3431ba43e3519f8b4a1a128cec34306dd464e19b9192a33706840d1832ea333081c115519787ba136a8cac6ad06a217ec36446218d5618828c9c6ab09de196c35c519181b605fa396c7c10e59463e1c2838709b5463624d84290891462e1399189840e0d24197478b82e205b41a581008c4313bc35c461f8f721c62060c61f0a96188205fc0bf0032030236ec6dd0f1614fa8c3c35d0da946160698028a307057c0c047bf8f821efa8c0c06101751c263e48708a2ff0d041b7517d82ba1c1e1a781708dd31ba4383416f82ba05ba8bdc3db07f545e62e7832909b5) (ReplayFast.packedGroup 6 0x4d160cf82cf0b5a0752303c5010c0d4bd60cf92f48ecb1f043b253438c4e16da955c37d0aca4aaa994c37f26514bfe97f9020a68301cc8ec533f86fa0e4299ec19b03954bf60cd859125f94cee1a6832ea6730b4434352e985ae4ba293bc06f033e0b5c93b52e9800a1a74344864f20514b062bd92e89c1f383c0a892c0a663011c014532ba65600128dfc0050d3646fc81452ffa5fe0012097c19f025d4cae34a902aa65311bc1d752ff8d423fca95ac19b25694b0670792c125fd4c9625e876f8ede1ecc3bb52c1a656408470793311fe64b042408f75009e001423f902b0b1a080434783b9095e40a4816900505421594994866d0b6e1afc31a9024a58340849988ff32656383c002820102723dd403880d3025a0acc16682d11fbe40ac0cd859100a2072c38d87210f761cfc3a28799000a08041dc9325200a0f8c1be8565258104be166812ea66f164496c533580da476a999c5650b1618bc2db532ba042383c97f932b1eea4cc47f980050b66034c1e88459008e0404150902925be1a3c81552df85a24b7a980c64f0b024c0297ac5ad25e94cc60a78e0ea65f00142c7837f075e11ac99752d5800a189431a862f25aa4092997c0050d3a1a5c814902b265b193c2d68682a65704e470753298066001410093278f2e1bce3be86f300f54c9600283b9200a15942c685b70d1e189431a862f205a40a48129027264715ec990c5c30d7e17f2940c6f5250216da98fd2810de94c2631a85b6a5f71bcc134877d0e51114622884da8f3b1eec3ce46fb8f721bea3d3c7ad0f4d4b7610e856907e64b4a391c72304d1408e061878d846209a20edc19b2611001681181db000a019c70780711eea0efc3c6400583b6408c0028063263e3dd215ac3c72009001681181db056a383c9908fdf2026166c97d80691d9a012c0f392d90e321ee4376807b25ba001481052d98336079c96c52fba5f6383a990ce0f00de4bea95dc2cf0d0d0ad680992bb00ca3f7c2cd8ff300c63dd41bf804b05694aee95d8e0ea62f15cc2e1863b0c014af62c9840f24bd46fe32786848f531ea430941db83b6383c81183c3237d4ac60cf812ea413067c9044469807e0202232c465098211a2932c05f24c946fe80981db1c1e408c98b931f1eea4b847ef83cb0792408480291bf010200fc0a48f18a37f166c02f837f198601fc0a48f1901a64af41d7874f0f761d1473a8037256240a415092990612040427e91bea63f0f2c09e9020a63b04cc78c52bd88d611b495e812ca63715d498cc63f24514c5e7f983cb02a6408298ad25f262702a437e8750a62313f40b6530f8aea4c362cf85bc856b0ad41e5902108de0ebc3a9877d0e3e079433e530b8b7a15741078615049d4c260e4826d0e471c8c38c5307862a0922981c35b05b20c4c1b752fd856a072a97bc29906114bb624182d102554b96150845b0cdd4b6e150830885270a64149832ea4cb4b3c249819b24c94b4e2e085dca58f153c2a88028a5730b0c19752b786fe0ae4953867d09274b1c3a941dba046076c24993030926157c2d185bd03fa3fcc9068f75256e40142b492d320494ade1e2878ca523014c9674493a5724bb424945358d7e1b52249c5312026014c97e901309264adc02992b925ba01ec29a92911fbd4b568f490268a6b40ac029853525ba01ec37a873f0eaa4a9c7ba920d2577053c7f94493a0264ae496a84931fbe014c94892bb00f54a4629b85310de61df438f81c9046208d4813863b2521124e0cf849325ed4b5602985350a624b7403d86f50de61cfc3be87550e3e0ebc23592e51fbe4b5432792daa5cb067c97b92e525b740a42b692daa5cb193c9728688a5fb168c2cf8fdf20564adc96e9236a57340942b492b883b7408c97e81daa60b067c0ec52fd83fa3fcc97e930383ce3f7a980c45d054219ba97fc1451e314bf62d1920d25f704e47ba478d828240820edd02303b61e34976c5a10ae64bb297cc19b00a249962cc9264a5ef3fcc97ac2cf03b14bce1be803307214bc631d859d0c394bbe31d91e88f1b408c0ed901325de3f7c95d859b0336014c97881c904620dfc03d923b0dde1bd437687bb0e7e1ee43c68755245640ac2cf92d50aa6192c29f860d204e18ec30e52f180a60dfc39087190e7e1ee43aa86ed075e01ec25192dd20414bbe2b985a325db4b4c2de52b3a56617f2975c48323ed4b9616b92e4a5d3193c35f8668a5a7190481641dba04640940ed92d31fbe014497486ef0f761d141dd900506fa00cc1c783f31ce94ba6974807aa5a70efc81085a125d64b4c7f95243a4861d12975c3bf09254ba601983bb20094b9e0cd85990572072a0edd0252046404c1bf8053256e4b7403d86f50de61cfc3be87550e3e076c159867d1fbe053c7f982cf059a40ac9538f74a5cb04fc7ba52d78c9e1a0a957c6250b7919f60cd859b0395076e02992dd00f61bd439f875506fe01dc0ed8f75254e40ac96b8fdf0b364b8a0edc6f30efa1ca437787bb0e8a1bb43dc81db1fe64abc33e8fdf25c3168c90652af8de61df438f92e109063f7c096819b0b3600840e4823104663b3406780bc83b70dfc96f902b0b2e48ac7ef83690b46067c0ed823104da099c2ec92af071e401296bc5a3205a4b5c9728593204e18fc8d252e586fe4b8e96683aea5c30b5c96fc4830d0d4b7601992da8cfb40ac2cd819b06fe)) (q (ReplayFast.packedGroup 6 0xd2c937502789ee05b2812c40b08123b52810c75525d20722809c1ff03ca3f8a802c5a903ad3fce31c90169fbf05cc7bac2b302551f262cc9236887701bc21d47c180ae4a8a3ddc15d25291e2e0ae878a839716440e5474d8ac21d323dcc5c3230d1ece35891788f5b013499b47ab8c564b723c7c05125b11e261c092ac8f0f017c95b477d86fe4a9a3bdc68f24a91de60cc920a8eef1aac8e146bd8d561af20d8c199036106ae0cc81aa835f06640d7416982b205a21c5c37d07150e361be838c87270df41c9417782b605da0e6c19b039907160cd81c4875f0dfc1d741c9833607220e3c19b038d1d0635591b08d731aac35c43ab86fe0eaa35dc6ab0d751ce63a087388e7b1e2439e473f8f121e1a395c73f0e551c0639f87008deb1cfc37a47538efa1d4a37fc77d0dfd1d5e3d587568e5f1ecc397473b8f821cea3b9c7c90ee51cce3e487328ec31eb43b046f78f761bda006c7b9001914fe3c7853e897b1ddc25e47758ef212f23b9c77309791cf63bd84bc8e771dd425e430f8e7a0c3a36dc73b061d003636d800c9e33154c2ff4ecd8b36017c205925e9ceb05749884e0f80b24af2663c4f724d93316256929a8cfb017c33e4cc3833e4a22660c19f248910b6357842c835b15ac0d64799870e49223a2c05f24c11b1e35686c68e430d748ce4719833a47e2383c38123e51b260ae870681bb058406e46538d5e194a109c1a10425075e0cf81d683ab067c0ea43e1870a0f820b5c15d02d505b60ae816c837f06740df41bd833a06f20dcc19d037106ee0ce81ba83a7067c0e943a387020e8a2e7c6b10b9d1b1635686c484ff068c13f4437870e10da0dbc19d036d05f60af817c8307057c0c1417b82be05ea360c6ad0d91188619f862085af01bc16b448980de4b82117c07323ad076627f919482e3016402f8ec4800f0c8c18e82da800b331c0028e0f19860764031822f2026001c02c805f1d9a3f7c0cf81710d8207fc24446c1845e404c003805f1fbe383c0ec806302e200146618081007e3c6473a81ff205a3fcc166830706da05ac0b388dc82e308bc809800700be3f7c0cf80591d9a383c0ec80631986331c480817109133fcc16681d3016a090411d91e3065e110e1828341060d05c60ec822f2026001c02f81711fbd10ee0cf812b016a074a117ce0f045e0f048104391815a00a215ac17301550ac6299860e845f076400286a10d2a1a6c7f9902b2052122490241d9800a07647f98e0f1eea08bc02e9013078210ea117c1d9072108a61148315045d07660ec8e0f056240847ba805d0782404a0ecce0f0562076481042b19c1e0ac4975932a85633dd47ef805b000e00142c8819b1c1e0ef48028565056a07a40e582b1204e1c842d3873f25a90ad67ba8fdf00b6001c15a902105660ae481585ab237d0eb603391da856b016c15a4391856a4bfa1c7c03b25550ad670781d98782001a0e5c1e92481001e00390131c1e00140e58ff303b2408434a869b205640a497582d10c9e4b8c7ef41d9800e072c7f987991e320ad400290130b1e0dfc70783ad20561a3c8169029078e401401d81d91fbe07a4920922b204e1ee43a18791071e4b242db83e3204a189499142958b8617f20ecc00703963fcc3cc8f191c1e00143479029078e401401d902d056a018c809837f198e330c0cf92fd059a1d3c183830503a607643dd836b06da0a542a6854f0a82152c2d48745065e409c1c8838f041a110c21c83e30cd20f84360847a875b072c7f992df000d072e0038107000a404c2c78e0f198a3304350869705fa0bbc81082b5078e40140b88fdf039619f41d68f1882e3001435087192041001e7ba931d1eea404c00280071fbe07a495b902b02e2157c2b18565056a40a4802902108ba193c954866e82e3404c00281e9256e40ac2c7837f2482409c2d2934b0e7e1c8433e810f075e1d4c3be87972589001e70780051986001c7f992eb20561a3c34a902d2052408497b845b054219b407f850302e1001e00290130b1e1a848109309000e0ad4002869d0d2e1d34814902b205a409422d92c0a613404c99792fd1fe5462e1b0918a848701940cf92450b5208f41219352a5ef0db497b52fd9c1e4bac8158065033e0014809858f06fe0ebc953846b1eea0b340ec81d30b52110c81352eb80ca4bd2962c0050b1e07a492085b7204e18942d292c526964ba639f8720a59307a498447999c1e00fc002806301a64b24814868f20560b4497541cb856a00142c7837f0d3a1a5c0f69029205640b422d864f258240940e58f7525fa1c8439f87550f320ebc2db846b0c4e4d3c81341cb856a383c002858f00c6034c24181cb269e1ee4813879126851d360ff93088e331a5c81585ad09064ba20e5c19b06fe1c643a681cb075e0acc235812ca6ab0f74200535383b24d46160832e856b383c002856505694b8e002919f204e066c2c7837f03d208d40e487210e7e1d54971409782ce025a23ec5a508fa467a9a7c5a50d054d3615992cca69700142c792d58f324b52920c19b046a18bc920476fa47e16da221c2311c1e04ac09681730026020405a8ecd257a103c3a886fd015510ee3509020875b00ec1bf871b0e421eec39f87450eaa0e3c1c883af075a110c21d850d07b212f43b78476a3cf020400880bc85af067c16b91e6a693001c2db52d5a5aa16da9a3c2cf060d) (ReplayFast.packedGroup 6 0x3b1402b8ec925d64074347901b071216cc1e6854d0a824b9478b8ed302663dca769c065059a04b400980cb01013b267f886970d3a4074996901a9d8b001431c805700ca0f042d793831d8a3fd409792eb1eee4ac40eb9037058e08c43478055206a40e437d875d08420f8c1f590310f7215ec35f824f041e081c3024ec58d2e1a7481b92d720693af602b8ebd038e405c7648ec51fe13b26244938a9d8b1a7c34c901b2646407275ec0570b66071c96f869525d64072739d2f71ee5015602a9194871f0e3c80b83cb20290e3e1e083c3205d071e02b806523b1015e02b8ec5000a071c7658171071e3b3c0e38ecb07963b4431c83c71d92166c0f492610f22488430f81c904624cf415983af0aca072c76a867b257e3b625c6c35f06e90e3e00280571d8a071c765838f0b3605c428e929b204a2e3476883c91d924dc476983eb0ad2109c3af875d238e48841c5849b075d2e3634a869b20050e3e31c86370c623b4476993711da9071e1e083c300ce0ef47678ed11d9216440f4863924c21e4c3c891c70c3e0e3c75e91db0b56169c76c8ed5254a08d475f92a1038d015e02b8059000a102c5c68e731fc60f2c1e48fe11fb614747ef84250ebe1d748e3922124be383c1d585311fce126c9b8838b07d63f927efc0050c6e18c47f293711fcd39ce02c840b0b1e18e492f874f0ea2471c37e8761084a146c28e8fe1078e3f6c2b284b508724cfc001803b014e3c4c0b9938725792e36002805700b2102c2cd8ecd0ea21d5437e92e91ce60f2c11980ab171a3f7c0ba8f769fbf0164766875525d2166c119840b0ea21bf45c680ab0ec23f767ee851d08493f7631b86311fba05d49b88f7a9fbb05d47be4e7380ae0014766875525d21d4437e859b00b2102c11991d701562e340f492c4971b4e8c0554a9ba5c6482a380c569010a00dc10e809923a6488a02bc00500ae3f749cc851d07820f0c033936b1fc618e4212875d0df64e5c34a869b240a3fac7f4805502ea4d8405582371fcd015e02b83cb078640549c5805707960f0c3809015000a4b741e48063029239cc78b4701a02a054c7f84599a34648a202bc0050b324dec1c480571536405c9548ff30e024dd49304a9b8782019c9c1902f0b2207a4922937680af015c8098a9b07823fc47f9870106d246fa54dc057205e3fd411986390b220da40ed4599800a125c9b7859926ae0f349b48a9b03d24dfa54dd37f0b2249149b94599a6de00142cc901725523f7c34a869b25b24d8c9bc459980c6015c00283bd26d22a6c28e81e904661664095830706be460c28a84a31719166600282b305a241042cc8691039a40fc821871d0ec210948fc87b924812a6e0838497000a4ddc54d53a382e63dd40e64a9b9536052478e536fa5be4dbc9d0d3a1027a3dba9d0c6a1273f04ec7bc53718b3a4bba922c175248946560ba80aaa0074dc476c4e73800a400c73983ed250e46548fb82c9230612fc26583fd17014e7621c851b09694da60339368a72f3f8c9cb8fe0a5bf4b7c80b539b87d6485a9cccfdd07823f829bdd39907824dea9ccd015077a401a9b4c40d26d2476c34a85ab0b4e41229cbc6a11fb14d5e24b83bd26ad4e563a2923d083d4e4e21f838c812f00ec04283ed012d4e462b985bc926f11bc49b4b45945604245a2538fa34a1a329c6c761084d4e2e24b9357a6ae3dca9c4c31524dd4e1e0319286a70b0b0c0965383881a476c2d39032a7030a8422f537f827a3de29bec5a723b52a6e8ca8a9b09422a628ebc05723ad4dee1e39002a6f3015c8eb901ca40b3db47f086950d363fac9028fe8a6ef16449b99377200d4dce2c886950d364dcc9bbc5650c7216dc9bac7910c3e48da9b9cf71201e48148065371a6c23b5a9b7c3b723e54db627983faa6d710348ed85a71fcd4da620691db0b4e40f29b3d23d08414d9607880dca41700dc9055363a0364d86327934ea6bf15b499f4493a67a124c1d7535d821e0eba9adc23303914d6618882e2884718dc2114763899614aa380c5910b36405a211c0ab08461c043b15357827a40529a9c17b06c60d940e9534b868a05ba9a1c35f02f54cde23a9036a65f3ddc2368f80a65709d406e4af59616045c57a53238b3e4b5a98ec27901b9404e8098ff703d23f62988c50102d94c262989222a5ff00dc2c7920b25960eba97ec4cb0a4d4bde237847120394b8e3b08746a5c314540be52df8d423fc296ec51d20294b66206840b203147ce8f98fff0d2a3fda96ac3dd01194b2665e8cbf09b54b160ba8f78a57b05d47b652b782ea3dba956c3ed24454aae911853124bd4aa680b81e91fb94a9e8db9260a513189494452a3a4c2159401d8793238e4cfa7efd0171d963f747f9859100ae08cc7ef9245031e076a950c2b323ed3f7e7ef8ed11d963b1431c929ba4921d127efcfdf084a1d7430f92212536405c3a28fe2a53748dc7ee8171252b163c92f523780ae08cc2c881c89fbf3fcc31c8fe30b3649147ef9236a5131d8421252618aca16da92ac58f0c72497c924d23d0849491602b823303924a8405552418c7218c481e52378e8a48ae249867ca4170fb490b5021a0421d128f9c69923e547e631c8637207547ce3509040a3af3b342cd82332041470e8d2934ea37f08cc0ed51b18da20dda8cac0d3250e04b48c3c36322f314548c1502d8b3a47a2815c4f72053))) (q (q (ReplayFast.packedGroup 6 0x452a810c06f1ef9407e76582011cc940762d781d6a0333b2c732901903e6411a80dcecb0272399280ccecb1cca406c865901903ce422280dcecb03fa399280ccecb1cca08048ad8579091206f47e7829d1da304d47ae4ecba2663acc7658ed107820f1c1e5910f21da456c31c8f738b1e0ea2768cecb078e3acc7688fcf21da00dc1f68ecb07820f2c887915b00ba18e40f486791ee64222768ceb31da2432c7658063078e43b41e083cb221e44cc8ad858f07da482c31c874707521d840f484212112102420582cd22d630ec77f500b8c7216da768cecb07963b427f9d34924bd3b468ad91331d960f1c87681ff1da23b2c7f9915b0b1e0f048874ff387963b2a7efc035042e48727b9c0650812102c8b584551dfd12f63b384bc9da7160c0de4ecb9b8e370c8a58f73208e01047ef80672016456c769908925623b2c2d781d723163fca765d00b22b63dcc823804122963b2c0de4ed39da63f7a807c4bf091d40361a49198a0170f0c7ef5007808201947be50038af206ea7f9c1bb1d97160c7654fdfa0063dcc823804122960f342bc81bd1fe63dcc823914b053a3f7a801c3c922b63dcc823914b0d3645bc350837921953dce7b991331d6600d410b83bd221e0f248ad81f50ace18e43bc858f200347bc3c985b69fbb102c92a4f739fba3dca7ffc4c90a4d3f768768fdd1d653fce0a990ca9fcf04bc24483cc9fbb3f7401e8571042e487438a874924460fb48994fdf82923d727eec1f503ba07c48ad90890912432a769c3bd078643b48ad913303d23b4a7edc571243a3e068de933e9efb168c2bc8f77a60a075c0de918b03753dce7e7813d22953dc62c281bc9edf0d0c1b78f17863a08aa76dc58503753b6603180809daf01040db4ed5a3de06ba769c5911da33acc767c63907513b2e34d916e9d930ee487691330c5a4982202c59103de07221ffc3ff09861012763c59b00be08d420490209d7f00ec9c94ebd8be6190a61dc2450b5247921c8c0d307224a1a22ac24520091146997846f266d0ea6953920a838f115422840ab80ba4ca202bc0ab1d7a3afc02b813d1d9d015e00280570156071c7658ebd1d7e30ec61c806507963b442c78ec91d8e4bac76c847526a61a3c76b8edb0536090c81283a9031a28aa764c0ab1d7a04ec75f4ebd8156001402b81c71d963af476783cb1da20b5c76c86971da63b1a75ec2d71db23af476884890d323b1a75ec2d71db211b428e859700ca0ea42d49305059a054c76343a99daa409431692490751383e2378f6e997f0d6c1b84693806e0fb433cc4210ebe1d748e39221255516fe02c8e0f046e4c4a211c273054d0e3e2d681d6856b083c2ae40ab80ae108c975838f00b2001420582b507961224055875124be0eac33c932f08de40da055c0650b46075c11884890dfa1d843498fdd01550ad6002805708464bac1c78059081601942df83c7056a16a4660930504620b3465f925f0756163c33c9040997f0164205874f0ea2471c37e805501523de47b8800324aa15949ce933e856b001402c840b197e412470782370ea21bf415a80551f0132fe02c840b0b2e497c3a886fd056a4d4c2998f7d046e3de42cb925f0ea21e9c31c8612856b0b340e9812b04620ad22dfc00508460e3c02c840b00ae16fc817858f24be1d4437e8693046208dc66090328d2701540558f7702e60b3409545bf800a015c21192eb071e0164205851d24aa33346659041197e1a44121903f0536410a299c17508ea28aa211c005071e102c02b80650a660f2c2d183c903ae4c1411883611d7a0b5c9a985bf26e2108c8038f77206201541f586370df61d74210442380b2102c28e81531fde3fe495b83eb084516fe11880050816093c18a836f0b7e3fd47bb836902ea28522dfc40b0a3a1a4c2df85730ea24a242de4ebd80ae0e3c29983cb0792168c002805908163af49b88ec9200e40dc818859707d618dc9b3925e9d934dc428e8ec91ffe3fbc7fc92cf07d618dc9c687509d931a7c34c904b209e15d431f85bc9d7b015c1c78533079601942d181d70462001402c840b1d7a40cc2c986311c1e1d443d386129d7b14740a98fff1ff64b3c31892488d27102c28e85bf0ea21bf43b08055084a3df43148f7a8b7f016470783ab08de3df2299c38f00ae16fc2998ff70d26410416b939e8d270f1c8048005071e016420585970d26497c81f90430ea21d8475e87b923f240ec1f584209d7b00141c7840b00b2165c92f87510f4e40f49208ebc8a67015c032838f0b7e0f1c00280590816163c92f87510ec23c5c299863903fe10847ff8fef20020fac3478ff91ffa1ee47644f17881601642c7925f0ea21bf42d682d703ae08c405592b703fe14ca764c40b00b2163c92f87510f4e14cc31c81ff1ff63af611b86128b7f16fc8f982d7274114ce02c840b0b1e18e492f875124421e9c3c892610b6e3fbc29985630d2e3af4806900f26c2402a2dfc059000a102c1d2819f079a3fd481786970d3a163c31c9037206a497c2d6878926c21d442df90330f4e3af2762d23d24bd3af611b860e997f102c81e92412492383a3d4c23712211bfe2a585fc871f015c03280051d7a4dec1c786391d8a32f465f8ec925d64074347858d2036407c78b81d7260a08c41668f730dfe090c14dc29b06da0c2237fc00525b2406402a86ff0f513c5e75e937b071e) (ReplayFast.packedGroup 6 0x104a955d2fd08014aa62da86a29da3151476852a78be24722950c7c70e7e147a94dc5f304554a262738740a4e7196435a5185854219b28b7c07123c1456e2d2938ea2970d1c844501b86ca406a386c70d082544ce939836ea21f139c32c86b8a1db196431040f781ee05ba865c5db139d42261ae8374a08f0d74127444f889e136a81bc4f726950aee08782baa067132422f44ad8a2612b2812c0eb02d1406e05a9178895b12b42944fcf816a093a386c70d02ed3d762d181d49dff1b943e147c58f861b94354475792ee06144f143f58f8a1d5c1fa4ed18aa617f2765c35b05fe45fa22dc45b0cd9399602281b69b8f176c75a4dc58af206e26e0c4f7239d26e656d8b75012626e239ec4f724dd1cd62b88fde8e2315e436dc041037511560349184880f166c0e443e98cde19a4139933a861f1c447ef42a380d630ea055d1f507a1029e018871122e501567658e6500aa029c068908900a23b441519047006201ec17087970dde47bc8e380ab226608148ad83bb21da15c499f81af1b8e45ba102c5910ace402a055c0ab221e115402a80a701a242242cd8ecb1cca0a8c823803100a23b446e08dc5247601ec37786ed238e47bc30f9221243a06bc33e81c9075e0cd41388355040a1434187825722d6456c1e2913321da101c911933f07d210a439e40aba21e115402a80a701a242242cd8ecb1cca0a8c823803100a23b446e08dc5229601ec37786ed23de187c910921d035e19f40e480ab066a09c41aa82050db61cd4759c2e90575115615190470ace456c02a855f08a91dd606788f48e3f11149af42a39d963994151814f21950a8e7658e6505460a740a28f5c8547406c7e790330e3e011406982a3037a06dc2a3926b04551c7e7658e65014e01a409c8fce8a7b104c373877488ab371c91440d180d61152053cecb1cca0344844871f014e07848128045208d029e7658e651dfe013405390ed006601ec376861f01a242249ad853d1d96399477f804d014e43b4019807b0dde47bc38f80d1211214c42c8915b2502411c7ef8eb28a7b14f486547ad868a0dba053c71f01a242247658e651dfe013402390252512452c1e2915b014e411c01890368dfb187c3d640a781a2422438f8047204a4a248a583c522b6164422c8ecb1cca3bfc026904107720f8c88791331d9a102c3a8923b272a1bf4001818d014d409638f80d121123b2c73281e103d607bc82390cb204a456a944cecb02a2399238fcf5d0e3e456c06890891d9639940f7802f1dfe013481bc6f3246d1c7e7658e65005e03448448eff009a079c81b910f0b361e3c379c6f30e3d4a06022902481a303448ad853d2196122480d8fcea4ab145c8c1524b8af248a28b7c0550cba48a42ba916e81a303447658e65040244cc066863911f949262c280491eed49160eb918b26094836037920c8547011415181b7069e4a628fcc0450b060a940de51738ace3f7a820c58500920e8a068ceff00aa03448ad8dc78c7e45ca068c0d10a7b3b2c0a78e6481a33b2c732820101a24ac482040d1a1963b2c73282010c4a01540268dc71b860b3416382c11f9e47e4118823d065e49140159249208e01240228eb321da3d74042837d0aca034403d86ef05c21b7c3cb853d0b6d49260158ecb1cca08049245245a1963b2c7328201009a491482380312493159c03d86ef0de2491e8f78727035e09b41408367061149167658e65052e3acc0db8ff3042a4bea902c72704d145ae2c7916aa3f301542d481d700e64106820910ea2d700c42b391d2a0833acc2c78ecb1cca00b491d840b22653b26109832e8b97172c1094055a2d63b4402a915b1d663b24823901f8ace162c31790011fbd3fce016804d00f53b267f9914b203e0b843cb8eb322d601548ad858b1da23b2c732913320823b248874ff39fe6407c170879722d601548ad858b1da249842db90ed0abe158c350804922de432c14f81bca03f3acc8b5805522b6162c7688ecb1cca47e4029910f226618b41d490ed0772407a8fccecb1cca3acc0168ed100f547ce016858b0c5a474e940807aa0673d7476581451cc93fce02a915b0c5e45aa308c58b0c5a10247f94055a2d618448878ed100aa4224763913280ab474c876916b0c22443c2c98ecb1cca01547688dc71b8601ac8f99047006240ca8f9c0491ef9474e8b58611221e164c7658e651da200cc819d23b081244ca308cecb1cca184402780511f9e40cc84451bf842e09a2308c611206e3d72308cecb1cca184401983bb21d918468b58055226601b47688ecb1cca01ec37786ed238e187c29c90891d6618440228047208e413c87646119b8e370c1dd90ed209e3df482345398b2a4ad202ad16b1d96399477f82370a72432c8df861f0df6184484484891f9e474c02a51bf8a72432c8df8ecb1cca01347689246a37f3b2c732802b006200bc8238f5d204b15e4309c29d037914e67658e650a7200cc87683c5204918462ca878e8a733b447658e65009a46fc376916b046e47cc3d291330c62184429c8612a3e745ac8e9c40d226546fe765807b1cc946562b89222a09f15c4956504b8b2641060168409247540ee1ed85cea03f05448a5501980f6492c0e44ed1a032407c8ad8ecb1cca079c0fe81f32112432c8238489008a3b447e750379d9639940a683bf229540ce7658e6509120efc865902582aa)) (q (ReplayFast.packedGroup 6 0x4fd2005c329063e183c125823126b600ac00593bf27d215ac90e87130e4e09a431586371afd002e194831f0c1e092c9ad8317045613640b084c702c647d4201804502c605848fa82310056002c9fc9400a53f0b3494f53f98c56058c0b091f500f61bbc37891c70e4e4fe2a00cc251a8a08749f953f984d2087463fcc0d0ad24f54911400b809e014c0b1816123ea057c9fc800b0252049c63f82cd27ff31dc0a58d1098ff013c005812f27fe12040a5815518fd002e31585c117fe002c64d53ff8c5617046048d0d001708741f9800aa7f3013c0298c891ac632a40a5812f1a454fa69df8c0119a618ac13487250f3a1eac65d93e1808e31a49dec16102be052c09a8cb919260b34093460f8c1e4fa49f093f1062e0ca4115935b277a4efc9fc53fd8056136426784c709aa01ec029815525920efc66453fb808e31a29fcc16302be293411b80c318714fc65e293cf0402075c2d18ccaa7c34fa430793e1279e07cc0fa81d70b462f829f0d3e1062e0ca4115935b0c1e4ef49df862b035a1c4c3cf872727ee1eac9f4816302be4fc40618c44a7e34efc9ad804702c6057c0618317065208ac0ae8c35018a059c46753e1a7d20c5c194822b26b6183c9de93bf18022ee40f98317065208ac0b1815f27c229329f4c317065208ac9ad860f277a4efc9f48c0127e207d40ee8c1d23e630129f8c56b008618ac2e0802b27f248729f4c4c709b24d6c0218403062e0ca4115860f277a18ac2e093bf27d24fc42b581ad27f31c4c3cf93d50bb94fde11b8268a7e3010c9f98cbaa7d3010c9f893e919754fc602181f503ba2b4c1f98d3d23e633929ded3bf09b2131c6128cd327e22fa402184031a8a0fcc52981f503ba4ef29f8cc2509b2057426381f312c64fc4644804727eb100c6a293f387e6294a9f8c16718494fbe0618c58a7db0fcc911460fa6b60c5c194822b09b205840ae84c702c647d402284030c1e35146128c8907e608749f5c16712f94ef667e8dab23e7168c0eb460f898e13640b1816123ea100c9ad8041062e0ca411585c10c5647cc5dc860f180a075c2c485a3183a08049de460f83ce183a8f9c21d23e64fa61f98ad2a3e708745e893e919ca075c2d785a31a6234f40298561040247cc69a53e9846a079c52653e787e64f962b493e38f561e843d3c7492445183e0b1815f046a165402881c90e3a1e9c30780c317f2103460a53e1846e030c5fc53bfa7c24efc61053e1842e087466753dfa7be08dc1198cfca7bf136426784c709aa30f411a8c58a7bb058c0af80c2a7b733941198c44a7af05840b193d6a78730140ee81e91802400c60e535ba6b60c5c194822b02c2058c9e18219043a4f5c60053d982c6057c061823120314f0e9ad8317065208ac26c84c72786100c9ea8854a7af06ec0ce8547005121560b0816310aa215c01453d5a7aa0fbc1f58c0ca7ab30541f98d34a7a705840b1882b105a00a29e1c317065208ac9e1816102c60e048fa802910564f469e683c9279f4f3c0ee81f317914f3e65a81e717894f369e681f503d232d29e6cccb03ba33d29adc317065208ac9e1816102c6308467c935b00520674667821727970774415535b862e0ca411593c319f230840b1815f07020e0c6a08d5f006e166c02f93cb199e085c2b881dd243a4d6c38753cb8a8e06ea9adc61f26b64f260e492d118a94f0e26c8161098e058c0cf80290702151c20193c318424f240dd8ccea7930e046a0821710ae4f161f68d7aa787131c26c838108064f0c26384d90702100c10c8857278a30341f58c14a78b0e049e253c780a60c3a9e1c54707024f0c10e8857278b0fcc1f78d34a78706ec60053c180be072a9dfc21918014ef60b1816123ea3034020804517722fec95184451852160c0a581b918114eee2d78073249106e614f81b8a77317842f5855ca76f0c6493753b58236048401453b3885612bc2304251854a09429d8c20d049d17a61c0838507f5177e2f485df0ab9199633086650ab94ebe1b18517024605fa9d6c50716cd4eae2a685410cdd4ea61eb83cf0b42476a9d3c363023e05ea472c8d5031223929d2c4e70cbe1af4916918ca74717141f053a186a61b129ccc503273146b68d6828e84a3160c0df424d84a20c74126477789c24a843bb539f88521dca9cec00704954e661a9816ea71713d49c5539789c61d029cac43301b947261a391c8a72701ac0e94fc39f8605d477b5353a6a61f0a9c7c335034e0bd4147538d8afe06ea386c3590c1614441ec80a30e194e2e36791c8a70713ac35d537f854219aa310c7b10c414dee03781d2a6f315fc0dc428ba35a0a2a8d0d369234205a2256c4f109594dde06f816aa6eb137c252851ea6e706e42c1857f0d814dbe2528448a6d7069c14553698bb613ac35e536389d61dda9b0c30d05154d7e214849b08ed4d5e289852aa6a71d9c22453498bda178e2f1855ca677195431052e58cb64b9299bc659244a1f0c3e387670e7e112425c851ea54f0d44953532f89e6149a996c5fb25554ca62658400a6471c240bb531384e2197c1464eff89ce1a9477f86b8a5ef16d435352e584e20a3619c828ca54f13d495352df8b52075296ec06b049d1da621780dc8dd71da4375828ea54f1b2c95352d98d9614b2962c511014605da95fc225257b15fc0de428d851a1cbc3e186b8a56f0d0c84452b587b2) (q (ReplayFast.packedGroup 6 0x14c1d751d382c2057402280fc9bb337648f48dc89bb315ec6e18dcd264237626e1c57b0c9e4b046e88d091b7b170c9274db982c2057426384d501fa4e0407d4d1f859e1a1263fc16102be12040944acd83660892527c16102c64b1a467c329063e058c0af859d0b46092c06147b38a9618123d3c43f151d1e761fe860085e31e9c38a426b8f3a489c911400ba6b60c5c194822b09b2131c0058c2105e2100c6a0826b17ca01049df807f1af61e8e1f689028f37058c0af807f017509ae0058317065208ac9ad82f11a8230840158015002e1e6c667804504d6369c10087a30f66233c6dc47b3a7ba09143d98cf8919f18bc2c583a91af51e8e0058317065208ac9ad82f11a82005c00a802b18421e6c667804504d6369c1008c551fe61bbc8e3920b1af509ae6a0879b199e1e8c2bc84d906520c7c0f381fd19f2347c2d181d704d615742e780d126151e8e6a0879b199e15e464287a30dde1bb437891c70c3e1c9c38f8dbd119e293c6af8acd19f2168c0eb81b90462347c2de862506d209b2566c16302be166c3c793c8949f0efc6428d411b2e4f1475f48cf80a601440278d5f19f2329c2d0920d0296347a3d1c14d00f6365c02983bf1abd1e6e0f987350e2a1d248278d7a85e3308402493bf00862f940248ccf03e6011c642802b073e0e7417886ef0dda47bc910921d035645cc2b782811b4e36f41dd83c51abe365c948866f0c9e370a178c07b029a014c6cb83b91abd002e9ad8317065208ac26c84c700160bc410e879b0086100c03f93d5120515ae2b587a28f57021404c479ba6b6002c18b832904561e6c17847a38c6a07d42c7900103591e6e10e8317065208ac26c84c708022f64395c3ef0f450bc601584d9098e2ee40218041007e100c60693bf18020bc460e93d507962fec60684c709aa3064230843f15990bc60fa87790e2a1d249cd8c148017002c9ad82f10e5630443d58c1d0f36080431a85a7005605840b191f5008a2fec6068561182a4e6c8e387930b6e05342c691db183211fc61647ab80160bc43958c110b4e4d6c26c8161098e058c2008c150c6e1e6c8fa8045181a4f545fd91db077e4ecc60c843f186218fc5bd479b85e2305431b807726b600ac18b8329045605749df8c010ad607cc52787130e4e09bc134823127ba03240c888ce8e570bc4005935b0056474c3d58c1d0b3a1cac015805300f61bbc8e391ef0f3630042b58a4e8f3700ac0b0816323ea31fa395cc1d26b6005400b8317065208ac18f81e703e607f46028c010f36075c2bc872aa3a700ac4294a4fa77e4874600485380a6058c0af80c3048a30143e7c1e70b364f623d5c0530c6a1584100858f23a50bc6178821d00ee4d6c18b83290456136426384010f9e0fbc9ea8d77009218d41008005033245cc38787130e4e09a411893dd0192312c02687aa8f9f13642638401043a01dc18b832904561e8a3d9c0510b224f623d1c0cf12050bc69ad802b05e215ac0f993c700561e8a3d5c02b02ba240c46787cf07de4f540488047001a038463d47a383e615ac7ef87130df20874187800901320fbc9ea83bb1aa91e760ae80e512f9192e921807a85e30bc410e807700160c5c194822b0c964f3c66e863f14b218dc002464b843a002c9ad8317065208ac26c8161098e13540b191f5008a15e4201864b0f3a06e423387a303ce33946358d0107e6111456647a3a7aa294a3cec21d19c234340f393f28c9708740fe879c85e30874005935b062e0ca411584d902c2131c0b1864b03fa0bc48fa857908061e76529931907e63542178c59d03ae08c40fe82e5043a0c5c19293fd19ba1bc498d87270552099c1788a4e8e03058c0af82450185192e005859d043a4d6c00a8017062e0ca4115831f01a2075c38085790c961cae2a9930a8e03034403b8317065208ac26c84c70802032400283ef1205192e068801702c2058c8fa8579249e09ac6208d0d0c1f0fcc380426b864a135497a87a280174d6c00a8017062e0ca411584d9099e0c7c263832509aa1ecc307824b001609ac0f9820103fa1e6c3258cd31b561cac691479b864a13546008c1d18121cae2bc85a325ea4f82325c4c709b24d6c26784d50f660ca418f860f0496002c13581f3040207f439584030056005400b831704560874325879b27aa133c26a93e51a1a34c409792f523b20efc247479b82ba332c69e804507e64fac640464b8c964f9c69e464b8b260dfc10e85c10b461e7465c8d0d0af215a43d583f30aba1e6c429864b0db91e762d1832509aa122497a879d0af24f862ae87a38372194a3cec4cf074a135424a8cbb1926336c1f98475159d1cae02493e084d7002c194831f0c1e092c26784d526b60c5c115879d27d22ee410e826b07124fd40fa81f117c22f3424492f517862fc41dd83c517aa12345ec847508122b5a135d3e91772087418b832904564d6c307879d0c5613640ae84c702be100c5e887ab07e61e8c4be89ed0e5608c40c3826aa7d34d6c03f816302be0ca418f860f0176093a3cec4d902ba131c6128be9043a010c01f84031a8a32241f993ea80170ca4307823126b60c5c115800b00564fa4315879d1772010c0208c0d277e30042b48269243a4fe68f787248f3b18ac10e82690e4a1e748f787ab035a4fd69fa804900862f129facbd1008232ea9f4c4d9098e30945f4821d0086) (ReplayFast.packedGroup 6 0xfb469e91f5199607cc10b807b061e1bc429887272476102c20c902318a100ae082816102c60e0c39a819f005234b45f0802b008e32041dc814d1b2500ae08287351a5a30745f08d771a7a058c0b08383033e00a401588691996011464083d723b2120409a8ca290d3413c4344d2d8e6a133c26a83bb1a5a04bc1df92f5091e4ea2696c00b237e4c64320814f1a594c6639a85af2722002a8dfc00b0ae61cd42d78d718f3a16f23d3c2250c051e763208bf48e6b46fc39a8bd9177235c41c184d902c2131c26a81630f3a06748fa802907fa2f4402283ed17820efc5ee84610f4d1e760058d71263218ec2e1857309b20ca418b84c7044a0eec3ce5319a37e1cd45e48d7106520c7c1258be9046a0eec5ec8bb909b2131c1fe8bd107da29828dfc73517922f645dc8d71001613641948161063e131c26a816303ca4f3c5e691f525020efc1fe8bd1178211845ee83ed087e4dc41258be9046a2c0239acd7109b2058426384d502c61cd40f381fd279e30146768ce123ea4a041df83fd19ca11846358cf107da10fc067892e8e6b35c40058735180a014498c923900f61bb430f853926e2309275fc1351951366e69a8cbb0c6246fa39acd7100164c649b8802d070605840b18735033a00a4022932700a201ec37786ed238e187c29c8d7f1a8a32241f68ebf077e366a993c73502c605841c1819d00520114635814d077e33c239ac02d264e33b46728cb50e6a413e8de904ea64f00b4028807b0dde1bb48f7861f0a72334c39a8d44a6330eec6b8c1050652058418b8163183a2f846bb8cf5005a079c0288d711a7a47d41128ccb042e23b4064830f0a624f626b8c05103ce00b41f6807b0dde1bb48e3861f244614c43c781c91ae23142963c1e700a21bcc29c4d1b83fa346a960cc0519fa33a42df8c3ca523092c9ee5239805a00cc60652158b4616f28b9c593247531fe0f981fd1971313690a8098987700c40168c0090d307cc39a4251808a0942380c05324724a42082c869040230ec0828c19182a18e498c937f1802159c018932705c21e5c2db85890b1a4b1c96041058e024f1426c84c702c6058438091f507fa002c2bf8869005a04141008383189a170c30085fd042a31fc9d986ef0de2471c39393bf22e618e469a8d8d0e3e1afc6c1517391fa09a40648d7184624f7263fc5b307ad31360b181610e0247d42d983d7187621a43808c4d0c7231fa626c16302c247d46b88d7f1a6a18bc9e3470190d2080461d8c4d27c24f948b9901f0e021c549c082e10c724ecc6bf53e590d231349f0820118763324002863927ca4f9c66953e5800a30ec6648869189a4f8410093b30dde471c90593e4989b00b4100816302be163c029923b014e001482593e8820b21a41008c3b0016058c0af8625020a00b462693c527c2163c029916b2476001420493e98816334c61c93d90186091465a53e18402136426784c709aa4b24053901f00a201346b18ce901a2311a9e2c5b302c2058c0554c4d90d2002c61d81050b6605840b193c50e0233248fa83d68e030804053901f00a201346cd8cf10e0231329e2c00b187621a4082862504024e049e293e119a600149f3c58b07524f961dc8cbaa7c3002c4348c3b020a4f143128c7f870605840b1819d23ea00a402293c718e631fc9eac13519354f262a98604a78f0e0c10093c70f26471c9df920b026a31fc65053c7a66649842c4858d258e37329e2c62527020e0c016820102c2058c2e1863d0b4e4ecc37782e1238e1e5c66e819d0afe47d49df855d1aa2482c930871f0b1a360c3278d86a77f05840b1819d23ea00a40228c7b241631ca9d9c02d1fe601ec028804f18fe32543808c36a703080410b9173014e1c4c026804f0e4e09a41188c7f27ba30da082c6250402306460a931907064dfc600856700624c9c37782e1238e47bc3cb81af040a30140cf810507723032082c62504020a0460080310ace0c5c263933f2666498421c865d184a16242c68c290b8618f496081050cd94c9e03d804f264d4dfe1009319070605840b1819d005201145fd8135264f31fc5ff531982c2058c60893190b1e014c8fa8c0d00664c9c9305319980230448b5c05322d521a698c8be90c5e21a45e88bb917b2482c1f687470ec210842068bbd26b7033c8da45bf810a103c2df53198016170c5fa863d263207a45e485a90c314c664348bd118762f745dc8bd90c724c641d453218c7a16948f453198b1216342c78bf117aa4b1e23f91da9b8707d48b948699772002c1948161062e058c8fa8225178a085c0fa901f17d2170c4348d278c7a2fd2434c57d070205840b1860117b218e44348d01873200a261dc00b0652058418b8163258e30ec5dc8bd10afa47d41128bc503ea407c5f485c30d362fb45fa86bf0c7a17fa66bc5a723d130ee1008497001605840b186a10d361a5498c91f52582370c6148d2719ae029c80f8051009a37246808c5d059e30ea960c201185a336c053901f00a201346e68d050e0231826e1c16302c247d41c0820126424b046188cdd014e407c0288dc2a64311749ad93211a594d6e22e864f02c605848fa857d062e0c9435f866b054e4c860b0815f0282053463382d1024d4c6626384d51a1a35246a88d4d0af64b0432786bf26fe1182985d30b0b521694682530b9b9a16b467e52c7871216cc24b83d6a44f))))) (q (q (q (ReplayFast.packedGroup 6 0x32ea1b8c105005602ac01883ed04a20dc40d28d3100160ca418b8225071a18ec6a2904b03ce07f4672839d9a1a4a042448868871b002c082802b015615cc49c80c9119e16f21b8c00b0c4a18c48168d4484a30694016803107c6041401580ab00160ca40b0831702ba058c8fa8225262e09444dc863119a6358c0f98053247614c418742518c82058c0b091f504a2085c66e425182c605848fa8381099e131c42c8029078a0e7452a852515aa07cc56c84a51991069601883e3020a00ac055800b0652058418b816317722f541f68bd123ea08945e29317042e2fa431884090f3a2b6a018c00b020a00ac055816102c600c45dc81a5178a47d45e8937104a10ac601b84210d261d7c00486f7013109465ea803702c6057c5f486310812164c2df8775177a1d7c3ae80c3238e1e9411882b1244506960188bb900562f5408280ab00160ca418b84cf09aa069410b822504a207c49e78bcd09124bd45e1849517e211d49b88ad708122fa2128c3170652069411280311772085c0058105005602ac26c816102ba09445e08371262e487c023920f01f90dc65ea816102c62fa42048acb10b2216c998921e84a30c5c19481a5044a2ee410b802b17aa09445f4840914a9094618b8329034a08945dc82170016041401580ab0ae613640b081630b8618ec98b85ff243e0e0490783c507322f74014885d08822fd435f8bec809f058c0af863127ee09a49688c468063002c082802b015615cc0b08163009e3044029803103ce07cc6028c0123ea485491c8c0d0c4a18ec33c80e188123092018c05302c2058c0188c0123ea48e4606807b0dde1bc48e3876124461dd42988c252476023e205885317f100c6029800b06520c5c0d28031044a01ec37786ed0de2471c9108761232a30343ba8c25262e09446028ecd0b364f645fc404f809e023c0f9831706520694112816102c620ac529882d1a02487a047c04f020a00ac055800b09b20ca40b08317099e131c26a8163011e089496480e1279e31fc0cf848925ea324c24a8cdb08ea218c56793bd00524fec90f40e180a600b4825807b19a61bb498b9221243e0944070408f809e041401580ab09b20584263816323ea0ff4047816302c206740ae837114a625b441b8029008a06cc63b80e514dd0dc60f381fd0e6a33a2047c16302c247d4027802d020a00ac0558053011e1d3c3a88755238e1bdc3b086f50f56027403d81e703fa14dc20480e3071a10e407391d306e1038e6a280e318890dc61b88c6b01a230d229bc193083d023e02984d9098e058c0b091f507fa013c0168105005602ac005808f03fa01ec378872709b2131c1fe800b020a00ac055857302c6057c47a80c9119e030c11892af04d1038e0688ce4811f014c0b1816123ea00b404780e30a6e22743a2925f2612339244ec40908164dc426c8329099e0c7c26384d502c6057c12593ee8a6f4a04029816302c247d42b98489242a189431d88690d26102429b4869a7aa31ca071d28100a6058c0b091f50e961bd403d81e710d2122497a80e319361df46a6486982c2057c6358135029a325467892ed025234142358597244d038e02985730b4612240718409242a18ec29bcebf06e1038e9578678811f014c0b1816123ea00b4686808f03ce3384071875f0a6e1d1c37c87ab1882034469187758c621024210453782c605848fa8d0d02be488c1c685310872489c8e9846b18de04a409a8c9881c7471c37b92230f5614c4620925f01a21024691408f82c605848fa8d0d033a057403d8a5312da20dc3778029238e01140d9838d18de03ac537404f805a002c082802b015615cc26c8161098e058c10a8217009e1bbc37686f1238e48843b0808f01c647d41fe931702c605848fa93d7008a14dc3188421081234446988c7703721c7c6b345379a8a0dc4691871f03723722071c4d9099e131c26a92c91972014c070848925ea324c3be8cda81c3014c9e78536811f013c37692210dde085c10a802d0016041401580ab03fa0384071904b011e334c98b921f04a214de65a8ecd0b364f6461c4251870205840b1819f1a01023e825837f238e085401684d902c20574263816323ea0ff498b8d45244614dc2b68dc904a2023c64440e3a38e085c10a84d902c205742638163197a47d41fe8d3106fa488c29b856d1ace094463b808f92da023c07140e183fa00ac26c8161098e058c0298cbd23ea0ff43ba404f842e0854082802b015603840298051009e33a465e8c9d27ae122402293fe81c3085c0168105005602ac03d81e703fa03846748cbd0e6b34442449281193a04d463b40e184c2097c12981fd042e041401580ab001605840b1837f0e6a10843ae922124be164c07091f526e2334a39ac37f04c2097c12981fd03ce085c0b081630812102c07091f5196a334c9f882451871038610b8215020a00ac055800b09b2131c1fe93171a8a03841b8ccd31a464a0464440e1805a0ca418b815d063e04d41e780e11316267c4d886410c760dc41258489195103860b0815f011e039c070838d0e86003444e88a5095e18ec0948ca8815705840b18c1d0e6a085c05540e3a38e1b7c071838c8e6b30745f08d771ab605840b18735015702ac66547358e6a014c016816302be07cc825807b061e36ac37785310dee1eac62893d90186091467a473580a600b40b0816302be) (ReplayFast.packedGroup 6 0x61c44646f7801200ac047825109b2131c0cf853707fa002c1948317044a1bdc01f875d203a08c438a87251a7a32ec6a287751b364fe46e147158e2a30323aec4d9098e0ff43ae8acb14aa1dd41f68c0103ea30723bacd3d03ea32ea3aec0e10e4a1cd669884091a891bde0b08163005221542a385550c0a180442d8647082e1b2c4334251842a1bdc128838c8def01049eb4251833e14dc1288161099e13540b186f70c3a0e0c2d78029007e1c5410b8ccb2482334c2c583a903fe32e409792f523b60f042474715980230746128bfb03ea18e42c592a3087e0f0460c46f78a6e09440b08163074a1bdc6008c1d184a03842b881f510721844014805900fe46d45fc46f7842e0fb46658cd315361dd21c6cc150563085c002425184a230320b8c7e510260624421408f86520c7c01585a30012075c127800b098e067c0b084cf02c6057c05d807f079600a42938171011e06960c881a4840b0fb415841a5811e057c40c8189112505c62b98317063e0dd404ac6410b79023e0ae815f0fc220140c787f4809f03a49d2402b82e2081404783170652013c112800900560ef430e81a4805705c4004802b009e023c1c693cd09b2131c1fe809502c2058c3cd839d0051187626c84cf098e1354608821725910696018853682e30c5c194804f044a00ac004800b063e09240b881a527be18749e686f7042e1ca46e187150e921cd490593da8e6b010c9e9472998a208cc67a46f7996a08cc61c461d8b864bc20d2c171063e0ca4124808f062e013c112800902ba069442787eb042e024c65e8873077a487a0d2c009034a14de0b081630702010c01441a5805605c4194808f062e013c112800909b205840ae84cf098e13540b183fd012a00a437a93cd078633a40ee92c882e30c7c1948249011e013c0048c11180a2fe460081dd04660e0c0b0816302e220bc014417180fe23ba047c04f00560ca418f81a50492023c6028bf918020774205823314c5023e18f8329034a092426c808f062e013c112802b0012131c30e83fd0a6e0fb437b8171042e1c9603f87a282e332d40b88c390b36102c042823326291bde0b081630052215437b88988c3b0c7c194824902c2058c0218a4f0052155c30e862327bd1bde10b840b187118769e8882e8a6f32ec6228ce5042e102c1198ab6834b023c18b8329009e089401580090016136426381a5040a0e3430e83fd279a057429b86f580fe233447a809311d914de0b081630a6d18760b08163008614de01493cd073b05740af87e3030a20421c6c00b062e0ca4027822500124c5c1e4921e840b0ca418f9290834b301460081dd071a487c0d283c9183906960ee859b00be058c0af81a504090e360b08163071a30342be80430052155c7638601184a18f4618438d8b36017c0b1815f1d8e309498b8c1d0c7249840d2c7910c3e4b440e4408f862e0ca402782250056002c26c84cf063e131c1c080170a8e15541fe86010c4a023c6068c0518024f0c02f859b007a3b1c61293170c7a307493087930f22471c8f7861f2442485c3bc81c90e8a095420b83750a56224a047c08f062e0ca4027822500161364263838107fa005c015831f27ba092c98b93cd27a60694128c217197506961f68836811f155418b8329009e0894005854709b2131c1c083fd0c021894015831f0492023c0d293df262e4f341288cf51ee633921b8c40b00b21a4a128c59b0466311462881ab83d20ea20d2c87510ee0fb42058c44811f30145fc840b046621da027c02b02c605848fa84d9098e0ff40ce8009008200a4005815d02be023c60281a5079630740f4804e834b057426784c702be3064293851d020b20140c28822811f058c0b0819d008200a48fa857f011e3394020815d098e135408283791a9206f414e8c7308ce059c3f287ff03d2110469e83cb1a71041618b815d063e057c1b78d0d06d22064055c1850fe9023e0ae815f011d02561c1815d02be3044698808f87da1fdc0c2881a805733b460a800902c2057426384d502c600ac0f481dd03ca35dc0028d15033a47d4020928106f200a469a8c7b1b06119c22281670ffd00ae004816102ba058c0af802b033a0104014804f8fca0614409402b982a00241948161062e05740b1815f044a001410b802b006200a440b81850fd100c60ae815f102a06143f3402b82ba00fc63d816712c50026194831f02c6057c01580091aaa00c46bf804f049633b406182350192312c2078910809f041401580ab0b4600c4194831f03ae4d6c1274031801604140159371015500260d283710062041401580ab00160944004804f07da304404780e0809f34c402984090816351462285c30c76167430e82450f9e3392004c031034a0dc4128841907c6041401580ab001613641948161062e133c18f84c709aa058c0af838123ea089498b80e1071a4b246b181f3042e013c20687250e52311c37b91ef05c2030c0d5807b049600240cf8095005203940238c76871b136426784c709aa058c0af80530812102c6698c5903e6085c061807b04624bea070c0e118210dc60b08163187647d491c4251834a00ac1288c110016041405583710b12164c9778c2486e348ec0f381f303fa30146008c09250212245fd813517fd09460d2803107c6041401580ab00160fb41288d3106e24c5c6a2904b03ce07cc0fe8ce5073a)) (q (ReplayFast.packedGroup 6 0x4544ed894b01221b7a116ccf900d600220e2c0990f36315204cc4d9098e10040b08163010a07145f2881519f208b42058d5f0706019c1de8d41078600dc1f68da724161d1c37c8099042a0ae4014819d199e078c1ce42b982ba01043d186f4845b07145f284d9098e100426784d5045a019c0318d5f194e0ae46a0807d078e123449b8d9685730fb403e892c845b07145f284d9098e10040b0815d02c608b46a083ed11320ae2116c32902c20c5c0ae81630a6e47d43fc8899045a024c42c4815838a2f94032800a8573226c4d68029007e059c64241c5813e1364263840106520c5c0ae8077038a002411580c900e60ae46af481380de0b340e941c599f2079c042804d19f20714653802d1fe614ee37682330221071667c802d009a07147f986ef0dda471c9108ecd1abe204c30f933d056614ea409c5310b22369c1dd92ad1a8114ee376922102c2057c7668d5f00e2049a0e2c1e719f104460cd86fb0c3e07240e280a50a76044400647eb82ba057c3ebc7a50f9f26840c589568f4b06440c28a148573102c15c47a383c6333a3cdc06100151e1e00780c28eeb4b8c91147238ac207bc2db418f91d2061446d4187830e063c391475d89de0cfc35d473583ce33b42048ce88e57079c684472583ce33f2391c329063e0024035824b00c21c760af8715819e02fa247c283075310342058d62871b01cc80e42f1a5ea123a15cc8d7120a024c496428389b2133c26384d5189631642048c46830f063c194815d063e057c004824f0506019406481ad0572243c468818711c10ae612c892a85070ca40c7831f049e057c06593df121e062c470418f8506032c0c7419598a207a461e418f8c7a133c263852b0057057c0ae802b032a232c0c788da832b06540c388e88057057c0ae802a850718ec004806b00c2023c135815d02be033c46f88cd030e23ca135c1e7040233d20d2c15d02be237c46681a50c7a133c263852a835b057c46f84d90652133c18f84c709aa093c47b88ef0146312c62c93df081201cc62341a5831223ea04bc1fd19c1023e004800f012e2ef4035808f062e0ca40d2822b04d6012c5f28bb9043a01b45ea8bc90b3601a45e1815f13aa400c5e281ad0e1e187c910867d022e0eba135d003279d06960478009012e2ef4036806b00d215cc5e48329063e4dc45f4824b046a06942cf8d7084cf08d43918538811f002404b8bbd00da2f540358bc90b3601a45e18bb9009600745f081e9011e08d45f48bd90c721e1c1d48bf117a2169413385c30f122fb42b1900b0f22187c910867d269a0eba133cbd9177213641948317098e08ac5f28401043a1caa047cbbd011e2f820d2cbc317922f54267831f064a13545f882e3092a11d415c8af6811f01ac5e481e9009601b45ea859b03921c74393826b17ca003c0ae815f011e099c0d280b311be061c46641a582ba057c4eb818712c9025e004809717aa01c45e18073179208cc18f809f065209240d2426b843a18d4134408f842a023a04bc009012e01bc5e1809f02be2f64064840b02ea239a0d2c09f02be03140ba88e0812f027c194831f17920924119815d02be0314468818511c1023e10b938d178900ae47289268013002c047809700124dc46bb4009801200ac0cf8537012e05840b185b3034a0104014826b03fe345497a837924d2361a135c38302c205740af87e510260f34128883b095e04a441f810b1941094621c80e723a631ea0d2c097182a00ac004819f0a6e136426383fd06520c5c0ae8225071a00140fa86f527a5038e1f68037042e15c4178921c81c3370c2b39000812f025c0d2802b011e16a40eb823101c21824004819f0a6e07041288d3101c6163c02c808508164c52128c16302c200ac0cf82510052023c06880e109b2131c004853707fa0fb406587d484a3025c0d28639001600ac26c84c70012067c29b83fd011e4dc406880e106520c5c020822504a20fb490587470e961d8437184211b8630e42058cbc812f0694005802b09b2131c004819f0a6e0ff4047937101a203841948161062e058c1c18029008200fc112825124161d1c3a586f90dc6370c61c809718d10946020815d0eea1bd20d2c00b005613642638009033e14dc1fe808f26e20344070832902c20c5c0b18d3d07da00dc0d283830052010401f82251996320410b857104d50696628816102c6356c205889b125a01fc01440e1811e002c070937118390386015808f01a22fe42d481d7046200240cf816102c6038402080290706304420580cb0fad03860cf863917f205840b18c0103ea038401483831822102c41c40e1980207d40cf8537181a00f42b280e125ea30b42c692610f26491c3ca40e1807e2fec6008317064a3024153828300fe23c2047c08f001200ac0cf816102c609440708c151afe35dc31781a5070640740148231008200140fa87139b861bde9028712834b023c0708d771afe0024015819f182a09441948161062e05740b1815f1aaa16fc62580bb00fe293c01493050a8e06943f287e90fc207fc112818b1a2a06f417f87f4834b05840ae84cf02ce31ec07e80fb0ce63b2c0d240e1801200ac0cf8537001605840ae816302be1bdc2bf8041037a293c014930507063b2c38a873507da03843924735870605740af87350e4b1fec40e8187111d1c5626c84c707fa05740af87f71036) (q (ReplayFast.packedGroup 6 0x2c9b881ac8207012c00f8d55012201c4036853680eb0714006816102ba01d4016802f247230ec5fd83c525023064604822d02060a940e0422d801a01d4016802f17f648e41e28c1918764a04604845d03831a7c6144113a3d2002a03ac00b001a4dc4029818700f61bb430f800b001a15cc03a81130b4607042c985bd0c8237420e0c4d9099e131c26a923b038231642058d7e838310242078c4a832b01dc0674113874a4b049ef8406815310248b940a78b464e4400540a581d2039c469409980a2072a042c0e9035d01d60048329063e01ac1258074801b002400680850166061c4804085801a01d603b871c801b0264004804b00ee061c0068d5b188e30440428ff30dda1bec03a80a9046e02946b1407580ee01d4052c187001603246aa8639034a23f203acc4707523552006c00d013200240258187014a163c03a806f014e00b403d923b0dde1bb417091c724421e5c0ca8283009601bc61b877d18c2163c005857f003e061c30485c30226493c135900a832b0024037840b081e3284089c58f00960ebc235801d0efa044c0e0930b001634d46bf8d870b861e246c1869d25763452089c1c12616163c005857f001e007c0c3832509aa15949309223267e18941f18439045a044c0de829f032a194c6de8dcc832b470c0ca422da616002c34e8dd8822718948f48d22814f163c0c38bf9045a1bb4910925f0816305203ac18700ea00b45fc8c0523ae305203ac077001201d42c7804b030e057c03d86ed0c3e48841d7846b014e30f47ba867c814f0024025818700f61bb430f858f030e48ec205923719d90296004804b030e3074628802d00f61bb430f80a5194601bc67a859b0f1d02960058c51183a00242df8dab013201dc08380750b5202941188db50b8618f430d40a58096061c016807b0dda1bec04285e30151003604c80090096061c194831f02be494c61d807b0dde1bb48f7922107660dfc12882310492073c037800d199630746288ca303320c3c10b80850dbe14c44ea8113075d00361bf80090096061c61d807b0dda1bec910858f075e029c61c8c01192602140528113022e20cc00640a78012012c0c3916b014e18e460a43b39ab618743bc8cbc84a301dc00481870016057c06488f7035a237c47781a5014623f46288639189502660048077030e002c194831f00e601b4124809924a603240d688ef034a23b412b88fc813301dc0048073063e01b41948249019201b403880730096061c1288c1d1946314467a8729013109460c3804b00e601c4036853702be09449ef88e112220ecc48a853b021630da29dc22d081a1bb437e8cfc8a6f312c6508c1519da08b401680850a75094600e800b0b8615fc00f85a70aba01b403880730096061c31c8251187a30dc5fc8591005a01ec37682e10c3e1e5c95285b718c209ae2b1864f18b909460388073030e08b4376861f246e04e464a422d9fe609420eacced0466312a0c3c00b012e14dc135800900e6025c29b8009030e09ac035806f0652133c18f84d50402356c6518c510d2607540ca824f1b5612546d8823704591a4e6ad85e3881635da29bc02b011d075604b826b0b52061c906820103e6328c665857f0012003c0de829d026a32020c3c2011a35025e9b8802b011e061c04b81fd1a45025e015808f030e002404b80730bc601ac29b840f03a9178e0fe8d108a6f07f462041d5801200ac0478187012e01ac0648536830f07542f185730f36002400781bd009600ac04784cf09aa4dc498681950e4a18940c382ff0d0e0ecc2468735078a079c6028ced19d21a4c67241d583aa178e015808f001201bc038806926e21c9438a85e303ce33a238ac1e71879178e0048069063e01bc1948249081e4f7c062891083ab00240158329063e057c0ea85a10b46167403a824b0e29025e0f3809683ab1e6c004800f200615cc0de801f0056023c18f83250bc60b740ea85bd0c821caa0eac329063e01ac0ea9371049d178e0ce8573064a135414f86530bc616f23cdc02b279e168c3cd809517e91e6e01593cf03e6168c66e80958ae602520cac329063e4d1496e92f4822b065408a8be084a304e45ff4195832a33d40f08cca832b07bc0fd8cb4822b2f240f18bc480570c7c08a831706de133c004806700c21fac0ae8065001e0584263832500fa00ac295852709660f2c07e93cd04a206542bf81bd07521ee415546f5881e14ca11cc239081e2bd44fe411586520c7c26384d5022a0024030806500ce018c1248c95186e32740f481dd0466328c649937125020de465483c918ce32b4233840f19361114584453782ba057c15cc8d7030a239a08ac115038b003c0044115838a0ae4004806100ca019c9e683cb020e133c26a848d1b7204540ee80568573071415c8537033e4f4215cc06527a108b623a8b0a838b15fc0de829d0012019411683c90389094667681e91aed08b6004806100ce0c7c194806504920a741bc815d098e1354233822d26e24f7c03e88d1122624442478250845b002403281c5a43604cc0f48c6a822b33c409b8c6a82234a7c76c400b801635ea04cc02d1fe6021408886ec812305840b1819f00e600a2005cc210132315411681c517ca079c0e28be501323154005802d00a201ec37692210c3e1bbc0cd84d9098e10040ae815f00da01a46af8ca706fe166c33e83af022e) (ReplayFast.packedGroup 6 0xa5c39a41ed98fe07b464081e303f607e20f6cc7f040607b40fc4c819c1a07bc7ec4c7f98fe32040ef81f703f1320682c81e11c7131fe7fb8fe303d6384a63dc5810cd131de1918315055d2d4627184e116a11fae8cd87eb065d27562a685410cd120ce4ea883298e712ac3534c6f867a213a635c4fd22f931a6287811702ed319e2ac85470cdd31861158045257931761d9937907fd31660c289f298ab0d6c1ba4c51948a06144e64c4b9cca05aa61ac32f058209225cfc1a71ff92cde2c1866a9317262c5cf8b369317196c61a41bf8afe06fa05cc0b91315311e17b82fb16513116008800f017531065e688cc987b010404040b98042006c05c4c3b9e463cc40f18f1498730cdc27490248ce315ec338481b8a2e206a61bc1e31c9d26fe07289be986b19645994c31808a0892328c5ab0ca130b6074918c98530d5c5a54b8d868a2e3235ec3390d7930960088021020109ae1a8826a98430d441974c1d8b0219ba60cc57f0bf930563e186b6973f19745cf4c1186c246a2329c4350ca50a3632f84e701d20a32606c6d3256d26fe07489be97ff2ffc58f4c0986be30161a18374980316842ae4bff91a22eca091c36302452fee1af82be8b9708fc2e54bf981d23cca5fac57f17e301040de4bed8aea16f42a6866a97d315e41144be58b461e6a5f0c03f01f52f762a0866a84ff036413f4bd580923dc25e8c5750cd52f36009801b01012f2626583fc978b0d34192837297872d2c5e0c67b17552ef61ae82be9773003c07e47f9869a1fe43604b0b869a199c27d86c09613010c1ff4ad98b6a2b648874af58682498a56cc4a90cb21f1256bc3b107a91ede2bd86048d13154c2a586888e731ce43db4ad580de0932567c2a713aa06ea565c57f0bfd2ade2b985bd1537152c2ff411f823e04640144a6f94de01bc124478f8d5e1e3a537c24f049223f62d49304864b23f419245cb810e172a531c6570db9295632791a70cd10aee33d82ba93b70d2c14149d5854e160c155472384e61c8a3fcc2a90afe1fe24dcc33d221d084e109832e935b00fc07e498b80d2049a4b2c0610101258e27480e7095211324abc35f2305048e28b8123030524de1af917e924f19ec214849b022e11da0fcce1f1c1607e4712491589a6131423048fd85424e6217cc2f911f9244603080650491241617d88fd85fa2a12476c349052223b247dc0e7231923e62a785550c3123de00c81d291a7167c469868491eb07f410081e720b123c673081f51c3923be71781e91cc123b6110832e91d305fc034918291cf0d24079c0f302d52396040803f02d523865e781ff17c5237e031812691b710dc26d48d78b3e1a24469c5450b7923463058b92919f01848f348cd80c604b2452c7650e052276032838e91330194982488d86ca462243bc00f03a50cce19986b890eb169434648738be608a2363c5ef0d8d21a60d187ea90c70fcc8494859897e4ca242ac6b104160cba429c16104ea4622427c65909523bfa421c06f03ad20fe28284da906719a4155482d81da03cc01442f985f20bac53e4823872a0ffa40ec4452545206e9da817e902f0c8c18a832905691ea610787a8902b09dc32947f985520aac02281ba8fd709d401447a984961e6c127421387b60f7410947a3898e136420042b5a3360ad4197479d80d64bd23cdc06b26091e3e13b832e8f130e041c183cc8efb0cbc8cd820b0ab906d60da8228875b0f5c1d683cc8ef301940e9476f810e084a3abc1b304511cd6148832e8e570a74114472989fa49ba392c20b20751c8e1b1832e81ef0d2c07b471f8baa4e0a38ec3b3037601041eb4715869605ba30ac6150c2e157237ec5910e451bee26f936e8ddf13d499646df8b1e402a303c0110c0d013e19c804e8d2707d480f461d83f645aa30dc03d1fb5178e06c93848b7f00f48ca440780be101a0dcc583037114ee01d871e8a6f0cf49b440f789fa03da298c5790379123e02e877c880b0d7c8bc43f9a4ba1a3c34b8695217502461c180908767012476d43a9868e4e2a192c50327410c7e2798524861f306c60c84da857f1b348e842bd8a2a1b4429542a58666443a141c50124dd09ae2fd86c684a30fdc1fc84da845b0afc18682bc83ab330c0bf41c980a210120e2c03d0ae24cfa0e0c06323ed06b603285ad249106960d2820103ce3b7a0d2cde303d237a20b8c57b2565044e0c2818d11b5040e02f8610814f1dbc0e4408f80d2030a03ac46d15310036006808f014e01d40c384cf098e01f429381c502c205740b1815f073a05c401440a7801201d40c384cf09aa019c032806100c6123418f83290492057c47788df11f2042c64a8233186d01d605383c100ea061c0818113034a356c6bb800900ca018467a91d718a10696194831f035a00240328061049206920d6c07d001106960c3800900c223f4477863903a9044e0818075001a061c0ae815f17c22f6431c87568207040c006811317922f540c3800b17b23b1c6938be88227061c005800900fa01840d281ac8207029c0328008814f00340474075801a002c1e5879d001a0f2c0c380a700ea1674089407597aa2f645f48ec7179100360e08187038a01d400481030096002c0068077182200b403d86ed0c3e08b40358ce90a724dc46b1422d86520c7c62380c926e2358c247824f0f510706004800d00ee01b40648009030e)))) (q (q (ReplayFast.packedGroup 6 0x1d3463e4a81952a1964547474d808a1d3414e8f228e9b3cc48fc8d851a2e0da434f8d7486d3408c8fc8369079635e21b4cd171afa0c6419086ad0b1e1d3431a87950e4e0dbc1b48a891502176c1375025806e4fb2811d1f91b0a1ac4356857f0bfa184c68b8ff30d3a35e27f9c6411b213f9663e91f91e621ac43568fe507d60fb47f98579203a407c2fe86411865407e2bc86b10d5e06746df901f0aba168c2ce8cfb1d8e36ea80fc83b079610f46cc501d8af21ac43568bbb184600cc2fe863b0152309a7f9c3ed07d647e47f9900b981630ac34e8c1e9fe7184c2bf8c22897b10a425e918c951b372c2048a8c98fb31f47ee8fe59e622a5a7eec3ed17f9347e34d8d1e9fb708045f34d1f8d4234a2531c46d1a0d14ee69f856d1a3e33dc02f859b03360dfc26286ad09a6037c222853b08ce1d0c30f92211fb634c43a285a508d636b434382b3039a18345318ba69a3f1abc2d68d1e9fb71abc341868508d60b3c6988cf69ee7160c7b94f759e2a34fa309c0450c25375e3478f731b3d36de6db868f1bad07ae0f592f89ee71abc35691f9122a19a2798c4d7031f13141fe41138226063a791c32b063206dc0de857f04553766600819d0b0a337467b83b303ce376278ac6970d1e343c59b8d4a8c4f373c3478dca8bbb170431385dc88af115c6cbc68f17dd29765f58bcb06560c8412581e914b930060ce85791801297611a8a5c98e316b46898d971ab9207668e8d0f1a5231c4319881c9dff00cc9cd4cdd8d621abc1c18cdc9ae335c46904edf9a1e34fc34e8d4a9db716a4358840b0c4609145df4c97992e33cc59b8d031cee1a3c6834e778d5e39da64bc3830d62135c19684cd098a067434a8d070ca2160c64b4ecd899a0e040ce8585098a1ac426b832d0ca2341c59b868f1a05325e34d8d0288b333bc59b8d030ac6014c6bf80490c221b7c67f87910f2e169491082e11a0e123c03d8c97005e31b414e845924f13afe31c8bda9cef16ac23f86829cc316141c086b109ae0cb426684c5033a388c2b18d691b3e194434a8dd49a77352c34d8d3a9c4f1a3c02a4e23a0161ac426b832d099a13146ab8d850ca248c2708cd690d1e35aa6c3c6b11b0d2cde35786ad166d37e62db931f1a6937a63769221259a34c2652c5910d5e1ab437682e124421e5c69880c10c4a16dc33d85631baa2cde14f8b3689030f5c24081391949378e31582669bb335fc2d38dad042a014413386311af1374635786830d0a11ac159922b1a61300635886af070630026e6c6b109ae0cb426684c51a9e34cc1c186509b931abc35686689b7300b40178bfc9b6b1a746c24db18b0a1abc3568db089071a8434384831ab136c622b86689b4f0c6419086ad06de1b524d3cd890d2e345a4adcc8512b6062c0c289a692b7286c0c8895a9ab7356c68c4d9b8b0619a26cbc6971ad5364e293868a9b0f169c3114d838a821a0a6bfc6b10d5e06741c085850ab935ee11886229aef1ac46bb8ce31a1e164499992611a4a189492d4d7787061ac426b86af065a1334262819d1aee19442ae85a71af61a5c6a74d7ba6661a5c6e74d778afe160c3a685910d3a340a3a6c74d1ae31a746df4d678b1e16446754d638d2e341a6afc6a10d2a34aa6adc6971b4135366a68ec71a2e1a841e38d749a9b338c35083c719e51dd61f585690eea109a688c3471a21251610c8e7683ab0b340ea4933926625142ed8930926717642eb89329a930d140b540a78b22029a6a2c51506be05fa6a0c63104cd34f61ed84009a730acc30f867c9a6b01440f3807a9a63166c92c4d2d87e600dc9f14d279c6e348e09e8df8836300f40d84d1ba022413421e903883ef0d1439441df83ee385471d81df1c4d07de68d81f703d63f9268dcff903c2416a68ac06503ad2ee600d8bb894b7176452d481b86be206a688c6cf0d89111e1a386cf06e90cce3d8833287cb129432c84eb0d5610a428393750efe1e043b287bf088e1ae435a830b07ca1dca686c4e511b91ed61a386cd0d8d1dc63b887b49a13179481d4d05a512197c9a94d0180d647ca669c15d11da131466949278a1e249a634c0591fb9181e0ae860686af0d5c63446538aea485213ec27d0ca50ca6194800d0ba20c5c115439180d20e423e4c05f0f9133f60fa81dd20dd33e60c681930fc133d60c9896099e306340c9894a994f0e0c0cf8ca699db0cf435c4ce983fe07f40f88e1299cb0c4416e4ce18ffe19644054cdd8b5e157266dc2d70915173e0fd81e120dd084610885ce99a70d2414e816e999f0d343604ccb8bb63a7a664c0d701f9330e0ee81f31c4132f628186c09977021c19741138a36044a3d9c42f0f6510b613b842c8e47057c39148e191c207f41008d1c99730e1c2ac854f0d0a122a65ac82d02dd076e11a81da995b0e1c2ac854f0d0a1252654c57f0c09329e2d793b8994715d42bc82a88b2b014411a81e703b716540ed48cb8cf63f02089c1130326232a650c18d11d532761a686650d8123d647a8c9d03d207fc70f4c9d91ea38940f28e38993715149e44c999932388c0ee8e10993307cc0f38fe0992b49dc24547b384ea4d92331c57f0db5114e2a087b2885b198c216444f88a6113a649c57d0c851df61a4877c90c7218c8554c8986360372642c18d032e064c4a94c8186360c441574c7f84ea0aba39ac03f055d080e18882a683f3) (ReplayFast.packedGroup 6 0x52e6c2868f0d36362473b8d748207052c08182051af20da46c2820103fe07a45ed8d1719de4bac9184369840207fc5ed83791a2d08160a58f310af2369c2bc814b06d21ac4357819d1afa08146c085930b820dc42ae859f0b4636246778c17033615a41bf90250e86488436e86771a610dc600b8421200508160a582050c7e3642102c6b124cd052e79886b10d5e0674102814b0af216742ae801720060dc4210c32b063208aa1b8c6b10d5a18ec2fe414b86d2052c1f68c1f040a0da40a583eb07da0dc4210863d186510861b4814b07d6040c7ed81ff03d2348467d92eb06f201543478dbe86e33cc434e8da908420dc20a5cf3102961a7410283a506560c6411583d10082468c0dd43718d620cac1908619018216a4124414b86e2307c10283710c4a040c210814b0c9608040ff8bbf18864bac1bc8c630d1e317a210c10301a207a4603414b88164d9c0a5437188ce0da43128371006e08140818f310c92195c100920b03fe07a43a386f90ec21084213851b0d161d3406885a91db6310c44c804105fe3c8a3a6ccfb043a064c04e465786560c641158da90a7708745694467840a18f4798857f040a040c2338d0b03ce342c08181e917c6040c0f481e51a3a0de43098daf1b6e320c29d8db28c97314c0f48c3e88cf1abc0688dbd1136102c632420586d2040c79886b10d5a0674233864b0c4a195c6dd857f0c0a309c10a83ed040a102c62d874d17d61d7c6d681ff03d2349467f837925d6189a3afc6411ba51d361d286af099a134c10081fd03ce36b46928cff0912168c3ce849519564d246e784751141195e23381030cae2fac54481fd03ce349467f92810912322c09a8caa8caf1744325864306560c6411587108c97119c1b48f310d3a36ec1f586371705119e1b48f310812192c23386570d3a36a43168b751e620da420484670cae1a741f68c228d3b1ac43568c1888cf3cc41b483a50c96102408186b10d5e131435684d3033a189434e857f0c0a08543c6874d2692226c1e883ed03fe302c309837908ce3f74615844511591d361b484091e621ac4356857f0c0a08543c681030a9e1d341f681ff040207a46058bbb180e0de42d68c2b0d1e30ba3a6c36908123cc435886ad0afe181410a878d0aca040c3af9223238e1d323c6c205183d1d7e2bf803b006e2ff46cd861303fe302a3a6c4090ebe108234ecf3106d2190c325c4090d621abc0ce85790c9622cc2ae464b8af2102435886ad0b4616e42fe865706560c84125864a8caf0fac3148b748c9733ec318823516190da679886b10d5a0da469f85790c96350c2fe86411aa5192e1b48d3f1a6e1ac432586250c52499c6a3464b9a6e195c6a3840906d234fc2bc8d371e621ac4357819d0c960fbc60746578ba20da469f85790d620cac3578319033a16742ae80170f19192e5ba889b0b7215721b4c10303fe08040f48d0f17a6339c03292f50ba5052e02c840b2529040e1b4814b020631d48fc80451e460a7476f436982963cc435886ad033a15e43258d4306d217f2081c14b1a6e3cc43588319098a1ab406f81031a8615fc2fe8c0f02de195c6a3840902ce25ba32bc63d1aa5040e0a5864b1a7e163c69b83a507a2040c2a085830cae353c34e8dd119cd1a766a58d3f01be4bac34e881c8caf052c3258f748207192c0a58d3f0206174e78a8d4e8207052c3258d3f0ac234dc35886af033a174c2ae85ad0b4a339c0818d468ba70e9432583cd029634fc2b0858f1a6e18cc2db87910ba23cc41bf86af0d5a21243e58837108a174c36e8643269e12bc32b86691a95192e0ce814b0af20da469b863715650da669b86b10d5e16e46a9855d0c7e351c204883882973cc43a6864b14ce15e43a6836901be3cc40ce883b1b92245459b8d1702960f2c5ed483b81be1ac435784c50d5a134c2338d85088a2a04552883b0baa15742dc8aa294cf1d341b4803b01be3cc426286ad09a62a342c1846718fa163c5338d85088a2a9454785d52545299e9cd91b714cd31f66bc8daf07d611145474a8d8e9a17441d2832b06320f44020878d845606ea3a6c3691e621ac435786ad0e9a35f42bf85fd0c4a3fcc6bc858f254610e422286691b091d363a68f730e9a0e943c685b307991e361b480df0e9a245479883a5151a30ac222883b079e0f346cd901e8e9b0da4798874d0f1a31f45468c2b088a20ec6cd8da9203e40726cdc6b10d5e1ab40ce857f183e15742dc85fc951b0fb454784451b7e2a349b88dae98fb163c76783690e9a1e342c78c2b088a18e4951478d8d5e1ab46cd474d9e622a5c2598aaf082e2a7a1b4cf3106d21d341f68a968e9b0da463e91f909a613143a6845f1e62192c3c64a678b1e18cc930478da3f2299c7f284390d62402c309829d0a8215fc7328da9042a18e436f87930f2a471c393933f000218446dd878d0c45402e8fc8a6720153f962b2856d1b5d299e32583cb2039192e1f58a9686d331f48fc84d3098a1d3422f84391e6236142b68a671af24a041b48bdb00a600cc32592f294cf31f479890231afa163c8fc8d850ada18d42db8793238e409460b474d98fa3f943a68a669b4f1ac43568ff30bf9299e8fc8d850d620cac35783210d5a067454485792502369c424855d0b461674677824b1b0208d45334da78d621abc6c88da70b72157432c883a95130e941e8474d9fca)) (q (ReplayFast.packedGroup 6 0x412c3088563185509be1d286b100020e0435785850206493c6bf85ad0b4602641d98be717c62fac5f98639081209bc2f9904108ae0f52137c0cf1271040e0008d7f04de040c75f863117c616745f5410384de18940008d7f0c7218c41788dad19fe040c18742f1800235fc2c4859d19ee307c016893d06e109be0008d7f04de0da4178859d0b4a33dc6d981e703561f22178c00106fa33dc17881fd19c64a04636814d078a33ca1bec0011afe079c7638dad061f167c1878dcf005a1f221b4c32b06422f2c5f1859d04962fac20482350b722c32137c26f06d22f2c5f581e91d8d0da62d983a5000235fc2d8805304020bc41b4807b005a0c3a1b4c6ed1a7237a2187cec7184d0bc667f904b180d09be2d980011afe1694178820104de341c0d5870119e6116434b8ce284df00041008d7f0b4a0bac1378d3485d716cc0d5426f800235fc2d283b3042a1bb4378861f24421c9c33e84071a6209bc11882eb0cf6329469541ab800216140168db90c2606aa178c0011afe16945ea8bf30d2e2f3c14f8d9684db0ef4000420588822e220e5c4cd098a364a0d5cc1f185e1a5c605414b8b4e190a081c1e719fd029e3098462813300042e8842107650006053810300e616bc600800100ee026424091da81330264000814b1e6206ac1f58201152d06ae0ce80a7020633742c18c011dbe029c08192b1059e174a081c099014e3004000814b020618cc2b081ab19ce014432b81cb0462361c6a341ab8296026400080a71802040c3198eff238e1e4c37e8201192e35da081cd3f19ee00cc2b483eb06fe488a04cc0a7180200040a581031a8636a40198565013233ec0cdc1ef0b2218e46fc40998206067435786b1014e0e0c04c8dbb0b4e15742c18dbf0002350c0198c011b52052c1c680d10462066c62b8639009a01ec378872704da1a3c1b38055268e35c204cc103014e30046d4819d013233ec66e85831b7e1a6c6cc80730b5e476c23f8e268133040c6a180a7180236a42b280990001040e0d580a718020e0c000814b1e621abc0ce857f0d3a08149a48cdd0b4e040c1f68c1f184e301c2b2809882070674053857f1802040c1b48d3e83d708d41b841ab9e622a5c0cdc0a718020e0c0008f310d5e067410081e71b5233dc34e82050b5e4d22053c00100ee0f4400081031a6600cc0a58f31033a15e40538d610ad20fac91187470f3e066c10a81eb1aca06ac312922883d718a4969419b820634cc0a580a71ac20fac00080330ad2488c3a1861f0af20df435886af033a371480180170aba167c2d1819b1ad633ac6b481eb053e344a000c10306560c640008c0117ae1c44053822a83571ac4357859d0aba229c31f8d6c814f040c6008f310d3a19046b64001820600045eb814b020634cc6ae81ab1ac2304c31985651a5a183c0538d6501a231220d5c1031a66052c798869d040a304c3128215006e0fb49058747238e1be43c987ab1892029c0688d65266607fc2338d12814f33ac6b381aa8003052c798819d0002029c1788be717a615fc34e830f17763374312858b03562f2a187c38302963cc435886af033a15fc34e8cdd0aba18942c485a7184e06ac67f42f187820e0c79886af033a3dcc178869b0d2a36fc6ea869d040a16ac9a442f187061ac426b832d099a13140ce8d991b3e15fc34786511b41029e000838302963cc4358832b0d5e0c8426284d3033a36a469f8be30afe307c66e855d07da33dc2d38dad049608d453083c1076207946ca8b031a3a127459b845f160100061c1814b1e621ac435784c509a606742e08609000234fc6d683eb0b4e15742c18daf0782365422f843d1b2a133426285270a3a2de2000c0011a8e0f040ce86af0d620e0c2d3855d0b0634ea000c3c1033a000466e858302960fac0538dcb01a2067466e858318be367c0a58f31099a0c842628527230614745488a2303fe05d4694812f195d029e0ce800119ba160c26984c508be052c1f586330ba23cc405386430cee3672053c06709ae133426284d301a2029c21e8c4f0c1e0c3a053c5af151e476c053869b03fe3462053c4cd09a604bc178400182960fac31985d107063cc435886af033a18642d3855d0b06000468183c10d3633ca000c1e90b22169c31985610d6216dc3c991c7273600046bd80a68c3333fc32181e9152518262e083830d621abc0ce8be317d6169c2ae858317de1776347869b17e639dc5ef45c1829617045e983eb17c618a430485d11e620cac19086190c862c14549864b0496238403692f5166e365c5f945c1829618242e88f310b821584321868b1a5a0f042ee8c1b0b061a6c615464b952618241958321049e0e3458282370c951a2e31485d106560c641158c0f07de087456845dd820606741b48041037608542668383033a131435884d7065a19442b0814b07d617743d08749241630bc34a83c11bad17060a586290ba234fc1f58d3f0c123cc426284d30c860f046ca85c10b0636bc22f8677887a2dea2e0cf310c120c840ce8cdd0e3a33dc8d482351609066e2c4859d0b3e168c6b28d6b19d61704326819b0db9195e0f78051014d18661188235071a2f2a233d2eb06f238421bfd2431a690dc60f3805120310da678a8dcc8297040c6ab8c011af2052c0818d57180235e41c186b109ae0cb426684c5033a160c3288b37134d081635886ad1951) (q (ReplayFast.packedGroup 6 0x4884371848f035e32cc6db812d059a0f2c68581e117ed0666443800119be06641c08d530ada0e0c6b685550a9e0dec013801f0ab20a1469784af00a21a0c3a187491bb6187c91085970c9a123c29f8cb3025a0b341598d0b00be07343a282310c1a188c6e945c18702354c1c3836908be369421e84ab1169100e280840286d3170427b83690a5a1b4444b8191101d174e2e980ab831602aa2e9c81903221f822e0d26d105214b41b486d10316225a22cc4f50d5a0e141c384588b6716cc20784091db916ce839840b1dc1162e0c8888e8adf144c245445982be11622b1c8c90ac6229c2ed886a8ac717542eb88568ac307d40ee907a8a3b144c24644d386be4952241c6ad0da912061a1913288ff0d74917446789ea144c29244598a2a136a082ccf90209115e0f2906c8883085c75143a58a121fea1c9c36523050dfe27985e886fb1024459437186820dd21b4c38107060f34196c54f0a8e16f2187c659113d0bc6178889b083a22ba178c4170836229a175c4450725099e317826685630ac474d42e1858e4d4215bc5410a961802137c0e901ca25c2136ca7101ce259a134c61f24424d7499e4205868a42220f5c33d0bae138c35d41cb8af61afc94741ab843a378a081c56f042e1bdc7ef40a789e2149a04cc37706de0d1c369409183e242a203dc56703ea1b7a028c03d267d00be27a8d10805b0124000809127750006017802d1aea00046bf8bd500f6345c14f8d850d361a44028407b8d321a84028cd890b3e35e2017c051005a00bc6bc4051878a0002017c02f005a345c6da8db1000100be01680011afe2f5414f802f0b5a48cc0008d7f005e168c0168d78805f00b4000802f078a35e2017c02f005a00046c48bd5053e1a3c6c2402f80022f5414f80011afe16942cf85ab005a355c6c28cef1af236042b193c0805b000401683c7005e00046bf807b014e16b40d580a702061a1c0008051153e0e540008d7f014e16942d5802f0b6602645ea81eb0d3a191c76581ca83d735842048dba820700046bf80a70b5a16942d5807b005e00b426684d3091a1a040818ce31a263b1c69241038d42120c6a68d9c814f00bc03d8d5f005e356c03dc051005a00042c284c509a60de40534051805e16cc0168001076635fc2c283810d621abc26684d3077a41041e38051249e16b431c8ebd091601ec5518a9d1552040c204849b1ab101ee26680010b0a00b41de83c709a635fc02885ad09160ecc01785b320821ac41c086af249e3af431c804900f607ac5cd82051b3a07fc69283790c26372c2208c8a840b000401683bd078e35fc02885ad005e01ec2048d590d2a35aa0f5c4cd09a6122c0ff8103081210346898d591ad631242388c9f059a10ec76c41039aca373c2368d9c80f700bc00085852082014435883810d5e493c31c83b30b663af45cb40518002410401785b30766014431c8ebd156600041d9802f0b6641040288ebd0c72161401683bd078e07a40d58ceb19e633fc1bc86130812340c1028c6c80a30004820802d078e00bc04c83b300a2366467985f30c7207a45594051899a00042c2802d077a0f1c2698d7f0b4a122c820802f01320ecc028810300f647e43098d1e80a313340008585005a0ef41e384d31afe16942459041005e02641d986af0d5a19a40284103899a00042c2802d077a0f1c269848b208200bc04c83b30d5e1ab42208669020506ae0f481ff19c501ee63c8c87191e01ec63641039ad236fc6ea8d0300f717cc31c846d03d22aa2028c69b1b7e17cc31c8aa3173607a45318cea805f00b404c80011afe2f542c283b30702133419084c509a609b41e483c71b5235746ca8c1f005e0de43098cd31b5e118c6419041088217cc028807b0b4a36cc245846d02ce26f203dccf706560c841258dad0c6208d458940519b2a357435886af099a134c92785ad1b5a36cc245840908da2e1a017c02d00020f241e38d9504da35746bf8d1d005e33dc2d686991b6500be0f292651d8e36cc2d28dac805b00042c28103005a184c0d580511bb200046bf85891aba31e42ce85a3005e35940f58cea80a306ac0008585005a184c5ea829f020635fc2c483b3042a0e0435886af033a01446b48c790ac600bc10086390336388c6758795249e1c9c6b2826927ee04d41188c49193e0b349c94051833a00042c28cdd005a3b340008d7f17aa06ac0ce8585040213341c084c50d62135c1968651005a0a7c081858900a20bac03d82e10f2e0ee473041ab80022f54016829f02062f5c5f78c010bba2f8a016c103000235fc2c283810d62135c19684cd06421314193819d005a2f5c5e78c0119ba19442d38be317960b6c5f982b714b900b608180011afe00b42d185af18e100b60818001076608546bf802d1bb235746898ceb0b3a07f40288d411ac900b608180011afe16242d988e10356304c6898ceb005a0dc434b82351ad616946b241ab8b6600046bf8589076608542c283810d62135c19684cd098a067432885a70c7206ac1378d2503d6338a137cd6300a21a5c1338dce820709bc0008d7f020616b435883810d5e161492785a3061e23841b482f11b9e1a5c69242f186d20bc405491f91b710da66d6904b183d0c3e00085850c262f5414f826f020635fc2d1830f028a320a187c26f000235fc08185ad0d620e043578585249e080431382f180a6) (ReplayFast.packedGroup 6 0x5744618239031e04c41e584ab0aaa151c30281d7838e0e0486c911b223a15a46968e9a826308e400b854703760014098854f003e03344268cc303ae4c14931828584760b8211cc0230dba230a0c7c1c70aaa151c32386430d9a1812098c023118615542a386ad031e04c430282390956366211cc023118604c411c86ad050a0bc41b9821910ad08e62aa86ad0a8e18146be8285061e0bc442b41318046230c098818f06320c84262838507020fec3c4864106e904c626286ad0aaa151c2ff85e90261063e11c8381070a063a11cc023118604c42aa86ad0a8e181411c828505e2215c187821906e7000426684c5038e0e0c1c2838719aa1024964430f8002086400242f18702105c69b83f3182d0a16458889b0bb6216a11cc1c70c860e0c0008d611b7633446be8409079620e40f98be68263155435685470c0a131417885631af9008e0e385550a8e0e0c1b480230da21b3c2918521026217fc1bf85630016463c6b08dbb06fa35f2098c3690046148429186f08047153c1c18027003e15641c38023097e04c41a18c0906ea0d6c3428127092a08e2098c02309ea13c42a385590cd2071c1c184f30aaa0e0430286450ac6192c8888eb522da43bc8b8840907da0c3c45840238a56144c1b98619004e0a1422c801f0262153c2ac86832296008a1b9c369050a00bc1a3835b06e60bfc2598c66850b0a1415e84af101e061441442858d1a12bc2aa8547004e007c29585130a2a04a434b85fd0472158c75a8f5f1fa2059c14242398a9e15643418343256e0dd41ad82388d2f0e141c083fc8d1b12bc1b48027002e12cc07e44af895e470436485550a8e18041d4856302ba153c2ac91d506420d6c8c785130d1a186402a44af838e15542a386090d9212bc302864484731864011c01f0a9e479401180c3038e0e0c8bb91171fae3c0c11c90908cef330c00241c78aaa153c47c81c711861a5c39386d10ced1c9e0e388c30d2e13dc0ae8727231e071c461869709ee4eda393c1c711861bf628a86fc8e3b139c21480e91a091c661b1817e8dfb1bf444b4697838e230c34b8381070a1cc237bc1f303ba07d471246978d2e23e40e388c30dee1b441b485550a9e151c31192b70c0a19243ef87018796033a34bc8f9038e230c37b86d10aaa153c1a386968dfb062c41446f78fbe174c0e388c30aaa153c80d86228de3007c004918f06320cac376c00104491b0e7ec81e71c1919461f68ea68c4f1f343ed87d50aaa151c3e886050126332a0e3c381070623e40e3863f079a125c0cb88970d9a232431e8651115615542a785470c4622cc1ae84170a121ddc43886270cad071e32888ab0d8623e432888ab0a9e151c00f8017070236446c6884d038e44d431d912d03ea07a40028f7720f11b7645586c3882e22ca155c34105551a760cb88968d2f4224311468ba08607a47f64677840a188a32bc193101d0e4e05a83928ca3064c257880e8c9b0c5416682488c9715542a385ff09e6158c89a4627869e05ac11486130f591866445867b11790bc61c2838107f60bc2308c1a700ad02460fa80908c1f138c27088a88c1b0b441bb46098d9a0afc1bb835b064a0c122eec5470ab219ac07b866887eb10641ec83f48b8300047bb453f8cba4632201c385070217cc2014501804e005c1a783a4895f0e141c0850107f90e96635810102d50dee3958f6e864f1b342f891c885570bfc65f419986820662154c2f5173d04167f481e71c3102ae356815d0a06463a028c051020a02aa0e3d0df07e63a820ccc27305fe0aaa082c49709e213ec27c84c5098e0e140e38104831309cc17f835b05b104162aa8547031206640828167064e181475a81931182176c4334105900a202c08287e9074a1fec10fc4170eed06660c485550a8e066440581050c0a1fa42ed8f5e83330c9c0c984ae8313228c0c987f6820b041419382a8815701442a78383004e007c00b855901fa066479e8189043e0c9c279837b096204a478880ab06860dd4341835b1ed611d44458109104102ae055819110310dee7a5837b064e0e0c79e85550a9e302480d858b0812188c7b2437b87023ce473583ed0fa90c9e08281930322302444941898332009c00b80fd064e1ffc1bd8105100a065c3fa835f19c206241ba4327804e005c07e832706f6064c25784ff0cb22302257c8671146024c735437b87023ce42aa854709ea13cc7a586051ebe0fac32c88a8864f0e0479c85550a8e064c45a84f509e63d2c302889f07d63d7a0ccc5550a8e0664193816706f6111442f8193116a13d427986051172371c44f437b864e059c1c08e94864f15542a383810ffe1fa4222814701d2426c3f883270fea065c40284f509e6202c30287f70bb643ba193c54f003e0e041a0908905fe1fb43f293050fe6070c83441998332087e10f81050553201460481970fe9087e27a8ce08333039c3ff8191030a2244604881e8313151c00b871906a21b0c1a687e90fe203a47908f5f043e39aa028c051231e06640c442859002042c3f0419982ba057c08284b3070235440ae815f004e005c07e8c91088a207c0c287fe83130e046a8815d02be0e1c1b4845f1b4610f440f87ff031222d2028c0510d5a196446440518b8222ec1c08d530002337c01e856d070635b418c83270a9e009c00f855903320a0415484af00a21a0c3a1874b1bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac082882b0432413234ec19f033a1e743c682191c3a079c7f6455786ea0e760d081a30aae0cbc0ce819f279e0e722abc36d0682067c2ad819d109604c45e8819d033e1f4c08244af8f12196c3be41df801a466c1a087950d3a0db43f682f70aae15240cf819d0f4e20c425781de820b1f84082469d868a0d042a4855b0cd61a743f787e70fd21fac3f1469d8ff60d042a4855b0cd6067c0ce87fd0a5a12cc25887f50d3a04143e9c0cf0fa51a7634e81a710da013c42e47fd9062211c400882a8ff7156c2a483410cd60d143fd83410ffa20143fa88030fd520160c987e28fd7067c0ce87ea9007064c3f447fd833e067443f87d910821fae0d381048f2b00348cd83450682152400a80250ab606743f5836d0f2a19ac1e483cb0a5a03ec3fa87fb08ca1ff43ec8841100603940d38f1e8ffb06740c987e30ffa069c68d47f78fee1fba3fdc8050fcd1e56006919b06820d143f5836d0fea1fec3ca4805832621923cac86d105615240cf8015004a156c335865b01f61e5479481e91ead1ffe7f081e9205d1fee2a4855b0cd6005401280fb0ff61ffc3f18847108220060c280e509de196c408838308aa20d23ffc19d034e1ffc07280e902921fa440187fd096640d23ffc19f033a3c4c0f48f1c8ff7064c3f181a7033e067434547f7832621fa3fac34111091fce81f81e91fd11fc67fc82171d111fae3f587ed86ee1fb42ab8549033e067409884af1ff2077482d47ed86ee155c2a4819f0342156c41888470cd6196c82f90c90bfe18f412590cd046a20ba3f5c19f033a1fac09882f710611fae1bb85570a9212bc00a802501f6051c1e581531e9d1fa632d88088fcb220432d88c48fb321fc32d88be8fa71f6432d87d28f4f067c0ce87a68fc307cc0ee8e2a8fbf1f7c0a4815102a637b23efc7df1c6e051c6f847df829e051479747db8fb61f7c09c81451e111f7e3ed8df1026637fa3edc14902a204f46f547d5829e04e47c947d186861f360d0819d04491f2e44a819110191f2627992aa8f5720242eb87e68f4f07b441847a189ea0c7c2f7932888a3114473990148f3f220c2eb88808f3b214432d886c8f2b214407287e68f1b20c432d88468a17142c2888b928f13220c32e88b68efb196443d475f84e23aca3a6c41925691d264998903120e17544844745849e1804124474386be111a39dc4f1072a1cc425984d108c11cae35584e70e75115628a84548e4f083c684471386ca02d40bd47038aea47321b4c20706d11bf610391df06d309248cc836904491bc628a9179002e05fa362c34d0d891b76166877884470884111832e8d3b20f443081a710f91a5e8c18693862249ba346c3b30cc60ffa332c3530e791156279852a802f005c22a4657802e206a325c0171969189e00b877c8c33005c64e4615802e21a2307c0170fd5182600b882c823f005c08f42b5802e0ad2302c017102d180600b8dbc8be3005c9a445e9802e18522efc0172769177600b85de8ba7005c9dc458b802e199207ac01701e90e4600b83908ac7005c935455d802e1572014c017005110362068ef50816440a206c409081a3bba2acc07b0f2647bc6e145558852153e2738d04871f0e3c16e81d28a8f15cc25745018b462262257c6410bfd02ae0558c591301125600081f503d232da22cc00103ea08045e3440383ea077467b43878002100c1c38cd08807086410b8c2287f7000419584d70632131435683fd0f4d0e1e10e8c02804700040118cd4870b2e4458c860b17590e0e19f809323410e061918315054d0dfe02483b3201a3dc21bec1f5042e1c4a1b9c2f705f629b2136c26f04d90da600b857f1b790cb6009929c838f071c1968e9b07d63a3a196c3ef07e643620e3d11b1d460fb487040ab831a064c4a64017802e1f7a028c3651f9d007e28b8392802f005c06780ab06d20f2c0e386470d960da429085230796071c2aa8547070a0e0432186f10e62181200bc0ab003e0da400b85210daa005c22c80508157230c00b869c80a302ac2e9401f80a214ac27b8369002e007c2e94051802e1bf2011c1f317d5007e0e380170a8e0e0c2ac84b30a2a1164334852b09ee203c2c5805122ea4454204913e802f008c4618657002e007c2aa8547238246cc6a485fd1ede184c114430f85fe4802013c35d2351007e3ef802311860c3c00b81c70a9e0e0c2ac8381065a473c2ee85011d9612fc34284ab003e32e430c914d21c645448aa8ea50ada34b402a86410799007e01188c3002e0cb42808ecb239e12fc2558d4901be31ac18784030686071c1c18027003e12d465680cf020e049c03b83cb06be190c1b785d105ca183c0ab87030f7e22ec93988c8865b008c32b88c2861f005c0e385f10d9a191211cc4ab0a3d075e0eb8ff903fa38520ebc1f103e638ea0c7c6d3171904c680981f103ea077482c4017802e008c46191c10cad005e2a38017047204c40dd8004826304c410c88708263063c2aa85470262180411c9125038e44bc3498e9e831f0cb4098c2390046230c098818f061e190438084ab03ad0c3e098818f0472008c46187010956448a098c1310d9a005c11c85470376001475082170fa104c609882390c4d0bc60f88e34826308e40e385550a8e005c1c086090c0a04c40dd8005109a07cc7298ddf1c8639442b48d2c8263005c098801f010104c60118609068a) (ReplayFast.packedGroup 6 0x1fd632387f50c45116622c8be2915b37840f48ddc9157079471041359e7e393409a8fac91531304446916f0915229e115857f04491af642a855c85170a2c35e48a3879a010c1ea46198b72191a27fc4ff0c31228632d8b3488cb081c23240a5814a2364072891c913f227c20d84171261227e49c841d1259226e71a81e720a9225e1a7816e91270bec1778892912b19b44489152824b049408e802891270bdc592489196be2cac32c8b26911f0bbc53c488d8982403a395c27305c5179e2fc85e70ab90f4e2988bd507a50c2e185872a82431964224408d8242177c2b1808c91172cb49cb8b72910b2214598488997aa3b4c22f48878986023237dc4df0df522165a38b8b004a2e62435c31d11d2158a37dc4e116f902de05b8ca0894b129420e84e10cb2175491287c30f8e1d9c39f851f09724ddc37d47fb926a105c49d40fb8a12105c3fd40b78a2e22041a780fb06ca081c8c1817f016e177c618816a81f72204441851706be05fc08d84d301f6221443540fb86be23a41a780bd002203ec6a448858a2e0d7c0bf811b11d2057c4738563239e352426282929107065c495402585ce00920d0c1a11fd922060c988dc90ff0b8443385e90495035601080d51d9121f62558baa8c8b17a4322487b872a12cc1e7487984f20b8a438c35d0da64752437c5451e3121b61cc83fe90d70d7c3d648698b6a0bd435448678d5e480a432c35d0686081c95c872090c30d0484448238be6208a42fc2f70fc1217625486590f8a43b242dd39303a601bc9a148578be2206a193c503064d21461928376909b13cc15e42d385a60364037812c90971b4410248498d9e2f12423c5bb0c91211641a91829083145c2ef8182907b145c27e869690770d3c0b5421f8a12087a41cc433023603b499548378836147a349c693106b02c40568028902f20c41b184fd2306132c40b80f4906302c49d3482f8382033207ac0f51ce920ae058882a905b070c116426b8d9e09aa294c4f50d9e14a2415c0ad01ea4c42414c4b10fde4a2c29648278da23012412c51509ee14aa410c6cf0a59207e27b87ee903b13dc293475d8baa1d723ffc34124ad112e22584b7089915862b087fe90370c4c8cc45e58bca157240cc4f50d81205e9c4808c9023017c96792cb0389203e28a811f823e05fa406c1e703e63faa405c47108da3e3a404c20d011903ee07d872902011bc67c78f9b08da3e4a00ac0150de1005e00a80168caf005432b464b802a192a30cc0150c31182600a8608823f005408f45f1802a17c22f4c0150bd1177e00a85de8bbb00542ee45d3802a174a2c5c0150b1503d600a80f4872300541c8455d802a1572014c0150051201e11181ba80b7016c97347d980921f620d0c1f31c5d06760f38e1c802b06740d08014900b07940f88e0a833b212c0ce825f1129200e28a9296900344ec2058f008ffb135c20047fb89c64a84944446586ca11923fbd2b119b51fd632385c30c911fbe25891c48fdb06cc30a458380ca01042c185c08fd70b54169832e891f0fb42df92cb091d1fa635f81708fc709e49ca40b980d21f8c05c47e78f1603f23f2c5850c251f8e05e81791975038631c80e08fc3138c32d87b10e811f761a98cbc8d2705f40bd84bf0d251f6614f8ed28fa7004c007812c85830b3416080dc81c307d407047d197aa0ffa3d0c7a1129606444ec47a1830a062c4b540918122001237ec3510d5a0d84103832924061bf2111c001044513b636587a0870713b41c147cd82be2232175c03b05d506b600081ac8f97000481047ab80023df23d3c03f1db10c3e1ad830e836315c40d8479f8aea4a3a2a8c31d0aa11e7600090068f1b15e45f847258bce1c923c4c00119a11df60008bc68d870004666469d86c230d2325c34b0c950aee17782ba8c0b0004476455b9afe49220fcc00103f115461958604885f10bc23041a18f9a0d0c1a787ca833b06740d0886f073a1f443e5454986b612be1828376803b00747808233211911963568c20873b0d3c1124035806a313490e428d83ba07d484242378d8607740f98e1e83bf14540bf41a383c62f2a0cfc1dd03ea420a053c4e70cb2126c1994031814e13c4819402584e20a3200ac01506ba21bc43c82531095007611b82351dc5005600a86ad118e005400e85490ab61ab4335886f004a196c4424025833a336410b8c2a803b005418c836f00620bfc4258015111221bc2a885490b7a067c0d0801d004a094c3ee88790492092c05a863f024e209c0848cb280630054425819f033a12542018ccc802b068400e81a3002a0d1c3ca40158a92156c0ef839d0d3a00c43c68341068a0db4335801508ca12bc1e5852d0f121fdc0ce81a71e3e052481a44af8ba219247b4879f01ca1eac4034465802a1744257877d0bae1f9432483c9079611923bec8090efa13c40c288250a2a14aa3c6c1a1003a068c3ca40318342068c3c6834100620cba3c6c69d034200740d1878d0f2b00241974015802a009407d478d86da15240cf855b033a19ac3ce908f2796413234ec86f06de0d141a0819f0ab60674425813117a21e348d887f7034e067417a869d0fd23ff23c6c19d033e04c42a885490b791df64048193117d1a7600a802501f6064c3ec82f701ca3cca2abc21d043239e21cec1df073a155c1a0869d0ef91e2640288408efb15240cf855b033a)) (q (ReplayFast.packedGroup 6 0x281c4f289f7034e113c00244178f0a128424389f8857f02d41c98713097e259c417934a81f32ef43c2818d13e228fc255821f1455005e0c684e101f2141c25082bf17f6005c218848516462e645a78417021e19ec1aa851f0efe1ccc3ad875f26be2cf407b8ba6890b0d7c3d682e5002e128424280f7114e105c10f83e515c1229e5a38b8b15ba1b9e33d8c6e890b0d7c45344319d9607dc2188b2315de094c55a44318942141c27086e70f8e1cfc28f841716621c745c542bf89420634270851b057e1a1c0958a11021e19ec1778fc11fae12d4366848514950afe2508507031a0d6c76582bf14962824218871d147510c66358ecb09c210c428f87770f021efc4a5443198d6105c21889fc81f329045fd801701f1048e05a8a6f0e2502360c68193008a26045de897f094224f4046812292ff25644e4808d095626dc10f897e9303064c270896f0a0e128449e8bfb06be264409189bb13a60d0c20b836f0a3e0b943bf87810e661efc9cb899b1d9626744bd810f0cf620b24b7c1931395259e40b81190f16031401f816c9213018c06640f995ca2e4407c8bae802f0d7c8be8d49097e255c0bf80ad002e185e01f80ce89fb043c0858a10811b1c4c1c984cd016a0d940af847f23be2194037861726090116022808c816f17645b74045808a02dc44091b31211011627e8517072601124a6c9f50bb6291a4a5c9f70e8227a249cc36124ad186630b861889fb065c27e834a915f02bc059802884f7000413d437385fa0dca27ec93d236613f2453c3050f5913f628d8045127a13f4438488586ba1f168ea91b30da513f6022893d177a063427e8785840e1d9449646e7a6c61d0456044d386ba1eb407b8304894f09844bd42399d96266a117c20723e20ca4453800110fd03ee3e2874081f312ac10f4045808a02360468193031a26d45148935236603cc9d78b85165e07dc5a1802516f901160468045032606344c889ff123246cc07993af16462bcc0fb8afb004a2c52022c08d01f208e449c91b3008a02dc484404589a6027c1af851702fe046c0fb93af236613840798835018222146a491cf0a12105c8ff803f008a130407d860b0e9a1b9c3c2851f04ae125c0a884a7045e39147148e1712962d2207dcbb7115e2e9407d8b3a9297070c30d493981f208e40468939236608e249cc18d1492129448ac25713f112965258a49068a31ac2528a3a847303e40468193031a2584269809f13762744284860b0e9a1b9c3c289bb082e142427082388a0b1b4c60443258326264207cc08d01f22fec04680f90d9a0ddc49e832512390e760c6896081f302341ce80f90a0a0dec484c4ab1292242c10f893a86f70d141bd4505831a03e427ec9f90956292c243c21f1461121627e80f72696282406f92e4889f105c5174431922a094c4ee439d81f2064c255812393a626ec10f898481f3023407c8c0906ee301418e893d073a048c14e8d488417082406140f9816e02341a180f904160dee07988b484173524635818d02460dec2e8820b082e28c2105c4ab01be138452593371475048e0c684ab1462138428484170a3e1e043df890881f306340c980b7011a0d0c28d893901f214144b0815f06be145c0bf84d306de046c41a8305024606cc11282290656082c31e864109b610c424284870b6217c207cc08d1272064c05b8343127a057c1af851702fe134c1b7811b106a12ac1828123036603e4112822906460cac1058641055e113c2b0897a927b063467a4939831a064c9d789609267176486549318bb62eda496c345073a31846a4491d8a92475248ac18d13dd06d62f681b49213292c3a08a088b9b17341f04907a0de079485448f98baa17644fb48af894e2e922c5c58b102917362e6832e911706344ff48078afe201a41cc637115d139617e84e48fff0d6c3ff480f86c6203a38ec49d0e390bae2b682ea8ecb1c84103835d06520d0c461426783d2099a046c19716a6023420b8b568417082410583e084673bc411990788897039c59343df8bbe05fa046c197011903ce28b883901e61a4c2ef883507bd023604693af06970634510408d811a064c28d88f913550236495890716a62d440c68193011a32145058a1f142a0bbc25585090a3e1ddc3c089eb0eca1efc1a78c6b02d6285c06f8659089648941f983071d1902365a88b57095626ac5b985090a3e1ddc3c08ac90f7e45f444584c31072239c3498835011903ce1a580f2920f064c481d1b3135523e68d986d6910f2bb42ea8aee83d72e0c0f58b8487bf460c18e88870d2d08461ef8210873f0e7c2c3427b840e09ea47bc91911d6028c49d4123a726048a476c3f92289238667e80049083010c1d14123824623dc420422f845e3252464c20103ce4212463c20103e6410a42bc5a307a11af631a91348d030e641e8467f8cfe1a0435e47958ac6089213dc1cf0f2a09ec0e88856918b197451c48c383f2089235ec2c50d79230609f8fac917f15cc5f448bd80ca020245dc8f5071a0f5222bc457214d22e61ea83cf0aee48a245bd0a903d2415245ac35f275e22ae182836e90ef15148d34841824621dc42047e38cb60412272c2ef05ee29aa230c043007e118208ec11d0fc5137e27284df1389226e44d81fd115522ce1038343257e46ea37fc5410dfd22c645791250c5e44ba457c62b0c6a449a38bc1610e2d) (q (ReplayFast.packedGroup 6 0x2bc96a44858a82150c242428d851a1a2a3fcc39507991f868f693348fa345a488584751f911f1646388f08e6b010439a4645919223ba30cc6190ba6211c322478f9f5a11d48784787928e0984485477f840e0d24566473981de1ce218dc1171195028e051831a8e73063400b873903261dfa3c0ca310c1629223bfd1c112c10e3e1c781888e73005c28d89db12b51bce369837081df03bc192caf3002e276c192417b8a9a2f72077c6f301de1db439c40ef8326266a063c0f5105603bc0bd88cd018d1ce6379819716591a9e0988ed711e90bb62da867b05da20b439c86a68eef0bb497b476b8cf6248a379c19703261ddc3b5801712f612ac379825b13a11bce1af897b0682146c3da89d31d960dbc4ce885b03861dfc41188730de6271414f84b50cb241f23bfc25313091dde3b5876da382005a3b5c01713b626aa3afc19311ba276c00b475b8c162d5a022c2830089084e26b82128e9b147c067473795ca19ec561473396fe19ec5a1472d90da20d237ecb990c162eda37dc20925a91bce1a485f325361d5c18e820905cd1bb62f987d110e50d661ac92c48dcf22b40f382011cf91b861a28c4a8d9b4a2432f80eb23591b06415883c8d270d8c08f466786264d62330c06923f6023a2fbc0710251121e4f984871409177600887868a3f01fc03e80288a07262c86944b78412119606780cb00fa030a211d3930ef2031a13fc42306a209fc28f815f08ca081c02880b506ca1e3c1b444658a3e11945fd850288cb2c7c5b68259155d0b661c782d888c716942ae435786ae118c58d825915590d5e57e8b6904b62a1213fc42306ae12dc5de851f040e057c02880b508ca1c4c8d286fd04fd147e8d98c50896f0d5c25b91b30a3d12de59c84b708460d5c8d98351116a314225bc5dd236603043438bb3139a2d2c5d584b701ca2f040878f631fa61f4c94c45dd88460d5c1ad85030d9a3012281cbb3163e096c55744d388524c9449344238846140c26986cd10a2147a281cb6d0322108c4e68503205114f605793b08847134c1ab84230a3f2fec628435796da46cc1ab450784be095453244d389a62eca27fc2ff04e6328c2de92150b3e0c3a269c4d315d513ee4f0818512e9134e1308aae896f234458f44a7894621f2252c20f2355121e0d389e0890b17d427f43578322273218dc9270dc20d5a13bc31b064609dc3a244798cf60bb408b89270e6e20b223bd3ab240d118e132825d14c91076286853c882313d4367852a824310a409043df8a2a19ca1aac50d273d0cd617a936a85cf145c1ef42bb8da23022144c4f108c509c696f8646845b19842ee40ed81e603b20f5c6cf229507261a885f70aea1b020d4c30912720c1a0b9c67b0fc1005e00b8173032e2d4a0b9c017083a01145bf850709422e0c5bb841b032626d42088b43021e05cc07b86fb16fa19ec28f876b26bd05ce00b8045032626d40c68a29083a10440b98ad3165e0cd45a182e704e22dfc28384a117062ddc20d81eb2732037c087867b0352147c25b84770eda1cb414481a7152d06a633d833505ce09c408784a10a0e1dfc3c087830e661d6c39687050dca0aec11684790512055c639835500be07240d481a70de507ae5c281eb09c64a82218c4fb0cce1fe220ec017083a065c0c68b5317f628a2211c6cd123910760cb841d002e01145bf8b53170a0d142118b2f031a03dc514893516fa0d7c0768ecb06de2b4c5a182e50dcd108e022801716fe128420e871d16fa217c0c6867b145224d407a8b42883b005c0c989b4882f043c0858a0a81eb20c440b80ad01e90f9632f8c2c81db0d3c0c780ec864f0bfc211430b821e042c471417d85ee246a076c8e722fa05ac25f80ed106a05f20c7c34f11ce45f40b58831098a03b42b18722802f065c00b40c58692081c37687cc802f005c4958017018a242c02288811282128428391b312921fec3bb40c5808a22044a084a10a0e138428d80c5113e147c3bf818f124203dc49f84b5085224ec1ec8d731ade1dca0c7c9410a0e1284270889f0a3e1e043df874123662522062c0451102250427083271292031449080f7127e1fec1f240c58942141c3a087c70e7e1fec28f40a18cf629fa00bc045002e028406293ad16ce2dc42508b5709c2107428f878107b2063c56487770861063e3df91b318d62dcc5b0871f08520c2a062c0c52366146c0c740c58a362214062888b031a24548d984a48823146c07c42bf93f209844f3417386be45f46a484bf11d247dc0bf4123816a105a07cc35b0f8903160c68a488143005c49e80f9011a1284283817309c20d7c0c989d1083a147c3bf87590e660afc4ce810f0142031409140a193760f644e8899104ae182c4c2874d08220d0c05083a706de0b944ce867b04b61f0411642bf82be113c15f8990889f096c4bd42bf87261c4c26688650247129c4c240f9808a25ba062c35f040e048a00bc045002e03e45b382bf16ae1284062421f82fa239c0768834818b146c0628ac9043e10c68d98b7282fb20bc0be441786c6460c0bd84bf12cd03168d9834f18d645f436b816b096a12fc262889511ce03b4349883510d6031439181c0857f063400b8a2081f3005c046c1931355005e0468345031a011400b8785177a498c17282bf01f2105c2698a4b142227e43738a3a882f0afc1a28bbd0f0a06347658c4b082e) (ReplayFast.packedGroup 6 0x406c587494d929a064480d89910d92098c55d494da0362bfa199c65909ce0cca498d11d2386448243ec541153520ae41589310bb221f2498c931170523e64be85d713651e8e47c89ed0bae289a3a4c94d14490c5e4c1893313610576085810f141d044e08980b30011044e194800d0ba20c5c08983a912ae00342e887a30e91044e0ae815f0225255e368908886f73704022837b12ad0c964ce898f004a0c923f1c34b09be1f8c25549579b8201141af834502d649bc25f895702fe185c1c849e58cb64e3a458c40b083d070e44181c3130120e641c88b10c6218e48ab49e19fc6079c70949bf8be60ffa051c4b116e22e945cb8743014621260c28a4881471d0c52489d1175a21241ae835b1642028c5a64017802e26fa4ecc01717fd0d5e00b83568a0f005c283427f802e09fa3bac0170ee9262e00b898a939b005c61442f9802e0be2482c017120926e600b8c68934f005c55c499d802e2c7220fc017083d265e00b8bb0884f005c2134425802e10924c7c01715f1260600b8b3e92ff005c51a4975802e2d6a4b7c0171621259e00b8ba092bf005c5b1495d802e2ea24adc0171755252e00b8a04928b005c50d4943802e290a49ec01716d524e600b8b689253005c55f4927802e2cca48ec0171651246e00b8ae6922b005c56f4909802e29ca481c01714c923ee00b8a5691e3005c53e48ef802e2a12476c017132d239e00b8aa091c7005c4ba48d1802e2ab2465c017131d231600b8b1a9107005c57e4881802e2eca1d2c0171701078e7a68f2703c63c6a007c00f00360e92038c07100c60f4242fd0b503c6415a41fcff51c1e3fc23f8c1f503e62f8a3d2c191030a1e94509841914391fb64d4818b12b91e0e25990408ef724ac0c588ea8bdb2dcc0c5819112bd09ee2e885ed001a09ea3bbc4b10a264cba3b8c67b09364d7c3b88776852b15cc14a46af8d5e1ac42ae476d84b60964494473f8af216f239cc3111e2d08763f88219043a39c20cdc0330aca066a38ac4f70e29121e24383368ddb13cc936406d80da4df2360c0171399153e00b8abf15d24a2456f451b8a36280c32c8a068a37196c46243f98a3623b41fc90c30d32459228dc6550ef60fe48a3869f218914262ec8a128a07005c3368502890f005c24344e3802e311a270c4e1154a196c53844e18cb2197453a439d89360e744dc44df802e2ed2255c017155d128600b8a448933005c57542a589360e74152444f89360e7691681208697005c59c4197802e2d2a0c9c017178506362eb85d51589047e214849b0a9d03be00b8b1e818f005c5c9408d802e2db2022c943002f065c0c98045018e0d2c00b8881073a007c077808d139503be05a871306ba1acc28d86d30132422418a8051049216a49064017831a005c077811e802f005c39c84e3132212ac4dd93970f8e1cfc28489d10dda232a1a5c9ab018f1db4022801712560d2c063801f0726132c98880df107e1acc9078498818f1db4495801723720d2c077804515fe217c4418b670d824ebc5b080250fd901160228783002e46cc3da89aa808b031c02287832366272c4e8818d19ea007c4c891b3089d031e25084e10f0646cc26f818d19ea26ec42880c689c31384686892b238224d2022c8dd125601144a047ed96821db44ce44a189421e0e5b9876d13a5128600b91b313a212844bd82fd0b6a26ec28487830dca1aa432a81d904c22612062c207069203143f6822489332d8424c8b2c84f7081c1b088670bd2089e103836110ce46a40e8827b0be2089a465c98504a625ea441c08d11052326559860b153d231e2e98400913f0ba44e5487f80c604a20b6ce6502d91d7e1898ce48e3b3db40f48f788897106c22544f98cf62d0220dc0e501d2268a063c1970326274c00b84f9018e106c0c9873913560d1c1ca817326e6001441b898482e717ec1ff40c7811a064c4e8408d811a031c00b818d032e064c08f91c113b6280208fc51b12b61d7c4a740c7811a2144077408d90fe1c7400b846b031a065c04691c11442005c8e08b6105060c440639310811b063467a887f032605cc046871d133a271400b835f019602b408f487f8326005c43f91c1113d21fe0cb8b730326065c481411f819e483c03f84cb023d21ce058890926851b362f98873201a21fa226c4e708990cde19b86cc916b0d849ce44fb99e213ea27fc34109fd04862738120915b139c98940f98d9203e2454c4e911f5211e2f58846808b0d14022487f8dda31721f2c4e707c9162e2a6858a864b0c94578473985021ce233fc36110fd0356165867e813b12fc454409b82c20352001c09d0006026a453c9910c1626ea44fc7b513a51e063c089fe8883110410e89448883110481848958cb62e9a445c65b0cba2e9a443cc9b0af619aa05bc5db016d22160fa81f31c9d21f62eb8b84889b197c944922d089921b689290db07e63a72127c24f03a2154241bc99b034e25ea284c509106d15567db912108de43ea24fc2f5255105ce24f817285d319ec4ce417385d205ca24ccb7316ce12642aa485f96e2095c564483f802e1d7c4ed808d832e0232417c3e1107d1d7e14087390ebe20bc428c0b5019520f64bd826113a120be3b6893c905b150c3a647b18f6233b2109c4d9042520ae4438ad2904701a456a481783fe07f472747fb84c60984479468b86c2073c3954543841a)))) (q (q (ReplayFast.packedGroup 6 0x1b445cb8ab315da29240d382f50a22196c8c987bd0f861c24397936102ed1aae16d872124c60c540288185057d193657782611569188e76582db24c60c540288611830a282216dc36124c60c4c16d8245019517d64a5818511d9007e468801f09f517962f285f514b62a522fac5d70baa294a2f2cb8314b2176c558423d85fa42fc0fa8ff8800f08f4003450587da482c97184268a07170c22986228897051409c8f10889337dc0998e08883724940c888d8882b112c20d899288272cec072864c87eb064449543ad923e3da2192c66d01fe029448f8f32827f0c947d1909f027e392a192c3251f1e05047194325828605546fd42ed923a24f44ba80251301087e192896e842b039c493418f8d56137a079c5f50bc902d600f80b5075a03cc00f80b5082503ce41d917d097e08540c780f3043d0856312801f016a31ac13f86d9120a140c18193af096a129c4ec80c1229d02d610a8499016a0bb43f64215842a007c22440b5803e0232049c27f09bd007e13f84df12a20dec3608625082a02d400f8505018e0d2c10a8093074a033462e86110955024e277809307e9026605a80990e251416312849904fe14124a8c6250d661b4c6048499129b095c07748b19f2238d40a090a691071724200404d809a102c76288b08b9f00142e78c371c411fb60c886c08dfb1bf4591472d8e5a2e0a3e7c51b031622423b3c883032216d43f647598eb21f3c4aa470d831606143b389a513122684085870c8f9f064450947a58f4a1fb43e7841912aa062c4cf493982663f1238ac71516e1246e3c0818b0e2a1d9a477c8ef02a604ec7df48efa17204f47cc485f89823ffa0f1c1e30292051c42f8ff483c7078c0a98c3a91c72154454488f85f6223a465c2af04e60c1a405c80b21492316236846f1f8d22a64d581851441220e2da876690ab062c0c889608143028455547678ece26a240fc7ed0ecf06440c28a1c8ec7425c85583ed1d111d760c889508eb3062c3ac475b8322227a153c307054d1d660c2899e8e6723bc0c888e287eb17541fa875c8e5b2c1c3058b768e2b1d6c57f44e5906a4b82261c4c30ec5134e26192fc897b13cc5e4932e895f0fbc1f58e9082b71b144d440f7830a27440c2815b031603dc2578341211212f44ae8aa9162e1b241298ae2897b06140ad818b01ee12bc1a09089097a13dc44044bda2fa4d5c46888c504a6246a257c9a912722d9427b935682b706144a380f7095e274440f8bac8243270432c89ce81ef251c0c581851706056c2578b710242274407b8ba482431b3c24e8bb713a240dc36480df02421d9c3e1936315d9056e4a3818b030a12f45d2815b09ca12f429680a3176d12f607b89d082b72e0c27586ab0a1e062c0c2815b09a626a449c871501be2d541ec86590979134e5c182ab169a13ac355850f02b6134c1ec8b9689f3062c524819109f11b1627c818b1491193659d80e9138113e64a388812036274459086c904aa2bb2272c27f132d12ee36782aa897313d436240998da602643268374895f09fc36944498932098c046441586ca09fc37943ad875a1262209c08d04ba064446543ad84ae098c44143a78c162d1a1c9c4f916cd0cee296928b0a4d0bb61c984bf22f90ba631c9136829f18dc89c412d86e212ba070c3df080a02b43a1837b1a8a0d5480d86250182038419d812d0232203c28f82e9029e0bb2174c405015a147c3a184f308aa1cb41cc887d07fa4cd41ed854707a1053e30586250c0620ac8978e630832053c5be8a97136a2e141748ad28677038480d862501820f7c20280ad0e860dec6a2835502361fbc258851f09e6180c176860b105645240a88e6285db2e2c54f8add13762e6417e82e986762b62096c0e12036189406083df1a8a041c3a18355025a1154174412d81c2406c31280c107be3514083874306aa04b4174c2e90c1618943018687105644bc02a84190e650ba65c584a9082904b62028d45016204b480d86250182041c1aa851509e61bb424b82e90c160bb41c242e981b21a1c1af83a72322084c1a0836d09ca0ba486743a78d0e373c174c2570e6d038680d862501820f7c20280ad01623514083874306f60d7c1aa851502be0d0c1b782e5075a1fbc29385e3092e104c067851f00fe0f041e383cb02320ffc40384150c161a1c0708baf13962e742248aaa81c3038433d82e9169e2d242248a7e81c3444c75b9161227241241d380e0882b2e44176ca9f05da2d1a209c15f06be0d0c6a2840501620dbc3f785e310aa145429380ad07c2033c28f83c723220fec21043ad86be0d0c1b782e5181218941ef8405015a1d0c1bd8d4509e6148c067851f00fe046c20a84130dfe1c1c04a83ac882708a48208412882b2df454b89b508922e12209c1c70952128c5ce435587be25f4355894d06f6406c2098957097210542738b0713222bec1ec875d02b24ebc3de8355163112e658a82ef14d22644224c5b510b9104e20a8413129a0dec80d80e71321105680d8b148827406c587894d06f6406c4c884f312fa406c31290ed0cb2104c3e1876711521fbc1c2441392fa0cfc27386ed092e2534202809f1a8a041c87686590f7a1f0c3e387590e0a1d9c37488a90892258c0b484bb0972104c20a898f05de21740ab805325fd263e20280ad1a8a406c3bb8af7130704643a6497d929a1d0c80d8b2292af) (ReplayFast.packedGroup 6 0x43c506423980aa06143d142278c4a1a1c44f898500aa24cc47c42058a36061432d81698cba270a091cf0d027237ca08ec5451b0502ae07f87de803f0d7408e80ab23621c840b482390246111c80d801f1d9606dc1028245044e196c4e78185148d09160bd92d6844f2acc17a8ffd034e2bb2102c1b72362331433680d581aa048455982f51ffa06140d041218cb619745d140d5930a25dc09082a88157047400f835d059e02ac1a18827235211fc8e191a302260352055c2e5023a05a411c812306ba111c80d801f0cea02ac4c28aef0cb6188424b852d0da206144fa40ab823a0b9411c8123003e19d4055865b044e1b44102852d092e18844bd4227823a05a411c901b10922742055c1231d9604740b481b7003e0b4411c835d088e2ad40d38bb70da202ac7c180ff02663c82102cecb023a06dc00f82cf0da2089a0b4c205047204741ae8447203605a2102c2390246047480d801f0cea0ce432d8205048a127c3d787bf23261c7c4da424592f606144f342058c4a04741ae8447003e0814390877723860ad2102c625023a13cc091833904720d74223801f05ca0b3c1628249022609ec013824b062a0dd41458245198a08144e28ad912f50a2e312828a856b0914145c59f10fa20e2122c625048909ee1ae85a52386468c8d293570d5e0db415a42498492129412642458d06151443785bd107108e6091835d023a111c00f8675109647043d6878505ca08e41228339109e09ec289865b10561adc3e186e50d4616d43398aa684f7196c41586b70f861b9435186a50b6a128c555424584721e1408e835d088e193211cc11d06ba1eb417291c123aa212c0918447003e19d45c182db0672196c27586b90f861b943528497094620742898bac82473b2c1228b3b02461e1453b82611581048e0918238848b048c08e8ecb1096266a055c0ab0239089e0ce852d07960a32091cecb023a406c308411d90a2047425081850d81047608e8093003e19d4765835d23820d143d6878518960b44255849906960e9416e84eb26c6196c3e187b10e5e04dc9c7411d9d960bdc17e8908803f047413f801f09bd04761ae8447023a089c5db835d088e0474091884b13a5048e08e835d088e406c0914227823a0d742238ab506ba111c08e822704c22bba113d01b06ba111c08e878502d3274c091c185149504760918185023a406c0558a4902d2406c8dd82be82d33b2c0b4811c83432cec4f181a713e905a6259852d0da219cc26584c909e20d7422380cf241e1184459860281571b4404cc4b30a59014627a827e803f026400f8123256e214476580508133048c4288ecb040e014604c8165232617d200fc05106da032c0898123023a007c4288ecb06c2219c05582cd0586092c197863d0c7e17a40008421073605a2055c05106da032c089836110ce048c00f885109de0cfc76580ab0342092c0e882e10d5e16ec32185d101321aea0d0c0510246047400f80cb02260db405588511d960d84122863d0c7e17a417181b704f222bc1d0816981324cec2c340ab86c2089c13d824510360b8a04cc33f09de1f1c37480990f861cbc0b285f509f602ac0b389e4813305941988168803f1acc1b08099066a0594145801e833b19146e281a103ba0672145c1850516250a19ac6b318190a2e0b282610155047609181650d663b2c07f866d023a0a2c4c58335066e249a19acecb0d66262c336816501fe039c7b4428b823a3b2c359866d0246059407f901b05160cd419bc0e51ed10cd6359866d1ed2039c0c28a028517406c0918ecb0d6608be0c2851a823b0144091828b1d961acc4c5836d0cda059407f82e506c20474416885102c209e419a832f030a17d4103848712fd047610780510d660a2c3698ecb0246059407f866d1316214419a836d06c208bc08e433582ca3234198c0e50be9083e08980ca823b3b2c028828b036e1acc369866d06da0d8408e869d05c20cbc33f824b04f216ec31e839f115d04767658123051606dc0b288510d6619b407f83610646083410780cb04760b8c08e882f01b6147c3f1411d8a3204743a6428b80a2048c102c6d120363b2c27782e50462081459d87410f8e1ba4145833718720df442e428b830a28da102d01b1d961acc336816501fe0b9410281851475081632c885d01ce18e47a3412380a20b947658123040a1b4414589d1066225ec4cd89c506722b62198cecb0516266c0918cc5040a1b4414589d11396128c4bd865b04c221a44c287af0f7e1adc2e891ba851737040914205840a3b2c4cd8ecb02464adc0db852d040a261441b86b30cb64134259866c836f06dc02080ce824701443598ecb02461b043c286e103ee262c336828b069612ac099938f0e5e155c60a428b8d66262c172892911f6153c48a83390f8612a4074872f0dca1aa40fa828e8247048c145830d813e032a091c1230d810a2e145805085bb1acc1a584ab09320e9432d81a70bb63dfc4438f7a85170b9476586c10f0a4704250834b095612641d2865b0a160ce40d385db09d614dc14587bd061a4c8a028c3610f5a0ddc3908051130a1b04368883c80a3498c1a383770d56014416dc4df0da22eda028c6ab0c460b6c9318315208e027c1b0831305ba041c028833106ee1c8428884a10cb6464c3de87c30e121cbc36c830d06691b662858176866b12ac19a84988a23)) (q (ReplayFast.packedGroup 6 0x5240998f92898312fc260927109151aae4af83e512e91aa61ee8464841f02d410784a0802f19b400b80ff1ea504be31b812e8d4b0d74103834324ea044c6229199044a07e495e46a386224c1a34ec40908163ba22eec6370bb919fe2c984090c6210922aac361040e244219bc33707fd0ce607f833888e315543c7847108da3e8232fc1dd09c112e61a5865b09bd08b611684b8889f19ec5a64425a4be10943a84069817e02f40348d44883f48f420f44258ec210921f2c0e7089d0cf619e81a705e603a432f86eb07c91936378864d213e11d485e464d88de202a194c27306920ca4103877f201a0d8440382248c4f189c7e081391cb9189e0a8813d1c0d188e1d98730847f12c411f444f889e443a1c6c38d1eba1de41e84611a246446431a911b2642448434787b9223d182e915925e8beb144c49844638c9e118a2f2c45f128114de45788088a3323cc3b6890e833f067c3f944fba0ce0774804445f8a6e1462225c45f09f50ad617f82b48893112c224400f869e003a2eec0330ee90a5631d82948b17168c39f45538aa6162a2e6d2d904fd0cc6198821c81c3038405a44b9897208721aac355016907ae0f5827e8b6b200c13f45878742333a2abc6af0c4d153e27b9027007e1e2a283c507134e096447d40fd8bba127c07e4141828222c212ec26504c609745264545843a1b5a29bc8c51f7611d48a345199f4a43fc2389108863b0c744a345178b9a136a288c7a30e9113d63218839128d133e29787ee80e716bc039851323b505f617d817c86a300140f98e34863b24ec30589188393450c7dd90ff1de61bd48a3417380c623348c38128828701a42b140f781ee054409e8e0281ef3efc09c8e5a813320d40654051819e09fc1a88051005e126c2238379063a0892028c173019e09fc36492a700a20d4435680f724da149c26785130132081c0d487a509ea1e8420e81c9242a115c941813d270e3e4204cc27f01ee0144293851324da05cc04c86c9254e1d643d287a10e1a096c42a89fa81ef05cc04c827f019e4a9c1a886ad0d9201fc1e5832909ea030428881430a2a145c07b845e8a23030428885150a2e13ec07bc33501ee0dca28bc30901ee0c1a288c0c10f4a246c89344fba18218c485444f590a2081c0d487a50f421074051c7672151026627a809904fe1b2495384fb103e0d9c24d844701460d6c18244fb84fe1d0c0a6c14d02b513d613f92a70d920144936852d0d9e207a0b9c0cf04fe1bbc1e38172813309fc259809882ab0224065409980a209fc95386c901321b3c936881e8133026413f414d83222dc20a1c7670f4105060a18155118104d609a8141026e05346fe44eb8b5e215a252c78102160e1224fc0210036030a24dc27f0d9e0dda243d1f10bb9119e410827e82833cfc78381411bdd11867d686311f7d117e31c862f215911762da82fd218d110650e810b16c910a617e8428885713e45ae442985f62a1a210c3ef10c5107617e87a087eb18c431c90c0828739340a18dfc8743014427a8044873f03940738abc87371964450438f8da20a2a1bec76b12810ce6336826d09c23cca19bc37f04510cd617e888e86630d3436586c6865f1b040c8808c864f1d8c74183eb1d090bd6214841c85c30bf456c42dd8be6192216dcf691ed61a3c7ad42158216042453d4017802e085447642cf943206144d24111859a01bc0889304857f0fd446e412f8c724572088c111057e122456b4111857e0b3403786dd025e1fdc26684cf0a2e04448f18305060e0d741a0832f0476032a097c2cd00de036c09382bf085648342a086dd025e12244518fe70bbe22f42a183a2858b12a449742c3a236054472842bfa68212241ea82cd119a2f3421d80ca856b09cc1ad838e85470d04193423f8d96119a090c121167508e62ed8498844f087426f408b81160cba10ec27f0089083e084819681ef0d8c391817f023221aa06ac65909361882057c20d06ba111c14580af0cda0aa436880cf1b82406c00f807f019606dc18280ff115e0dbc189831501aa217c06e812b0a261fdc1258599234a467c1fc40d5860a19b425883cb025603dc06a8b3a81ef1a1c3368603044e20e411c82a30e6e04c410e84e10bca04ec7e640af819e3704154828b0da20d74223801f06820ad410780af0c06406c1e580b3907203dc52440af819602cc0578603203608fc8d2919f096201fc3078387130a2bb439b8238856b0d0457a82a906ba111c14586d10c06033c6e0820d2036007c065820f10be02bc059851f00fe09d415a84cd0a26183c095823b047e037414e82bf077a0f0c16242bf8c060afa15ac27510be180c29384c50c1e08ec11f82b5059e0374246829d057f0b6c16183c9057e11042b08a5885b71a1c113814f0e6e110409e81850f4629042368fa6859f4784095848b10ee295436d8c76856b0ef41e182b4858b20e4161cb83038e0afe07b8a37093a28f215ac60310722e0c0e380f7095228da154c01f0e421d94182420d819e331400f901b06ba0aa418a836f041a04ac18287b30a3d0aa666282a906ba406c00f812b056a1ecc3b48313115505760ae8bac856b033c06580af0a3d053e02a862b029d0aa61ae844705161b44278801f0196331406787e10d0e00fc45780f101ae12cc18282a908ba0f241fc42a988be2fb41e6428b86ba007c096427b8216) (q (ReplayFast.packedGroup 6 0x112a107c12f0d7a44b2105c00f0b5213cc30088830ab9049600781250625082673486311cb1070e204859307b1068e01482e70bbe32220cbc4e1215d064e00780cf07960f2425e4177801e13c444441098ade003a07dcfa91f6e26e476040f9801e40dc17f80a481df1ac435687b6808b01144a04099a3661b52033c06726f9023e2388639128d0236258800e808b1dac1858f9a804b1df40d18be2803b21ec00740198d92003a00bcdc1001f087426f81930132003c04686c101f231ac00b8197004a259a00bc34b001e03ec1ab8ecb002e006407d8045011e4dec007821d01821b4c077801d12050116007821d008a1b4c155404581f6003c022401981f602641a4800f002e004400c802102c608243ca800102121ffc0938045818227640078881043a0114369820f1fa9042607d800f06ad03ee08481928133026410e800f032621c407d416b82663d0a084c35d043a003c37940fb8932003c4a6888081df03bc007825b110103d611b81fd1009031e37f9390816b04c45fa88f4801f0234360800f032e005c2508193044e042407a8017094247043e1870b016a1e14063835901dd03d600782270e0a065c00b84a102120bbc0c980f500ee03ec6358d4912ce037c254815681f7064c02291c1002e12844e681970212142c05a87bd0e120c340bb40f5819e011204cc6c1011b005c0c284a0801f064c022801f01de003c04c84aa801f03d40468ecb008a03ec00b801f0942011400b81850d82032c496800f041503ee10e89050dae03d410e8b73002e251448e81850d820d3c32d862518d645f40b589750cda137406f84a9089a3aec89f850501f503d600b80f48327005c04680f583161282072c247019502d607a8498802f12ac00b82710133094c24c4017802e11cc0e14017895601140e18937016a220400b835f02be08e42018323041210b43ab80990cae1a1c0c980e4836b386c0ee8e2c832706d4114829f0b7209f42ab40e5808a070c00b82390806082421687570cae064c343893701ca005436084a7053a1252253c4ad008a070c00b82390806082421687570cae03942538560895b08e420182090386011421687570cae026425a80f1038610b411c840304121d5c32b801703261a1c00b80450386039400a86c1092b12540b38e7f03d23aaa24acf5903d23caa216c045019e01fc02280b51102100c11c80cf0442070c1af83710c7a1904104801701ca195c34384a70ac20f041e383cd0b6212d421685f0880708e40e1835f126e0d040af88c284730114067804503860d7c1b880b511020d0400b80e510e6057c06580ad095a08e432084bf074b125420186c2847312b402280cb015a070c1af8341002e0394439815f097208e41d284bf80fe183a1d2c78903ba33ea11cc239074912e6584860f098a1ff211cc239044d12b602280b51102032c05681c310a21dbc2e585c70c860f241ff83cb00fe195c1d284a7038d0be61f583ef1d2509c6022885101dd070e00a8733002a1b040c88017060e0be402280b5110221440e184b90a8a09c425644b9802e011442881c305f20c1c7ae84ad8a8a418a239c01706be0c148ce441f894625020a8c1510fa90f6620f925e865f0224398431b8afa2102189c4330a390b8648587fb128d09fe13f8947067e24fc16cc2e1120109fe0b28935008a1b4413f828f06be0aec1b8890b014a247c1c1428f830a23aa13fc0450da209fc47584ad02562504251804512461a1c259831a84ff011427882bc831f18346a24159879614b207ad36307490396428885a8127017c3054017808a024c00b80f5065d024e13f8ecb275e005c07a86c105b20b94255831301260d2c19f84ef02b2063c072895b074a12e406384a307b21d04310850d01f61ef43e187730e0a1cbc239828f03f6055a189c017019602b418986930996483a189c0130e990b66428883106c60dbc18980cb015a260c16c4017802e220405a8044802f138c00a84bf0d664ebc00b44e3897e00543608ecb275e0cfc0c886aa897f01142da84de86f70d8c06581df015a260a00bc98b096a129c00b42ed8792324c420408b8116145a10fcdc10089005600a821e81db204c38c81d2802b40ac10f851509ee03b439e90270d2e0c4405686170029013e2eb8b89009e2e52076c0ed043e0bb428a837b0cca13dc0b683090ce619b41b9891f1ffa38fc0f9890085db0bb43d3902685db1454970817f00c20c44472421f81da087c02288510a0d03b636480ec843f0dec04640ed808a0dec635883b22fa037c25f80ed09c630941768093043e242447888ad11cd0bb630b8692843f03b4428827f18d60dec1768259043d146628c8265128d1bbe7d3813d22011946872865122490bde17b89928dd706144c24181880a060440c86d481f7196c07d46e989ee473c2eccb6709ee45f4572818b1482214412a8b18859f0b3c0c5819112b114263ac85d9130a06440c285088dc3232c18446dd90ba26aa36cd0ef07de437a363d1b30c051aee543818b13c5176e1ca84b309791036206911c82d305a44cc45d797062e542ed8ada8a1327ac2848a1c8117022c26d444f882a03fc4488f328843113c5d643278ec6108419343179cce04e40a28fd31ec62ee48fb418d862e26142ec88f8816f2dcc0c68ac70bae02dc5c1439f873e261235cca3b030a062c4d146b7828e) (ReplayFast.packedGroup 6 0x5f6336818b1476146c24e90ba829b1dec074c3090696113423980e9002a05f419240e9869611cc226866d01560c24067807f10a200540658373067203fc056844f0d260644343889f1e6a09644c680e9130d02ae184808d047e138c2538515047202ac07f814d275e224c192807f00fa032c05681a2829b138c11c84a701fe08fc336830906e60534227445388a6326c34144e78812103c77242f785ee113a220c29301fd10be2b88f81036110ae1918646835f40040d7422d845a164a213c23906461482027c04f1675106649a893b0832251a212d23f00b51056087841702161d7217cc2f900a90fbe2a7894082330d8c08c817e873f0d7c09540f186ae03c4217438b914e2742043c08701950d562b9838a840b146c1028185132a19644cc408999321a4408240878686021c1548207188a08943b28530810f0d0c05f8465117e033c044808704560d541c583cb0ce50e2e11385bc86ab0f24216430b82560c2c1be831d1fa502ee2df91bd036101ae03580ba864f0c8c559428f851a09b211ec28f11b908be1a582b682b7056c131898483030fbc29d41579fde426432f9050829b0d9c0c8818b0d72146c5fc894e80070d6400180cf079605340ab83a906120dcc31a86372151055e33681570c6a18dc8944157911606020a6c0cf078e0f2c0018359029a1924123834f064619b4184837302ae05ac0c0cb350cb22cf20b5d099215e430c2828e8a82af0dcc184866d02ae03a432e8f33213242bc07f83eb0b9600640b68ffc82af19b444a9099215e15a41f5842725c60e2a0a6c359092e02340678077025e0ea4090866d078e000c1ff8b831056006407f84130bea0fac79b412f86e610ac0a684f9025e139c2748b732366056a0a6c015029904be59d842b01d213e45b2844102ae229429f40038006033a005c4150826098c1cf400387960f1c00183a900a20c241b98ed72156425c85f8ff90c720c9c2e5400386b20f2c1e38003078219b432a807d00fe02340b59125220a3bdc02c840b001618940c0812e80174494270800b0242109432485890b2e166c191805520fe0c2408e85c1047905ae336865509c207fc0fa8057036e006407f816b0242192419183090d6a42aa0b5c62502d6083a0c0c3d9048e0602001c66d0d821384363912521ca194475380370ada488c3a386f90ec2109c130825b00060d5411746c789c207fc0f486c7024220e431c80d120e11b1e321864901a20c8c184905a8d8344c48ac90eb1d621af631c85048303060432a866d06260c241b990ab217e1ad685189b91dcd1956898910d22b226e477e41818caa06040b5803f01fe1f7400c816d09c2146c02b81f51f8505ae32a818102d60c4c9cc805106121e8476b823c82d719540c081210a361ad40958fc30c7205aa35ac121107213841328891003e330494281bd00ae07d40ee907e8d671acc785813d06b23d3a359c359029204cc7de416b82d63ec2358c36104911aae184872b060d1a5e22f863908e119ce19182e687371b54585830882d30e6c0b4466582923d5232dc5ed0cb21ae205bc0b700321d6440f85d50bd9195e38a818b0f01155e1ac82e68a2328ac0c289b6859f155c167418d8a2206140c6447b89b611ec06d81c08c8b4e6444b86028c473d040a390a8838305cc41a887e807f4e1c0e0803f02330d8c08c88448c2f00842944103846a040a307c145026638120aac1552745121e24387948c1b28ec0c58b5c8c173ebc0998f408beb04842098f468be3006436345db832223722ecc1471e7d0ff63b5880d0dee386a129c23707fe0ff432084cb04a502de288818b016d122e20182710a2a0f3425088770915175e27386b48b97109c97185be8b6b08dc0b1919682e31fa40b883a104a500d61f680348b0701441a68ace84bb0974528825714bd0cbe4ea8582801f0cbc007418f831e003a0acc159001d06060c0800e8b27472c007456f8bb6003a2abc5d9001d153e374800e8a8b40ac007437b86f6003a297c5f5001d14b6311800e847f08fc007451d8a3a003a034c069001d09ae135800e80e701cc007452b8eee003a1c7c38f001d14a62a7800e82e705cc0074527a6da003a144c289001d02be057800e841b083400745258e86003a291c783001d14869ab800e8a2f207400744e589ca003a25ec4bd001d133e267800e8987130c007451590be003a269c4d3001d0f7e1ef800e86770cec00744bb8976003a0efc1df001d144e376800e8823104400742bb8576003a286c84d001d142e413800e8a0f212c00744f7904a003a279c529001d13c6414800e89df203c00744eda65e003a271c7ef001d137e3e4800e806300c400744dd8e76003a262c4ed001d115622a800e897f3514007402f805e003a223c447001d1016202800e863f0c7c00742bd857a003a1d4c3a9001d12e6953800e896b4a4c00744b3a5c2003a258d1b1001d12b6813800e8957331c00744a7998a003a250c52f001d1266936800e88e74a5c007444d8ce6003a216c731001d100e289800e87b3148400743598966003a1abc4f1001d0d3e365800e8697145400743238da2003a189c6cf001d0b9e296800e856f14ac00742718a4e003a129c525001d091e291800e847313dc007423789e6003a113c2b700a21bfa006c5d1001a0a343228041257a09cc403406d80da033210ec3730612))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec032842d099622f40088469187a00ac00d80bd079a0d6403580d10476090408a8029060e07440ea402989ae0ab42bd83e90cd20cd41988028822b08740558946817702f408a80bb0506276c8e091b307fe0064065844301561a9c43e879a8177052c1ff801b017a0f3408a808d03720c1414082a9071e07ac428812b00fe0f8c9c6887d113247a447080bb033e1c7205dc15d017649020dcc2a9071e07ac57a80030d4e21f444c414b803602f41e6808d10a204540958307066a052c34383931f36105c16741b39f2a18e47c8414b822a006c05e83cd066a0c1c04688510256052a0a7c265103d052e428808d0d0e0b3c0c88415113e3e6a08ac07d0012150c28f807f06c209e408a880707fd045600f807d001202f408a81310612276c0a5814e833f06e405dc1f503ba098405d9066829f007c42883a52316207c13282610dd627aa0a5c01b017a0f34098830913b621441ac83310d7217b41ff85d313aa19640cf411583a2007c11b83ff085a174c07984cb0daa0ada06bc2fd089502f61e4842d099606fa039c94706fa053a016c00f230100a62258946803702f41dc83bd003600a401684ed019e01cc1d340bd803600a4016842d017a134c2d783c1019e0e9a05ec01b005200b405e84bd0782023499a80c9074d02f62959340805316841dd939107fd006e00d83bb077e094a00dc1b3072e00941d885af0035009611b855d07b6231a00dc1b3077a00b408a8395072e009442c814b0035009605e81b3077a00b40f683070612009408a8395072e0ee426286690732174c2d583b50052008421b8251069617dc355866719020a0c928402983da009408a802901ae09441a580cf0ef5035e18380db01ae199c37041b3817a00b411b842d07fe0f742f985d30bde329c1d883b503c207b4184864b07ae0d640d941e1885a0f0426941d999fa06e62e581f509f502fe24e86b8817b10ac19185a70c321fd2020c2370aba45ec2f085bc804b009410086c303c233da016c04107660e5c05e83b1076a00b205ec2370aba179c69e402d8082114c19b839907720ef401691db26fa293c26f83b30fb21f945ea829107320e5400083f70c0a17cc05e80210df610dc2da834b019e02fc013877a817b076401480bd06b612d205ec237017a036c095834b09b502f628a80dc8083114c19b84590a820ec41da861307fe17440c3842d09a20f7405e83d70082020436d851f17ea144c13a80dd0c0a0696164812a817b15041d883b507fe10b41ee86130b5e169c20f8237078202f40dc8c5d0c960694017842b1595069626e81a5066206ce067841b1282242c373825f043623541f28b72834b033c17040bd885a0f7426885d1030e02f4184830703661814164931d005102f60678027017a069420288f6873f0b241cf830688b3107c2ae857f07fd114e2d083bb0af2157420fc3db08590cde2298459066e107c45d445989a614b219bc453066e179c2d788f5083f134c20f4453878202349a088f4883f0ef421643a98aba1c940dd42dd86460b721d3c9470b9e1bdc31c89e086a71fc422c82010d85051667481451c1a08047fb414583e607d471c4105805e0414090891f01c20812091c2050c1e048a09cc1390289006e11b86af23b6157400d83db11b50cf62bd8462858b19b43438421024244f212bc91f02090956336891f207e07cc72f4117870a19ec21083a715f503ae07589bb048a2e5c0c2825481d703ac5c58245172e24ec1068019161e095c56e40eb822e2d1c1ad8ecb088e2cc45cc811f01be03ac6a489ba822f09145cb811704ab28c4070893a822f045c2878245172e1dc454f4245848a0b141d48b8b067a2cc41558b4704aa2e441b8886106be2c3c54f8479146109560468254867b09541a98281058a09142a48a9f07522e2c162850b088e2b7419e8b9887530d6412a4353811a2e4213dc27b16890b1612282c509ee2d5c0c58a30858b26ec0c88b5684ab0b9c122c32316ae062c0c8893b146226ec00c885115ba0954587423f8b1e07a42db87910c3e101c33e8231056611f2111c13d1f22145409e8353047e088c0a882c509462504201848d048a0fb4736435382a2348c28a8353080612341e183bd027a3e447c68f950c721414736435389460d4a192c34b24220c921a9c23f04b3153c2548258864b0e144774259937a06440c28b59097e28ca11fc23f094e0d5c24c8223027a3e4412c83250f4a1ca41a985f1016e3e5a192c4a7041a030447784a30709096625884a3059d08fe253841e844713b4265920f0a5613b420f834b0d6e04f478284a30a9e0b3c07f8ecb0d0e08fc11142459a460ef409e8f8c847f08b47c984a3148206144a0854f113d08b617e80a084473e6c0a98fc0837f0f2c27641a3a0a6079c719417b80a24c5c2cc863f0b3a08b400185cc829b0ea49038587061104e609c81331be9051670381451e1d03a60468003065a088c0df40ab861203a40a680cf019602ac1a784b90b9a46cc1e587a10c8e034435340ab8156053407482cf06e6032c067807f061218940be8359034609140bd93350c9a0e4425688e283470d64067807f089a13240bb856f059e0a24018938707920ef441f864d03463e4c85a810b03ea279a0d1c13d1f1e238c7ca8e6d0ad600642298f9682fb19b40be83c70f9e0f2c0b5417d8cda05f425188912175) (ReplayFast.packedGroup 6 0x1ce36a8e471cb2387410485ca80d302341e28063008201a427f86870b32025c05d84eb272201ca05dc37d101a06d2034c041019e1e1c034835908ee00bc0318041237203fc0828489097e048a034c3c500c6010407a84eb272212043c34063817a15e400885bd0b3e48a42c583c500c6010405d82210bf6033c21683dd011a061c0008069001f003c28c406992820d6400b802700d2101418589470ffe096c052890d122e047c48940bb80221e1c04bc041019d018e2e880bc80230f14008405989b2025c293400f87fe012c184830706c20104139801b07a208dc2b9937100c64c3400782e31046192c06782be809701640258041003602fc05d80e503a2073c0048113242a162c9c88397022902ee020801b017616a40e78009022602ec45c93710b160f1408ac1d703e607f400285dd1fdd044e1e8855b028903961b088f501ea22d412585790b3e154205fc041019e146202cc2fd0082006c1f18e351c66016471e84090c62039202cce331c6a22e405d80d11bca102c02c89b91c724dc41e2858b1c7638c47068637007a19e205dc8f5249603d2025c3350082006c05d804b1c66068c10081f32142162c7f840bb8082006c45c80bb26e202f61e283fe8177010400d83d111ea0e5c105404b817602f405f804b0896039627c8b54817f226c33f807900be387a025c58b24120d44025867e817b38f410081f303ce43047fd858b20b902ee05d8e3d215a08040f3869d21822f9482e40bb8812139c71a889b04022f94854408f87c6070a020c2370082023c5e68007119e138c0b984b2811f01041a58007003608dc24c808f011a01fc1e583c7017600843498779017a036405f830708860d7c34380c10b620ffc21685e7042502fe11b8499011a01fc05d80d9078e0f2c098815f01960ffc0bc8806817b115425f86d5060e0144346813081770704272408f8082001c032c50d046e12641bd83cb078e1de418389bf0262107c36d86630a824a3202bc3590ff10106295805700fa019405d8007003608dc05e8661018601042b7860726aa0f1c2f986630ce60b3c05f8561113a023a05ec0cb00af001c29580650176233c3bd862507c610ac1918cc105ce0b7442383c70db6076402b40bb87920042032c52b000e006c05e806501762f3446783cd072a0304294894101ca0c7420682b881cb127451d818511b102ee05d852b003602f403283cd072a001c06280c10196198407e80d7027a05240408f0681af118409984a51ea1031630b8464817714ac4a3807d003602f403283cd072e0e544518007016a02ec330849f0a52030425180c5113a074c22f81f5103e114415a8bd4818b006c2b08bd50752207c2d882b50d0d02ee0658946816b0fbc4e3818514790196022877b238208f2022c3c7000e0102021c839103d0106354842c805b1e040c2838a802316e42dd8040800f001c1e380b5000e00b402286cd0766150c42880110086006c05e87f9072e147c2f483070c8604942e981d100c902d600380450d9a0ecc05e8131078e0e541cb86190bd20d3c32186690ba616b41fc40818c6218e47e24063849a0d841274045805a214400880070086006c05e8237078e0e542958063008a0b3c24e86b90c1a1eec34b4045800e0f1c030802d10a2004405e8081005a001c1e380610a86147c1cb8011017a0112015c5610a2a09d406e88510e2e08ec02b81f50055023e22881f508bd011618384b506c21c9c022855d03a21582040c4b5236601c606b881e80c700b40038395078e214400880bd00c601941d98051096901962b08131059e0c2424e89db0d71018e0308007072e0f1c00885ad0aba1c9c25a4061800e0e5c11b806300c216942ae91e91a790186003802d0a86147c1b0804504f2006c02183c7072e01841ca8851002202f410582e30ac24e1c98880bf059d018e00d8007008600b42a183c70a3e01f4030885111fa456c00880bd00c6039402240638256006c098830113b60b3c34b881e80c310cc092919f021101160008bd510a60eca016c0070086006c05e88bd010225941e38397049a018c2f4852b049a250401686b110e900b6047845e8023001c021801b017a0d7401688bd010225941e38397002211fc03181bb0492124402b81f50bc900b61ae8007046e07ac00f838f05520f1c1cb84d300521002015c45f04b20722014d27f0bfe21f43d44007803602f41e6808d0176001c0088029022600b41ff83fb097e310443287868053001c00880bb0f0e0d7493a834306d100461918618800f0ffc05d80bd000e00440148061001e00b41b280c500560c5412582e10c7a1862015c01b017a0f3400380bb0052018461e8131001e004401680c508d20d64370857b0cd20cc41704029803602f41e68007002202ec1ac86a300520c1c1b082730056020439a857b0cd21afc006402b803602f41e6808d000e00a4183824d002201c49a7868a8053001c12686a30176006c05e83cd011a04c43318c3d0aaa0da403883350d0e0d940224011861202d2003c02b003602f41e680bb085a132c008802900ca001c18a87450bd617e41704007803602f41e680bb00ca0c24046842d09ae132c3bd8183022a310416b80070fd501961b98309179a02341b2836110fe1a1c022402980ca11a461e8029055a0e042bd874504ee080a014c30706c20b340c1877a8023)) (q (ReplayFast.packedGroup 6 0x22403d859f261e1e7c327864101e21574108851e80f701ec87840898e0601ee34c90fa80f30024233834f0d7e43d4315842880e74354878807b1e7601cc21c843d21f2461423392da80e701cc002807921a901ee039800521aa43c421f80798c36085c74b4073879a43c494081491e7501ae148829d01b901a63e785450cb5018e41c8ab280b30c8c2ab4053825e15143b3404d8a8a1e82023c567035d00de43684af0ca100ce21782810611003638d874f039a0ebc836846d20ed0026173807f079602341ac83c7008e00340048d8f1b1644b486f858f061a3bc41c884c303823a842568f4b085a051c0b390b3009a41e40f4805f12da25cc4b883f107ce111489f8379000a085c6e182670e1e0bd493e400980fa00240068047078e0d6404683cb00fe130c06581c1085a0e4401984ad006e439c7568f5b07da051c0b389af12da431c222804d22ce0de4146403781960e4425680d9006e1af479c814702ce426c026906903d225ea026c0db058210ea01bc0cb072212b474a8e6b0aca00ec0a38e8d006e39ec4038179034900de03d81f50f2609bc76a400d808e0f1c1e5802f00ba003404f84c3085a00dc01980530b1e016474a85650cfe04cc09d8eb9009a3a34068804b1d020a3436f82690f21016602984c3085a00cc35e81330276013484d804b0ab24042029c4c3085a00cc02e90e71d5a19fc099813b22c63d6c86380d100960a340719042806719241078b8300a60fb401990e680a73a541f58eb4809b3ce47ad86bd1cd500de02e912d21be3a8402c8565026600dc7a5804d24461d2c3718dc3000a0a740258002809b15942c78d8b1b1e0fc41f383f3226a012c00281f5042e370c30d870f23de48843c9925f075e16dc31782f4809715fc309400d805e011c1e3808d079601f4259804d0096014c00680631df63b8c7818eed0b1e18e40f48565084a16da031c40b048a14cc0ba8a2d0c7245a2029d12d1de241e4119858f026605d40f489d71e961f041458083061218243d0400d809a01740068efb1dc63bb431c867f0aca08fc780400d8816091413d82cb02ea2774516800d041d012e1e5808d008e00bc25983c1009a01f4975804a809b014c02c840b02ea013202cc13b2165014e09d8eea809b09144ee845d1459012e259802f00961f4423a914113723c0a025c3ef00960b3c288828b094a0304400404b8c8e40141c782ce808f0f041e383cb21fa435c88586bd1d3100ce1ff8b830db214141f99134805f3ee40178f9f008e0b9a017c05902b238242ee8fd100d2016402681591c1200cc0178053258e012c7d5405380a6023c026c2e7009a0f2c02ccfc90c721414737404d9c1200cc02685dd1fa20b9c0468063077e01647d580790cfe01a69b88fd480c738241c48fc907a2066c0254059877e3eac0548fd502f60a52026ce0900660e2449a83eb1fa20b9c0468419048a18940268fc907a215949a08f8b0b2207bc6fc404d877e18ec7d584091fa9011e1e383c51f920ee47d5858f1f720d647048449008e01641f18237009a0adc761834b019e48d43f340598a460e8c7c1857d0c3a18cc7e8404ba6823e2a020c2ef169900be201808d063d00a640f850900a202da013c5c3067900963128e531caa38840818dde803b1d6c1c940118ce628840c88961003227e412f89e6801f025c007894700220994495401b9cae39342368e48801f0104007801b07aa16e41e78577004900460078237093219cc2958041001e006c1e783990022007417383cf062622e463d8029079e15dc2de854b242a4c343ed8627004e4a0404440278c4e03dc18982df027e05040a88421022e18a4204802704f6151c7004029879e15dc90a812b09fe0f4c93c8d4902090046020800f00360f52007c0410036003c1e8804b012e0e5c046800f06b20104008894108560c8c3da82dd269e192433483b30c02095c18783fc8023010400783530096025c1cb835900b2018c008802f005246e41d9814513b60c12014d251177248d447e81d306ba49d4223802909e900be765801701fd004602c83970416012c1ac806900d60a8c60e802f0082003c0a28011012e01cc01780f9123e37ca039c947248207ec12a406b8082003c034804b00d60c4c3e2406b8082023404b804b0d0e0d64007805906a6018c0348145060a0e5c11b89410cd201cc6408c7704161a94823802926aa01aa034c04b00820d64007808d012e01641a9806300d20e5c1d98bd504d6250433481990d0e02e4148807306ba48648c440b9811a1a1c4a08af500e703041854069825601bc16982cd250e05141d98bd509760d0c419406386b2057c1a584bf080a1e64068825109e90166020800f06a602340258097072e0e9c47a83b317aa184c14b829105fe1a1c02c815f097e10143e680b880b304ac1be81388097012c04b877a80970d2c020800f00361a041ac8237056e01640258483060e0d8c277817f0f3216d202cc34b02be0e5c020800f00361a041ac80590be60ecc0a28353060e09441b1879902fd01660078041046e190c2f4805911ea0c1c9aa84ee80b303442d488430965008e1a5811880232214002400f802201040678063001e008c0f980048047251c2cc8069078a0164025830900820b8431885190692081c01181a8801f1664034804b06120f14031804107c601cc2429215001d) (q (ReplayFast.packedGroup 6 0x44e2019c0470036009402d803305a2234a019c4a3004e011c02f859b075e1d549748025007e07740198539056614542cc8109014244e202dc02700be166c25183af0eaa4ba41e48085095220447ce81dd00b5021625180270952017c2cd83af0e9e471c1e48085038a4372042c05f11a60acc0ee8032808f011400d8025007e009c836808f010a0014023846b08da41dc16888d6810b4a04042408f827a3e12023c3c920ca00fc836807f004a009c04784030a2e011c2cf85150211023e1e4906500fe0fbc023859d0b660e44042c1491e49011e01e9207272241d4838843d043210bc140828725323c92022c0250036002403e85010b4647cc9c8801f0073053436a401b807e0654726801b027a37f2019c59b0925006e01f83cf0aee00940ca8027022238842cd805f0036011c33b8033075e11ac09587d309421262019c05f0eaa4ba4042401b804e065401f81111c42017c2cd83cf05660b4401c801b0925009601f8195004e01341ea83cf05ce022c320863f1ca2394c2078de71ca619cc183804517b601246ef808f026a0a741508299000a00cc33b8024811f044401c8e2100be06aa045ce4d02a638d2026c03f009a151403f8673011601cc19a80230839022e01f804d0a8a01fc3398307004600fc008818b0ce622a2039c07f214e4a0c11180d32426129c0e0404d8ce602aa022c373061238d201fc0cf007e01140268073011a1a1c05090b11f6e0c1c10a84bf011313f44ef4073807e011402683cb06b202340458687011242c47db912b026607d40398f4881170f2c0018305011502262a2801d113e12fc0c28a3b1482039c27e8f071f5e3e440fa8073853a0012026c08d0d0e08b409d8fb6808b00241ec807f007e046402282e5009a1044765835b0646007c981919d000621f468a404d86e6151420e404580fe00fc0ca8049008a01340448079007e0024013819500920134044804500fe0f6408c83cb06b2023424b80730a8a023c1a787670c15023e32d82cf0bda1ae40478faf1f6a07d41bc8004811f04cc0858475054a18844a940899f2204cc79640738796023a026c045001201fc1ec8119079601340398089011f000c184808b97ea0242044c3cb06b2151404480910cb647e485740898a8a0f2c1ac92db053a001432d81f5225101ce022800900fe0f6408c824707960d643568051069e01cc2a2834d135a332426d80a325b60a742c388e10b8a0b1c04d8285019501ce18481b701210136022800900fe0f6408c804d00d346cc3d0404d809a0d64184845b032d0116004807f07b204641ac84111d960c8c00f800317ea011403480ff0032470430140458796238468a854d008a1bfa034cd4900123b2c1ec841106b2022c19c403f86b202340398069019e002403f83d9038200fc06c80891e5a023c08c809509363b2c1ad87ad06710256004824706b202343d082cf003240a4988939902fa000c3128602811f0d640468497025600541368583126e023c0c880e71505023e4b9896912f225c44b5867b0665022603980cf00fe023400483d9007e01a41ac84ad01120cd409584b10a4a24dc07082c481130d6408c87a109363b2c044406980e60654034800501220f2c178406980e60d6404681950092023c04a800900fe0f1c1ec81c1007e036431181ff03d2415404b812b05aa201c07490ab0b063b2c31a8069065e05aa04bc85100460e3204ac8171c69023e04683cb113601bc3e591f310a20cb2039c70100e50216203853904620304729407b8ae2471c8f78085267d01ce0398359011a033c004807d00fe07041ec80d300f604ac16688e100f2022e20882ff1a92022613684e10cda3d1a03dc24707b2214401180ed060e238415e80e1156501ce000808d032a01241cf80cf001201f403f83c703820f6412385e3100e0ffc06d8003052e022a024c16302c2147c5ec40478aee0124250849909c604aa01cc2d1059204442bb867717aa012494087d9076600e426a80db03f2050c06440398512205400783a280670a146804027819e009c1e590f30066427401c81e903ea41ac00292eb06f243ec34790f8807300cc84e802700120f641ac808d00fe00e47d081331e7601e42088073230a43ec87c8047014101e6183830900460132039c009004e00e47d081331e7600cc84e83d906b2023420891850d0e43e4023cecb09c100e6019909d0012009c1ec808d007e00e499c90fa8073009c1ac80091e760f1c86a803b006642741e590f3048e163434790f905360de40b7800504de011c317863521ee1ee487a4033804e00241ec808d028e04ec79d803f1f41009e01990f321e2009c34a90fa804f00cc87983cd21e201f403990f900f20a0403d92f526020de493d88e11e76001401c80470c5e18d487b802721e901ee350909c80f301cc87c864f00660f342c080090cd619bc0e58467069e0e6c1b9909c80e700cc879869b21e100ce878800900f201ec79d803300e600142bc878d053e43e409b8fa10d2243ec98682d106460c1a019d0f10792435403d8f3b087e00ec03c807f00fa00246aa91f30a02168c3d5801f012a001487a8219006501ee03c90f100fa4a04002807325d647cc28090fb003e4b6c34890f880e701e41e4906b03ba01ca03cd09d0012022498d807b00f243da044d09d21e21a7c87c407b8aea002498d83c921e2) (ReplayFast.packedGroup 6 0x3840678021864e0022009c013019e002c20280ad01c212fc00083a1002a21441ef800900fe091c19180230bbe484c2118b8308420e2c3438385092a128c06383c9038d004e0058405015a038425f8001002a0f7c067800900fe091c19180230bbe484c21086871ec605248a6400b8002002c123800d8012033a005c37b001600341838151066a349a006c34b00160cec31281df06f60b9c000801507be01fc19a8307044601cc743800d0e0e190484a8505216900367438739030242da005c37b0016046c006400b802a0f7c3e99213060e007434383350016052485e400b8d0e0092000c00d000200541ef822f09c6004c011868700160c8c1a78303112619b4227801d032205a4868400b8932138c00980230002000c343801507be03fc11787e90042014418983031126002c012c01d1e69008634383df01fe1b540708413024210847b34001819e003400980230042126427183c107960f1c002800102aa0f842e486890c8620e421082f91705000600a80010026008c13a83df0696057c0ef84bf06220c8418384db199210d42c1883280031264271801300461a1c4288779079609d411780150696057c069847b06320cac00082af044a0a9c077832301c20e1c2108a59092a261200dc07f019d003606580ad0e99001600d813d007e00941e68027003601740069119027604cc2c790a71e7e497c3f28753000a1e5c0fa85670b6e1844317911c804b00fc28a801b020e1474013805d001a06540128e4d079204ec09990d9214e3cfc9408005006211c408792eb20da166c0ee80928063001401e857107de0eac3a791c723de4cfc21c80ff05020ac40d84025827a006e01f8515032a006c0128dfd0a3a3eb402681491e0e00e41e49281000a016c7c292eb0ca611c401882588073006c012803f1f5a052478385150a3a00341e68faf0fca00140fa84a315310096006803f032a009c08880251c9a41b403f804d0b3600ac01c9121007644640f480930cf62a6201dc025007e0654726807f009a00ac0e080d31e7e0034013811120da017c2cd925f0e9e471c02483c9073e436401d8045000a077403d4045a1b20de4022878d0c0a447c0e382ea804b05240124039a67200ae28a84e302121304469848a804b033c01f84d300fe0094069851f0382032c29b80ad0806129c28b80fc804b013401f81111e4a00940ee81e9000a3d042bc8379261a3d1c3488f48804b0034013803f02223c9402f859b24be1d54974804d0a2a024c2038539056608c47a292c3021201d47a4401b807e0b9c0ca8025003638d4853804d00c64a0a00dc03f05ce06540a98e4d009a018c2ec400d807e0034015801b004b3e440a98fac803700ac01f85150a3a003400d8025004e011c01c88510649011e237813b214d00e61f78973030a277a015c195001a00ac012803f008e018c01c9283214d018e03f806307be12ac909406381a601fc03e88df250e100c28b929924263b2c13986d500a210c2023c195001a00fc045403982a6176200dc195001a00fc024801b079a0f540488039035a47f201cc8b703fe241a00dc01b0032003401f8195009200e4023879d08ae054c0394047800200fc0ca8049079e050444d8bd500de168c9224039803600340ca800505e2006401f81f100e5006e006803f032a00e400d8047008a07c400240458e220112023ce35002e01ca022c3b3079d00e601f83cd0766024200dc02500362dc41308ac88057002472c401b804a099412f8aec801b011401f800d07aa01f445183cd004a006c1a583df09322144076870701822384031401b807e006c28a8109008a00140068025005603040238cfd022211c41c280392239011e012802b008e01e4559803f001a0f54004836b08ce009401580c1079a006c023851502120654024883910fa15f42ff86030d5e005c06585c70ade1984220847104b2035a03cc25d0d7500ae01f800d0036145408488a300f2021401f800d07aa002400d8045000a14540848cfd022211c4167836d06d6083400f853d04b20c1428f8d750055021601f8025001a0f341ea80090036011400285150212228c0ca80492346128413884cd010a33f4088824308e20db41674085807e228c03cc03f00f2083400f812b014211c412c9120808f0114114803f001a01141e688a30afa128424c8025008e081c25b4047807e01441ea8009044a0db436a4045807e00341ea800900fa228c1e68025032a01245ea858507660a442508051093201149268806808b2f541d9829706fe08ac2b18033893e032a00dc03f001a0f5445183cd004a006c00492eb0daa01441d988e100f1006e00d803f001a0f5497588a3079a009428a803310ee0474168851c806700cc26786871d96007c16881bd11c200e44648a68807304f47d94033a346133c8e1401b807e00341ea92eb0cea228c1e68025004e4464836805f03d201e41b3801b223a14bc8d184a104e1006e0f4862f03b50036012803f003600240198045001a4c342cf8573007101161e484670b3244740c980c7015e071c396400d80360f2401f803321b2009c023805f0b360114004802506120c1c14082b30daa1664028911d0e2208d4002800d03ba15c401e8ed48067006c004807f004a00cc00285790a6206ec986922900a21b54012803f05523b2c043851501c2042421084a3070a)))) (q (q (ReplayFast.packedGroup 6 0x2adc293818d00fe400c06580af1a0200b484381dd2089004600580070022064c1aa40118016001c1e180050796134c1e480090002149c04c87a48017001c1e5800900020c8c00880ab0a8a002a003c0090002001c1e08021064600440128001031622a2010c00700fa00848ed8001004e00ac018803d00d100c60158027000220e48d9881e8057009c00383c10969009e003807d0042476c2a5854123ba0f0426983bd001200041898017007620e42938b83019602bc01b81c7005a198409e86951fa5008600383c1000214ac27184a70762009c010802b01663b2c1a080090742131c201807f00fa3b440b88685111a027409391e3106631fc1b58806805713c4010c0070782100c28b800900020c8c010402789c60e8400383c10806145c25380090002009c19180110cda0c240c2818b05ed009e29580070782100c28b84e30002009c3d287a1103e20e45fa809100622382013c4030a2e129c07f84e3074214ac00082050cda00ac20980271ea60edc09e8f0c8057000441c8603055200b4174915e804f104c7ab8f530d2a3d9a003c00900fe001c046852b094e14541e6831b05da14740849041107200ac03182d703c62aca003c02700663b2c343800102560d0400b842b000e001403f807d00820d7429e851f0c2a058431c8ab302ba10840f480fb196247ac7c44041805a1de431c8ab302ba07a47c34033804e005c00483130856001c00280010066010c154802d008a19b4102804108263d82022c02700860aa41a1807f00fa00041ac8515019605dc24f8486808700cc013801700120c4c2158007000a000476b80cb0086083402b86610c0606343594043800219b410280411566104c0fa8f1e808318b41744033804e005c0008be101fe08340194027800e008c11c9029015646cc11c902900ee000425a821d092e0d6402986ba804b08e481480aa8047000447140218022002e0c2818b1355001e0028007220e18c4005802101561514004834f000217b4167841d094643fc1ac86b910aa1b72010c0010d76207c11c8019205205b459d90170342069c0c58ac68017001400391070c620004215800b003e12940168fa5270e3522005c12b02ba3e92003c005001201fc0008023004e001c1898021004a42047e2813b027a04cc86091431eaa0d64123800b135a332407f806b031240f40ee80128017006481491c10015009600483130812009411c801903ee40a41f791c10c0620e402740258812000407585108043001c000812b003e011a003c0050046009c03e800100864e1c095812901b60094204840b1eaa19940228ef9028e450c2a2866121824bb43d087a51822001c010855310dd009600087d7008220e401240459eaa051c18490c08087001401180270086011400c804906121a9a024c001043a1aea022c001043a207a021c0270002151440f87a10fae20e40408409008604cc8408f5503ba0a7481e402780fe002400082450c860c8c0228409210236ac05582730a8a1e840ee81e5207a4304403804b059224e47aa4023800a00240008023113a009c12283230812102c8b08ef90cc23f1423a82ce804f008c68a854100fa074c44e800900fe000401383131d9606f4024804d06da014441c800308be02d2028c54b0a8201fc03e80010bfe00cc3ca404d86b61d7c1b740498002011e33080ca804f01f40e9889d00020b3c32b916108ea3f149c382cd1eaa051c8604023800a000401388990b5a01140118307025607ac154887d107205742108fc68047008c24d82a915ea21f400184df015d008e000812b00460cd40b2844b0d8a2dc2022c009048a0c8c1838409066a4302013c00500fe000400f83610a7a147c0b08279004e091432184090816201c6d6903d1df208ec0558ea90a8a0ca410b87a1130a07c40b390c105263d52013c1d1003e001400082cf008a20e440f82392052000c01392eb241a117a013c00110721aec40f823920522cec1798003218242d42048026808b007c0008005008a010c3d086bb0082112c9c3813b010101161b0853d0a3e074400f80050012000497586d50a6a0c2413e854501e61e92021c001059e010c9c38045103e08e48148b3b05e63e54860810d0cfd0116040813b07e9010e0008071008308e49888644807f019c036403d8a9a003c113403b885a17f201cc36110f100c608892eb1119009e2518b8e804b28b40c58b5480470c1c0008335103e06cc3d082cf029e105a010c0010085007602a86371f6d004e10a80888017180c001400180160644000845500160d9c00986d500a200540ad40138016000422a801507be0d3c009801d03220bec4e280a713a50076000801b0046002c1b3852b002a0072009c00108aa0d3c00585130a56006c0118497002a0f7c3ad819105f6272419989bc8017000422a8851001603041918013019d002e000801b00461154295801510a20f7c005802106261434070838b022e0e1437e8ba500820352010c00b000214ac00d80230d0e214438a83930c4a004c06680b103a60cd41838e410b2a4182009c85100ca2a2a005c0010a56006c011868700160e4c19a8307219d002e00085130a56006c0118687002a21441ef850d01c2108418b80210ef20f2c84581e922c1000600083a110a2002c1af8013018219cc1918c050a060dc4001402181c20082009c0130016) (ReplayFast.packedGroup 4 0x3b4173812d06e2063c07f866d001606744858935123e029446e838311fd002e1e58ed7051e0b6a004c003000f000400a82be800b00042ed400380060c8c1bb8005084e0d141f7837506b60e7c27e802e800b000411e40038ef6000600585450002003400591b3002e17c400184b480030034003800b0472138c01f80050032000400d91c1262246cc4ed80cf0196064c2b7839102023b5c00480d1018a003c93f932110de19c401c8061060e0cd427081571d161af4861400f8006137a006c00b004a0c8c006400b8016033c00483230045002e0038001019e002400783130182468c8d280af003e0aa42958061233e04ac05091af0015003e0008007234a004400787a08023004400380010f4a00a4002803f19ae02341614011800e469406080010f4201843d28029000a0f0c2d383c119ae449488d81e903fe04f48388073241a3ec2005cab300260072003c0cf0022005c00383c90796134c0088001010e002c0048313156e149c03f90030786001428a818d0042167c0848055019602bc330802d0dde3abc82290e9091e3f2a010c021000e0f2c1e4800b002216f42af8001010e134c0048313156e149c0c6807f20060f0c002807d019602bc01680c31d5e41148748083042e00d2010c00707960f2400580110002021c26980090626)) (q (ReplayFast.packedGroup 3 0x234279400d8002000c4a38557127e001c00b88dd067e0b62002c003000200344a380052372098c485400d800224ac2958009000200342088948801b00044a0800f127e003446e8d492372037c1ce890a801f0024226400b80020df4005400d867e0f92004c001069608f400b80088017002c27e80011281002e343812b1f6e000c00089470c7218c431b8fc71fa640b402a40038002000c00385070646002c00782ab01fe0294006866d0759003e001800706460d74096400d80062ef4003400b80b2001a004c00106961dea003c001000e1dea001c001000600541a580090576143415e852506460ddc1af835711d2) (q (ReplayFast.packedGroup 1 0xc003800b062625240028935128e175449f86590bae1f0c37284a9124221a4480400b8002001c0068949068e31540048001000e00344a485250016) (ReplayFast.packedGroup 0 0x4844d0002001c005831312920014001821f1d9609fc46e40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33904 : (runProg 6 (evenMask 217) (s33904,get4 s33904 0) p33904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h60 h63 h64 h70 h76 h80 h84 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4168,(R Z7521 u64 64),(R u1 Z3 1)⟩,⟨(R u24 Z1008 24),Z5236,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6046 u70 70),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2783,Z6774,Z2783,Z2783⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4454,Z7619,(R (R Z188 u76 76) u84 84)⟩,⟨Z1307,(R Z5364 u84 84),Z1307,Z1307⟩,⟨Z2224,Z6210,Z2224,Z2224⟩,⟨Z3045,(R (R Z6970 u64 64) u70 70),Z3045,Z3045⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),Z7777,(R Z509 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5552,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2364 109),Z6438,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3390,(R Z7169 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z774 u80 80),Z5097,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5810 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6616 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z7318,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4232,(R Z7539 u104 104),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z5267 u63 63) u127 127),Z1128,Z1128⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6082 u70 70),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6810 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z316,Z4600,Z7699,Z316⟩,⟨Z1349,(R Z5398 u84 84),Z1349,Z1349⟩,⟨(R u12 Z2249 12),(R Z6262 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3072 60),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z556,(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z7801 u104 104),Z556⟩,⟨(R u93 Z1492 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,Z6516,Z2467,Z2467⟩,⟨Z3506,(R Z7214 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5140 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,(R (R Z5846 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3816,(R Z7362 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4294 u84 84),Z7555,(R u65 Z64 65)⟩,⟨Z1191,(R (R Z5302 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2152,Z6126,Z2152,Z2152⟩,⟨Z2877,Z6837,Z2877,Z2877⟩⟩,⟨⟨(R Z351 u103 103),Z4704,Z7719,(R Z351 u103 103)⟩,⟨Z1388,(R (R Z5442 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R Z6369 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3196,Z7066,Z3196,Z3196⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4893 u8 8) u63 63) u127 127),(R (R Z7817 u64 64) u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1527 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6550,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R Z7266 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z936,Z5174,Z936,Z936⟩,⟨(R u100 Z1853 100),Z5962,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2682 49),Z6681,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3875,Z7381,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4346,Z7586,(R u65 Z115 65)⟩,⟨(R u24 Z1214 24),(R Z5331 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2184,Z6162,Z2184,Z2184⟩,⟨Z2979,(R Z6873 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z460 12),(R Z4770 u8 8),Z7749,(R u12 Z460 12)⟩,⟨Z1411,(R (R Z5493 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7103,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5072 u63 63) u127 127),Z7838,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3691,Z7287,Z3691,Z3691⟩⟩,⟨⟨Z992,(R Z5203 u84 84),Z992,Z992⟩,⟨(R Z1920 u103 103),Z6006,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,(R Z6725 u70 70),Z2763,Z2763⟩,⟨Z4124,Z7494,Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4182,Z7525,(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1983,(R Z6058 u70 70),Z1983,Z1983⟩,⟨Z2787,(R Z6778 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4510 u63 63) u127 127),Z7625,(R u65 Z233 65)⟩,⟨Z1328,(R Z5371 u84 84),Z1328,Z1328⟩,⟨Z2235,Z6218,Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R Z6987 u70 70),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4811 u8 8),Z7785,(R u12 Z518 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5559 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2384 45),(R Z6446 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3460,Z7181,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z781 16),Z5104,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1712,(R Z5819 u103 103),Z1712,Z1712⟩,⟨Z2575,(R Z6624 u104 104),Z2575,Z2575⟩,⟨Z3763,Z7330,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4252 u63 63) u127 127),(R Z7543 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5284 u63 63) u127 127),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u45 Z2084 45),(R Z6090 u70 70),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,Z6814,Z2843,Z2843⟩⟩,⟨⟨(R Z323 u8 8),Z4616,(R Z7706 u104 104),(R Z323 u8 8)⟩,⟨Z1355,(R Z5404 u84 84),Z1355,Z1355⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6278,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7023 u70 70),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4855 u8 8),(R Z7805 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z5603,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),Z6524,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3550,Z7224,Z3550,Z3550⟩⟩,⟨⟨Z900,Z5144,Z900,Z900⟩,⟨(R Z1786 u36 36),Z5853,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3824,Z7368,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4308 u84 84),Z7562,(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),(R (R Z5309 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,Z6136,Z2159,Z2159⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6848 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R (R Z4732 u63 63) u127 127),Z7724,(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1392,(R (R Z5463 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u109 Z2318 109),Z6374,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7085,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R (R Z4903 u8 8) u63 63) u127 127),Z7823,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6558,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7270 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z959,Z5181,Z959,Z959⟩,⟨(R u100 Z1860 100),Z5978,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2719 113),Z6690,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3881,(R Z7387 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4354,(R Z7596 u64 64),(R u65 Z125 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2188,Z6178,Z2188,Z2188⟩,⟨(R Z2993 u124 124),(R Z6880 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4779 u8 8),Z7759,(R u12 Z475 12)⟩,⟨(R u60 Z1417 60),Z5501,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,Z7124,Z3337,Z3337⟩⟩,⟨⟨Z696,(R Z5076 u84 84),(R Z7842 u64 64),Z696⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5743,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,(R Z7291 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u24 Z996 24),Z5209,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1935,Z6014,Z1935,Z1935⟩,⟨Z2771,Z6742,Z2771,Z2771⟩,⟨Z4132,Z7498,Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4190 u84 84),(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1998,(R Z6066 u70 70),Z1998,Z1998⟩,⟨(R Z2811 u63 63),Z6799,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z256,Z4528,(R Z7632 u64 64),Z256⟩,⟨Z1335,(R Z5385 u84 84),Z1335,Z1335⟩,⟨Z2239,(R Z6230 u64 64),Z2239,Z2239⟩,⟨(R u60 Z3055 60),(R Z6995 u70 70),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z524,(R (R Z4818 u8 8) u103 103),(R Z7790 u64 64),Z524⟩,⟨(R u93 Z1484 93),Z5567,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),Z6498,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3489,(R Z7187 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z5114 u63 63) u127 127),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R Z1736 u36 36),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2579 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3793,(R Z7345 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4262 u84 84),Z7547,(R u1 Z38 1)⟩,⟨Z1148,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R (R Z6098 u64 64) u70 70),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2850 24),Z6829,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z331,(R Z4644 u103 103),(R Z7710 u104 104),Z331⟩,⟨Z1359,(R Z5413 u84 84),Z1359,Z1359⟩,⟨(R u100 Z2273 100),Z6288,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7028 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,(R Z4872 u8 8),(R Z7809 u104 104),Z564⟩,⟨Z1500,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,Z7242,Z3570,Z3570⟩⟩,⟨⟨Z908,Z5161,Z908,Z908⟩,⟨(R u100 Z1799 100),Z5864,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2626,Z6666,Z2626,Z2626⟩,⟨Z3860,(R Z7372 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,Z7578,(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R Z5316 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,Z6146,Z2166,Z2166⟩,⟨(R u113 Z2933 113),(R Z6858 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4754 u8 8),Z7730,(R u1 Z408 1)⟩,⟨Z1396,Z5477,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6384,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3310,Z7089,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z5061,Z7830,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1535 93),Z5723,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z6566 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3645,Z7274,Z3645,Z3645⟩⟩,⟨⟨Z980,(R (R Z5189 u63 63) u127 127),Z980,Z980⟩,⟨(R (R u100 Z1867 100) u104 104),Z5990,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2734,(R Z6698 u64 64),Z2734,Z2734⟩,⟨(R Z3992 u8 8),(R Z7391 u64 64),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4368 u63 63) u127 127),(R Z7607 u104 104),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R Z5345 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z6192,Z2199,Z2199⟩,⟨Z2997,(R Z6948 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z495,(R (R Z4786 u8 8) u84 84),(R Z7769 u104 104),Z495⟩,⟨(R u60 Z1426 60),Z5516,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2356 109),Z6422,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,(R (R Z7151 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z5081 u84 84),(R Z7847 u64 64),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5749 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),(R Z6602 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,Z7310,Z3722,Z3722⟩⟩,⟨⟨(R u24 Z1000 24),Z5216,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1942,Z6022,Z1942,Z1942⟩,⟨Z2775,Z6757,Z2775,Z2775⟩,⟨Z4140,Z7513,Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4212,Z7535,(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),Z5262,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2033,(R Z6074 u70 70),Z2033,Z2033⟩,⟨(R (R Z2834 u103 103) u127 127),Z6803,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4590 u103 103),Z7694,(R Z270 u8 8)⟩,⟨Z1345,(R (R Z5391 u84 84) u103 103),Z1345,Z1345⟩,⟨Z2243,Z6250,Z2243,Z2243⟩,⟨(R u60 Z3062 60),(R (R Z7008 u64 64) u70 70),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z550,(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z7797 u104 104),Z550⟩,⟨(R u93 Z1488 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6508,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3498,(R Z7207 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5125,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1751 100),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2590 49),Z6636,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3800,Z7349,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4284 u84 84) u103 103),(R Z7551 u64 64),(R u1 Z43 1)⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R u24 Z2859 24),Z6833,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z347,Z4668,Z7714,Z347⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z6358,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3181 u64 64),(R (R Z7033 u64 64) u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z4879 u8 8) u103 103),(R Z7813 u104 104),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1507 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),Z6542,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3579,(R Z7256 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R Z931 u84 84),(R Z5168 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1846 100),(R Z5954 u70 70),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2660 100),Z6674,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3866,(R (R Z7376 u64 64) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4338 u103 103),Z7582,(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),(R Z5323 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨(R u60 Z2958 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4761 u8 8),(R Z7741 u104 104),(R u65 Z446 65)⟩,⟨Z1407,(R Z5483 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3314 u127 127),Z7093,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5067,Z7834,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z5732,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6576,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,Z7281,Z3680,Z3680⟩⟩,⟨⟨(R Z986 u84 84),(R Z5197 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1873 45),(R Z5998 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,(R Z6710 u64 64),Z2750,Z2750⟩,⟨(R Z4042 u8 8),Z7490,(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4418 u63 63) u127 127),(R (R Z7611 u64 64) u104 104),(R u12 Z149 12)⟩,⟨(R u93 Z1292 93),(R Z5352 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨(R u60 Z3007 60),(R Z6956 u70 70),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z505,(R (R Z4793 u8 8) u84 84),(R Z7773 u104 104),Z505⟩,⟨(R u60 Z1431 60),Z5527,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2360 109),Z6430,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,Z7159,Z3375,Z3375⟩⟩,⟨⟨Z767,(R Z5086 u84 84),Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),Z5797,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6608 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3738,Z7314,Z3738,Z3738⟩⟩,⟨⟨Z1004,(R (R Z5221 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1967,(R Z6030 u70 70),Z1967,Z1967⟩,⟨Z2779,Z6768,Z2779,Z2779⟩,⟨(R Z4158 u103 103),Z7517,(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4170,Z7522,(R u1 Z4 1)⟩,⟨Z1009,Z5240,Z1009,Z1009⟩,⟨(R Z1975 u70 70),(R Z6048 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2784,Z6775,Z2784,Z2784⟩⟩,⟨⟨Z194,Z4462,Z7620,Z194⟩,⟨Z1321,(R Z5366 u84 84),Z1321,Z1321⟩,⟨Z2225,Z6212,Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6982 u70 70),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z510,(R Z4804 u8 8),Z7778,Z510⟩,⟨(R (R Z1462 u76 76) u124 124),Z5553,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),Z6440,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3433,(R Z7172 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z776,Z5098,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5813 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6618 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3760,(R Z7319 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4236,(R Z7540 u104 104),(R u65 Z30 65)⟩,⟨Z1139,Z5280,Z1139,Z1139⟩,⟨(R Z2054 u8 8),(R Z6084 u70 70),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6811,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z320,Z4604,Z7700,Z320⟩,⟨Z1350,(R Z5399 u84 84),Z1350,Z1350⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6270,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7017 u70 70),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R Z7802 u64 64) u104 104),Z557⟩,⟨(R u93 Z1493 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,Z6518,Z2473,Z2473⟩,⟨Z3545,Z7216,Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5141,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5848,Z1763,Z1763⟩,⟨(R u113 Z2605 113),(R Z6650 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3817,Z7363,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4296 u84 84),(R Z7556 u64 64),(R u65 Z65 65)⟩,⟨Z1192,Z5303,Z1192,Z1192⟩,⟨Z2154,Z6128,Z2154,Z2154⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6840 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4708 u63 63) u127 127),Z7720,(R Z352 u103 103)⟩,⟨Z1389,(R (R Z5453 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2315 109),(R Z6370 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3204,(R Z7067 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4897 u8 8) u63 63) u127 127),Z7819,(R u12 Z575 12)⟩,⟨(R u93 Z1528 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R Z7267 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z941,Z5176,Z941,Z941⟩,⟨(R u100 Z1854 100),Z5966,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3876,Z7383,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4348,(R Z7587 u64 64),(R u65 Z116 65)⟩,⟨(R u24 Z1216 24),(R (R Z5332 u84 84) u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2185,Z6164,Z2185,Z2185⟩,⟨Z2982,Z6874,Z2982,Z2982⟩⟩,⟨⟨Z466,(R Z4772 u8 8),Z7752,Z466⟩,⟨Z1412,Z5495,Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z6408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,(R Z7106 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5073 u84 84),(R Z7839 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z5738,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6586,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3696,Z7288,Z3696,Z3696⟩⟩,⟨⟨Z993,(R Z5204 u84 84),Z993,Z993⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2764,Z6735,Z2764,Z2764⟩,⟨(R Z4126 u84 84),Z7495,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4184,Z7527,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z5247,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,(R Z6060 u70 70),Z1984,Z1984⟩,⟨Z2797,Z6793,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4512 u63 63) u127 127),Z7628,(R u65 Z239 65)⟩,⟨Z1329,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1329,Z1329⟩,⟨Z2236,Z6220,Z2236,Z2236⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6989 u70 70),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z7786 u64 64),(R u12 Z519 12)⟩,⟨(R u29 Z1471 29),(R Z5560 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,Z7183,Z3463,Z3463⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5106,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R Z1733 u36 36),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2576 49),(R (R Z6625 u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3765,(R Z7331 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,(R Z4254 u84 84),(R Z7544 u104 104),Z35⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5286 u103 103),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2110 109),(R Z6092 u70 70),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2844 24),Z6815,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4620 u63 63) u127 127),(R Z7707 u104 104),(R Z325 u8 8)⟩,⟨Z1356,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1356,Z1356⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6280,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7025 u70 70),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7806 u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5606,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6528,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3551,Z7225,Z3551,Z3551⟩⟩,⟨⟨Z904,(R (R Z5147 u63 63) u127 127),Z904,Z904⟩,⟨(R Z1787 u36 36),(R (R Z5856 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2615 113),Z6658,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3830,(R Z7369 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7564,Z88⟩,⟨(R Z1196 u88 88),(R (R Z5312 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2160,(R Z6138 u104 104),Z2160,Z2160⟩,⟨Z2893,Z6849,Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R Z403 u70 70) u80 80) u88 88) u104 104),(R Z4751 u8 8),Z7725,(R (R (R (R Z403 u70 70) u80 80) u88 88) u104 104)⟩,⟨Z1393,(R Z5473 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2319 109),Z6378,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3304,Z7086,Z3304,Z3304⟩⟩,⟨⟨(R u12 Z579 12),(R Z5057 u84 84),Z7825,(R u12 Z579 12)⟩,⟨(R u93 Z1532 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R (R Z7271 u64 64) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z960,(R (R Z5182 u63 63) u127 127),Z960,Z960⟩,⟨(R u100 Z1864 100),Z5980,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2720 113),Z6692,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z3910 u84 84),Z7388,(R Z3910 u84 84),(R Z3910 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R Z7597 u104 104),(R u65 Z126 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5340 u84 84),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R (R Z6916 u64 64) u70 70),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z478,(R (R (R Z4783 u8 8) u63 63) u127 127),Z7760,Z478⟩,⟨(R u60 Z1420 60),(R (R Z5502 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),Z6416,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z7127 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z5077 u84 84),Z7844,(R (R Z718 u70 70) u80 80)⟩,⟨Z1639,Z5745,Z1639,Z1639⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,(R Z7292 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z997,Z5211,Z997,Z997⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨Z2772,Z6748,Z2772,Z2772⟩,⟨Z4134,Z7499,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4192 u84 84),(R Z7531 u104 104),(R u65 Z21 65)⟩,⟨Z1091,Z5259,Z1091,Z1091⟩,⟨Z2001,(R Z6068 u70 70),Z2001,Z2001⟩,⟨(R Z2812 u63 63),Z6800,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z267,Z4536,(R Z7689 u104 104),Z267⟩,⟨Z1336,(R Z5386 u84 84),Z1336,Z1336⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨(R u60 Z3056 60),(R Z6999 u70 70),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z525,(R Z4819 u8 8),Z7792,Z525⟩,⟨(R u93 Z1485 93),Z5568,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6500,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z7202,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5116,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1737,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6630,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3794,Z7346,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4265 u84 84),Z7548,(R u1 Z39 1)⟩,⟨(R u24 Z1154 24),Z5292,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2122 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z6830,Z2852,Z2852⟩⟩,⟨⟨Z332,(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R Z7711 u64 64) u104 104),Z332⟩,⟨Z1360,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨(R u100 Z2279 100),(R Z6292 u64 64),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3158,(R Z7029 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4874 u8 8),(R Z7810 u104 104),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1504 29),Z5633,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z6536,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3572,Z7245,Z3572,Z3572⟩⟩,⟨⟨Z926,Z5163,Z926,Z926⟩,⟨(R u100 Z1800 100),(R (R Z5865 u63 63) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2628,Z6668,Z2628,Z2628⟩,⟨Z3861,(R Z7373 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4333,Z7579,(R u1 Z92 1)⟩,⟨(R u24 Z1202 24),(R Z5318 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2174,Z6148,Z2174,Z2174⟩,⟨Z2942,(R Z6859 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R Z4755 u8 8),(R Z7731 u64 64),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5480 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7090,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5062,(R Z7831 u64 64),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1536 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R Z6568 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,Z7275,Z3649,Z3649⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5192 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1868 100),Z5992,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2742,(R Z6700 u64 64),Z2742,Z2742⟩,⟨(R Z3998 u8 8),Z7393,(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4386,(R Z7608 u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z5347 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,Z6194,Z2205,Z2205⟩,⟨(R Z2998 u124 124),(R Z6950 u70 70),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,(R (R Z4788 u8 8) u84 84),(R Z7770 u104 104),Z502⟩,⟨(R u12 Z1427 12),(R (R Z5520 u63 63) u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2357 109),Z6424,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,Z7152,Z3357,Z3357⟩⟩,⟨⟨Z724,(R Z5082 u84 84),(R Z7848 u64 64),Z724⟩,⟨(R Z1655 u80 80),(R (R Z5752 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6603 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z7311,Z3733,Z3733⟩⟩,⟨⟨(R u24 Z1001 24),Z5217,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨Z2776,Z6761,Z2776,Z2776⟩,⟨Z4144,(R Z7514 u104 104),Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4220,Z7536,(R u65 Z25 65)⟩,⟨(R u24 Z1109 24),Z5263,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2038,(R Z6076 u70 70),Z2038,Z2038⟩,⟨(R Z2835 u127 127),Z6804,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4592 u103 103),(R Z7696 u64 64),(R Z271 u8 8)⟩,⟨Z1346,(R (R Z5392 u84 84) u103 103),Z1346,Z1346⟩,⟨(R u60 Z2245 60),Z6254,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3066 60),(R (R Z7009 u70 70) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z551,(R Z4827 u8 8),(R Z7798 u104 104),Z551⟩,⟨(R u93 Z1489 93),Z5577,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6510,Z2435,Z2435⟩,⟨Z3500,Z7208,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5126 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1752 100),Z5839,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2591 49),Z6638,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3810,Z7351,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u84 84),Z7552,(R u1 Z44 1)⟩,⟨Z1186,(R (R Z5297 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2145,Z6116,Z2145,Z2145⟩,⟨Z2867,Z6834,Z2867,Z2867⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4672 u63 63) u127 127),Z7715,(R Z348 u103 103)⟩,⟨Z1383,(R (R Z5430 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z6362,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3182 u64 64),(R (R Z7035 u64 64) u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R (R Z7814 u64 64) u104 104),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6544,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3593,(R Z7257 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1847 100),(R Z5956 u70 70),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2666 100),Z6676,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3868,Z7377,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4340 u103 103),Z7583,(R u1 Z102 1)⟩,⟨(R u24 Z1208 24),(R Z5325 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2178,Z6156,Z2178,Z2178⟩,⟨(R u60 Z2959 60),Z6865,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4763 u8 8),(R Z7742 u104 104),(R u65 Z447 65)⟩,⟨Z1408,(R Z5484 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R Z7094 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5068,Z7835,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),Z5733,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R Z7282 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z988,(R Z5199 u84 84),Z988,Z988⟩,⟨(R u109 Z1905 109),(R Z6000 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6712 u64 64),Z2754,Z2754⟩,⟨(R Z4044 u8 8),Z7491,(R Z4044 u8 8),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4442,Z7612,(R (R Z164 u8 8) u36 36)⟩,⟨(R u93 Z1293 93),(R Z5357 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,(R Z6202 u104 104),Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R (R Z6958 u64 64) u70 70),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4794 u8 8) u84 84),(R Z7774 u104 104),(R Z506 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5531 u63 63) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2361 109),Z6432,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,(R Z7162 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨(R u113 Z2553 113),(R Z6610 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,Z7315,Z3739,Z3739⟩⟩,⟨⟨Z1005,Z5224,Z1005,Z1005⟩,⟨(R Z1971 u104 104),(R Z6034 u70 70),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2780,Z6770,Z2780,Z2780⟩,⟨(R Z4160 u103 103),Z7518,(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4172,(R Z7523 u104 104),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),Z5242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6050 u70 70),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2785,Z6776,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4466 u63 63) u127 127),(R Z7622 u64 64),(R u1 Z195 1)⟩,⟨Z1322,(R Z5368 u84 84),Z1322,Z1322⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6984 u70 70) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4805 u8 8) u103 103),Z7782,(R Z511 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5555,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2381,Z6442,Z2381,Z2381⟩,⟨Z3434,Z7177,Z3434,Z3434⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z5101 u63 63) u127 127),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5816 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6620 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3761,(R Z7324 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R Z7541 u104 104),(R u65 Z31 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5281,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6086 u70 70),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2840,Z6812,Z2840,Z2840⟩⟩,⟨⟨(R Z321 u8 8),Z4605,Z7703,(R Z321 u8 8)⟩,⟨Z1353,(R Z5401 u84 84),Z1353,Z1353⟩,⟨(R u60 Z2254 60),Z6272,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7020 u70 70),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z558,(R Z4852 u8 8),(R Z7803 u104 104),Z558⟩,⟨(R u93 Z1494 93),Z5587,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u104 104),Z6520,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3546,(R Z7219 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z883,Z5142,Z883,Z883⟩,⟨Z1765,(R (R Z5849 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6652 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3818,Z7364,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4300 u84 84),Z7557,(R u65 Z69 65)⟩,⟨Z1193,(R (R Z5306 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u104 104),Z6844,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4714,Z7721,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1390,Z5455,Z1390,Z1390⟩,⟨(R u109 Z2316 109),(R Z6371 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7082,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4899 u8 8),Z7820,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1529 93),(R Z5681 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R Z7268 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z957,(R (R Z5177 u63 63) u127 127),Z957,Z957⟩,⟨(R u100 Z1858 100),Z5974,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2713 113),Z6683,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3877,Z7384,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4350,(R Z7589 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z1219 24),(R Z5335 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2186,(R Z6168 u64 64),Z2186,Z2186⟩,⟨Z2990,Z6876,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z471 12),(R Z4773 u8 8),Z7754,(R u12 Z471 12)⟩,⟨Z1413,(R (R Z5498 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,(R Z7120 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z671,(R Z5074 u84 84),Z7840,Z671⟩,⟨(R u93 Z1593 93),Z5739,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,(R Z7289 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u24 Z994 24),(R Z5206 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1930,Z6010,Z1930,Z1930⟩,⟨Z2768,Z6737,Z2768,Z2768⟩,⟨(R Z4128 u84 84),Z7496,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4186 u63 63) u127 127),Z7528,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z5250 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,(R Z6062 u70 70),Z1987,Z1987⟩,⟨Z2803,Z6795,Z2803,Z2803⟩⟩,⟨⟨(R Z244 u70 70),Z4520,(R Z7629 u64 64),(R Z244 u70 70)⟩,⟨Z1330,(R (R Z5382 u84 84) u103 103),Z1330,Z1330⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R Z3051 u127 127),(R (R Z6991 u64 64) u70 70),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4813 u8 8),Z7788,(R u12 Z521 12)⟩,⟨(R u29 Z1473 29),(R Z5562 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z6494,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3464,Z7185,Z3464,Z3464⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5108,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R Z1734 u36 36),(R Z5823 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2577 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3767,Z7343,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u84 84),(R (R Z7545 u64 64) u104 104),(R u1 Z36 1)⟩,⟨(R Z1146 u70 70),(R Z5288 u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2115 109),(R Z6094 u70 70),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,Z6816,Z2846,Z2846⟩⟩,⟨⟨Z328,(R Z4624 u103 103),(R Z7708 u104 104),Z328⟩,⟨Z1357,(R Z5408 u84 84),Z1357,Z1357⟩,⟨Z2269,Z6282,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7026 u64 64) u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4868 u8 8) u103 103),(R (R Z7807 u64 64) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6530 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3564,(R Z7240 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z906,(R Z5157 u103 103),Z906,Z906⟩,⟨(R Z1788 u36 36),(R (R Z5859 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3854,(R Z7370 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z7565 u64 64),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),(R Z5313 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2162,Z6142,Z2162,Z2162⟩,⟨(R u49 Z2895 49),(R Z6856 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4752 u8 8) u84 84),Z7727,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5474,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6380,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3305,(R Z7087 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u12 Z580 12),Z5058,Z7828,(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,Z7272,Z3642,Z3642⟩⟩,⟨⟨Z962,(R (R Z5186 u63 63) u127 127),Z962,Z962⟩,⟨(R (R u100 Z1865 100) u104 104),Z5986,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2726 113),Z6694,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨(R Z3980 u8 8),Z7389,(R Z3980 u8 8),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4362,(R Z7605 u104 104),(R u65 Z127 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5341 u84 84),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,⟨(R Z2995 u124 124),(R Z6921 u70 70),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z491,(R (R Z4784 u8 8) u84 84),Z7761,Z491⟩,⟨(R u60 Z1422 60),(R (R Z5505 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2338 45),(R Z6418 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R Z7136 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z5079 u84 84),(R Z7845 u64 64),(R (R Z719 u70 70) u80 80)⟩,⟨Z1645,(R (R Z5746 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3718,Z7307,Z3718,Z3718⟩⟩,⟨⟨Z998,Z5213,Z998,Z998⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨Z2773,Z6753,Z2773,Z2773⟩,⟨Z4136,(R Z7500 u64 64),Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4194,Z7532,(R u65 Z22 65)⟩,⟨Z1095,(R Z5260 u103 103),Z1095,Z1095⟩,⟨Z2003,(R (R Z6070 u70 70) u104 104),Z2003,Z2003⟩,⟨Z2817,Z6801,Z2817,Z2817⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4550 u63 63) u127 127),Z7690,(R Z268 u8 8)⟩,⟨Z1337,(R Z5388 u84 84),Z1337,Z1337⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R u60 Z3060 60),(R (R Z7000 u64 64) u70 70),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z528,(R Z4820 u8 8),(R Z7795 u64 64),Z528⟩,⟨(R u93 Z1486 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z6502 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,Z7204,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z793 16),Z5120,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u100 Z1749 100),(R Z5833 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2588 49),Z6632,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3795,Z7347,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4278 u84 84),Z7549,(R u1 Z41 1)⟩,⟨(R u24 Z1155 24),Z5293,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2128 109),Z6102,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2853 24),(R Z6831 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z334,Z4656,Z7712,Z334⟩,⟨Z1368,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1368,Z1368⟩,⟨(R (R Z2291 u76 76) u124 124),Z6350,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3179 u64 64),(R (R Z7030 u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4875 u8 8) u63 63) u127 127),(R (R Z7811 u64 64) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),(R Z6538 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3575,Z7246,Z3575,Z3575⟩⟩,⟨⟨Z927,(R (R Z5164 u63 63) u127 127),Z927,Z927⟩,⟨(R u100 Z1801 100),(R (R Z5868 u63 63) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u60 Z2646 60),(R Z6670 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3863,(R Z7374 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R Z7580 u104 104),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),(R (R Z5319 u84 84) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2175,Z6150,Z2175,Z2175⟩,⟨Z2946,(R Z6860 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R Z4757 u8 8),(R Z7733 u104 104),(R u65 Z440 65)⟩,⟨Z1403,(R Z5481 u103 103),Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z6388,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7091,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z585 12),Z5064,(R Z7832 u64 64),(R u12 Z585 12)⟩,⟨(R u29 Z1564 29),(R Z5728 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6570 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3651,Z7279,Z3651,Z3651⟩⟩,⟨⟨(R Z984 u84 84),(R Z5193 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5994,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2748,Z6704,Z2748,Z2748⟩,⟨(R Z4016 u8 8),(R Z7394 u64 64),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨Z139,Z4388,(R Z7609 u104 104),Z139⟩,⟨(R u93 Z1286 93),(R Z5350 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z6196,Z2209,Z2209⟩,⟨Z2999,(R (R Z6951 u70 70) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z503,(R (R Z4790 u8 8) u84 84),(R Z7771 u104 104),Z503⟩,⟨(R u60 Z1428 60),(R Z5524 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2358 109),Z6426,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3359,Z7154,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z729 16),(R Z5083 u84 84),(R Z7850 u64 64),(R u16 Z729 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5792 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6604 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,(R Z7312 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u24 Z1002 24),Z5218,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1948,(R Z6026 u64 64),Z1948,Z1948⟩,⟨Z2777,Z6762,Z2777,Z2777⟩,⟨Z4148,Z7515,Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4224 u103 103),Z7537,(R u65 Z26 65)⟩,⟨(R u24 Z1111 24),Z5264,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2044,(R Z6078 u70 70),Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R Z6805 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z273 u8 8),Z4593,(R Z7697 u104 104),(R Z273 u8 8)⟩,⟨Z1347,(R (R Z5393 u84 84) u103 103),Z1347,Z1347⟩,⟨(R u12 Z2246 12),Z6258,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3067 60),(R (R Z7010 u70 70) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z554,(R Z4831 u8 8),(R Z7799 u104 104),Z554⟩,⟨(R u93 Z1490 93),Z5579,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u16 Z2453 16),Z6512,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3501,Z7209,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5137 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1753 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2602 113),Z6640,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3811,(R Z7354 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4290 u84 84),Z7553,(R u1 Z45 1)⟩,⟨Z1187,Z5299,Z1187,Z1187⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,⟨Z2868,Z6835,Z2868,Z2868⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4692 u63 63) u127 127),Z7716,(R Z349 u103 103)⟩,⟨Z1384,Z5436,Z1384,Z1384⟩,⟨(R u45 Z2312 45),Z6366,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z7039,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4887 u8 8),(R Z7815 u104 104),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),Z6546,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3595,(R Z7264 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z933 u84 84),Z5172,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1848 100),Z5958,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6678,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3873,Z7378,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4342,Z7584,(R u1 Z103 1)⟩,⟨(R u24 Z1210 24),(R Z5328 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2182,Z6158,Z2182,Z2182⟩,⟨(R u60 Z2962 60),Z6867,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z455,(R (R (R Z4767 u8 8) u63 63) u127 127),(R Z7746 u104 104),Z455⟩,⟨Z1409,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1409,Z1409⟩,⟨Z2329,(R Z6398 u64 64),Z2329,Z2329⟩,⟨Z3318,(R Z7099 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5069,(R Z7836 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z5734,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3689,Z7285,Z3689,Z3689⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5200 u84 84) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1906 109),Z6002,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z6718 u70 70),Z2757,Z2757⟩,⟨(R (R (R Z4046 u8 8) u63 63) u127 127),Z7492,(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R (R Z4046 u8 8) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4446,Z7615,(R u100 Z174 100)⟩,⟨(R u93 Z1299 93),(R Z5358 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2222,(R Z6204 u104 104),Z2222,Z2222⟩,⟨Z3015,(R Z6965 u70 70),Z3015,Z3015⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4795 u8 8) u84 84),(R (R Z7775 u64 64) u104 104),(R Z507 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5537,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2362 109),Z6434,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3385,Z7164,Z3385,Z3385⟩⟩,⟨⟨(R Z772 u80 80),Z5093,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5801 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6612 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,Z7316,Z3756,Z3756⟩⟩,⟨⟨(R u24 Z1006 24),(R Z5227 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6036 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2781,(R Z6771 u104 104),Z2781,Z2781⟩,⟨Z4162,Z7519,Z4162,Z4162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4174,Z7524,(R u1 Z7 1)⟩,⟨(R u93 Z1070 93),Z5245,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1978,(R Z6052 u70 70),Z1978,Z1978⟩,⟨Z2786,Z6777,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4468 u63 63) u127 127),Z7623,(R u65 Z232 65)⟩,⟨Z1327,(R Z5369 u84 84),Z1327,Z1327⟩,⟨Z2231,Z6216,Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6985 u70 70),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R Z4809 u8 8),Z7783,Z512⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5558 u63 63) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z6444,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,(R Z7180 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z780 16),Z5102,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5817 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z6622 u104 104),Z2574,Z2574⟩,⟨Z3762,Z7328,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4250 u63 63) u127 127),(R Z7542 u104 104),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z5283,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6088 u70 70),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2841,Z6813,Z2841,Z2841⟩⟩,⟨⟨(R Z322 u8 8),Z4608,(R Z7705 u104 104),(R Z322 u8 8)⟩,⟨Z1354,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1354,Z1354⟩,⟨(R u12 Z2255 12),Z6274,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7022 u70 70),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4854 u8 8),(R Z7804 u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z5601,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6522,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3547,Z7220,Z3547,Z3547⟩⟩,⟨⟨Z894,Z5143,Z894,Z894⟩,⟨Z1782,(R (R Z5852 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z6654,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3821,Z7365,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4306 u84 84),Z7559,(R u65 Z70 65)⟩,⟨Z1194,Z5308,Z1194,Z1194⟩,⟨Z2157,Z6134,Z2157,Z2157⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6847 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R (R Z4730 u63 63) u127 127),(R Z7722 u64 64),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1391,Z5460,Z1391,Z1391⟩,⟨(R u109 Z2317 109),(R Z6372 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7084,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R (R Z4900 u8 8) u63 63) u127 127),Z7821,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1530 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7269 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z958,Z5179,Z958,Z958⟩,⟨(R u100 Z1859 100),Z5976,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2714 113),Z6684,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3878,Z7386,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4352,Z7591,(R u65 Z118 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5338 u84 84),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨Z2991,Z6879,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4776 u8 8) u103 103),(R Z7758 u64 64),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z5499,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,Z7123,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z682 16),(R Z5075 u84 84),(R Z7841 u64 64),(R u16 Z682 16)⟩,⟨Z1606,(R (R Z5742 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6590,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3710,Z7290,Z3710,Z3710⟩⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨Z2770,(R Z6740 u104 104),Z2770,Z2770⟩,⟨Z4130,Z7497,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4188 u63 63) u127 127),Z7529,(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z5254,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,(R Z6064 u70 70),Z1996,Z1996⟩,⟨Z2810,(R Z6798 u104 104),Z2810,Z2810⟩⟩,⟨⟨Z255,(R Z4524 u103 103),(R Z7631 u64 64),Z255⟩,⟨Z1333,(R Z5383 u84 84),Z1333,Z1333⟩,⟨Z2238,Z6228,Z2238,Z2238⟩,⟨(R u60 Z3054 60),(R Z6994 u70 70),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4815 u8 8),Z7789,(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,Z7186,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z787 16),Z5110,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1735 u36 36),(R Z5824 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2578 49),(R (R Z6627 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3773,Z7344,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4258 u84 84),Z7546,(R u1 Z37 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5290 u103 103),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z2116 109),(R Z6096 u70 70),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2847 24),(R Z6817 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z329,(R Z4636 u103 103),(R Z7709 u104 104),Z329⟩,⟨Z1358,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1358,Z1358⟩,⟨(R u100 Z2270 100),Z6284,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7027 u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4869 u8 8),(R Z7808 u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6532 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3566,Z7241,Z3566,Z3566⟩⟩,⟨⟨Z907,Z5158,Z907,Z907⟩,⟨(R Z1789 u36 36),(R (R Z5862 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2617 113),Z6664,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3859,(R Z7371 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R Z7566 u64 64),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R Z5314 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,Z6144,Z2165,Z2165⟩,⟨(R u113 Z2921 113),(R Z6857 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R (R Z405 u70 70) u80 80) u88 88) u104 104),(R Z4753 u8 8),Z7728,(R (R (R (R Z405 u70 70) u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5475,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3306,Z7088,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5060,(R Z7829 u64 64),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1534 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,Z7273,Z3644,Z3644⟩⟩,⟨⟨Z979,Z5188,Z979,Z979⟩,⟨(R (R u100 Z1866 100) u104 104),Z5988,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2731,Z6696,Z2731,Z2731⟩,⟨(R Z3991 u8 8),Z7390,(R Z3991 u8 8),(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4366 u63 63) u127 127),(R Z7606 u104 104),(R u65 Z128 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5343 u84 84),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R (R Z6931 u64 64) u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z492,(R (R Z4785 u8 8) u84 84),(R Z7762 u64 64),Z492⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5508 u63 63) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2339 45),(R Z6420 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,Z7138,Z3352,Z3352⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5080 u84 84) u103 103),Z7846,(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5748,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z6601 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3719,Z7309,Z3719,Z3719⟩⟩,⟨⟨Z999,(R Z5214 u103 103),Z999,Z999⟩,⟨Z1940,Z6020,Z1940,Z1940⟩,⟨Z2774,(R Z6756 u104 104),Z2774,Z2774⟩,⟨Z4138,Z7512,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4196,Z7533,(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z5261,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2032,(R (R Z6072 u70 70) u104 104),Z2032,Z2032⟩,⟨Z2820,Z6802,Z2820,Z2820⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4552 u63 63) u127 127),Z7692,(R Z269 u8 8)⟩,⟨Z1344,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1344,Z1344⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨(R u60 Z3061 60),(R (R Z7001 u70 70) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z531,(R Z4824 u8 8),(R Z7796 u64 64),Z531⟩,⟨(R u93 Z1487 93),Z5573,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R Z6504 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,Z7206,Z3496,Z3496⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5122,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u100 Z1750 100),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2589 49),Z6634,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3799,Z7348,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u84 84),Z7550,(R u1 Z42 1)⟩,⟨(R u24 Z1158 24),Z5294,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2133,Z6106,Z2133,Z2133⟩,⟨(R u24 Z2856 24),Z6832,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z340,Z4666,Z7713,Z340⟩,⟨Z1369,(R Z5423 u103 103),Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z6352,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u64 64),(R Z7032 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4877 u8 8) u103 103),(R Z7812 u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),Z5645,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2494 49),(R Z6540 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3578,Z7254,Z3578,Z3578⟩⟩,⟨⟨(R Z930 u84 84),(R Z5166 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5871 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u36 36),(R Z6672 u64 64),(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3864,(R Z7375 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,Z7581,(R u1 Z100 1)⟩,⟨(R u24 Z1205 24),(R Z5322 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,⟨(R u60 Z2947 60),(R Z6861 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4760 u8 8) u103 103),(R Z7740 u64 64),(R u65 Z441 65)⟩,⟨Z1406,(R Z5482 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6390,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7092,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z589 12),(R Z5065 u103 103),Z7833,(R u12 Z589 12)⟩,⟨(R u29 Z1565 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z6572 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,Z7280,Z3675,Z3675⟩⟩,⟨⟨(R Z985 u84 84),(R Z5194 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5996,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2749,(R Z6708 u64 64),Z2749,Z2749⟩,⟨(R (R Z4020 u8 8) u103 103),(R Z7397 u64 64),(R (R Z4020 u8 8) u103 103),(R (R Z4020 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u103 103),(R Z7610 u104 104),Z141⟩,⟨(R u93 Z1287 93),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z6198,Z2212,Z2212⟩,⟨(R u60 Z3002 60),(R Z6952 u70 70),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z504,(R (R (R Z4791 u8 8) u84 84) u103 103),(R Z7772 u104 104),Z504⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5526,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2359 109),Z6428,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩,⟨⟨Z750,(R Z5084 u84 84),(R Z7851 u64 64),Z750⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6606 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3737,Z7313,Z3737,Z3737⟩⟩,⟨⟨Z1003,Z5220,Z1003,Z1003⟩,⟨Z1956,(R Z6028 u64 64),Z1956,Z1956⟩,⟨Z2778,(R Z6763 u64 64),Z2778,Z2778⟩,⟨Z4156,Z7516,Z4156,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4228,(R Z7538 u64 64),(R u65 Z27 65)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6080 u70 70),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6807,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z300,Z4596,Z7698,Z300⟩,⟨Z1348,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1348,Z1348⟩,⟨(R u60 Z2248 60),Z6260,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),(R (R Z7011 u70 70) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z555,(R Z4836 u8 8),(R Z7800 u104 104),Z555⟩,⟨(R u93 Z1491 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z6514,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,Z7212,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5139,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1754 100),Z5845,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2603 113),Z6644,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3813,(R Z7361 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4292 u84 84),Z7554,(R u65 Z63 65)⟩,⟨Z1190,Z5301,Z1190,Z1190⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨Z2871,Z6836,Z2871,Z2871⟩⟩,⟨⟨(R Z350 u103 103),Z4702,Z7718,(R Z350 u103 103)⟩,⟨Z1385,Z5438,Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7054,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4888 u8 8) u63 63) u127 127),(R (R Z7816 u64 64) u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1510 29),Z5658,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6548,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R Z7265 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z934,Z5173,Z934,Z934⟩,⟨(R u100 Z1852 100),Z5960,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2681,Z6680,Z2681,Z2681⟩,⟨Z3874,Z7379,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4344,Z7585,(R u1 Z104 1)⟩,⟨(R u24 Z1212 24),(R Z5329 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2183,Z6160,Z2183,Z2183⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R Z4768 u8 8) u84 84),(R (R Z7747 u64 64) u104 104),Z459⟩,⟨Z1410,Z5489,Z1410,Z1410⟩,⟨(R u45 Z2330 45),(R Z6400 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7101,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5071,Z7837,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5736,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6582,Z2522,Z2522⟩,⟨Z3690,(R Z7286 u64 64),Z3690,Z3690⟩⟩,⟨⟨Z991,(R Z5202 u84 84),Z991,Z991⟩,⟨(R u109 Z1917 109),Z6004,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,(R (R Z6723 u70 70) u104 104),Z2762,Z2762⟩,⟨(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7493 u104 104),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R (R Z4048 u8 8) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4450,Z7618,(R u100 Z180 100)⟩,⟨Z1304,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1304,Z1304⟩,⟨Z2223,Z6206,Z2223,Z2223⟩,⟨Z3041,(R Z6969 u70 70),Z3041,Z3041⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4797 u8 8) u84 84),Z7776,(R Z508 u76 76)⟩,⟨Z1440,(R (R Z5541 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6436,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3388,Z7165,Z3388,Z3388⟩⟩,⟨⟨(R Z773 u80 80),Z5096,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5806 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6614 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,Z7317,Z3758,Z3758⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5234 u63 63) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6038 u70 70),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2782,Z6772,Z2782,Z2782⟩,⟨Z4164,Z7520,Z4164,Z4164⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33904 ok33904)
