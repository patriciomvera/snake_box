import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32115 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620801110032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 7822203199355556839452) (lf 3288653861) (lf 3288653861)) (node (lf 44535120453641) (lf 10067337238) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1044953870201847820) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 918841537910636588) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 7527055302971760164908) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747527) (lf 118758397141030) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 747680004737122326) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7748434236364146507923) (lf 963853888912556048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 109963242962996) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 1130537660177088582) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375377) (lf 135253218738246) (lf 3375377) (lf 3375377))) (node (node (lf 119309428007063) (lf 7526974227183351070744) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 1130531058946473992) (lf 516143) (lf 516143)) (node (lf 23623368801) (lf 738665108900970504) (lf 23623368801) (lf 23623368801)) (node (lf 3375433) (lf 1044949469739221040) (lf 3375433) (lf 3375433)))) (node (node (node (lf 872488965) (lf 702645109250031640) (lf 872488965) (lf 872488965)) (node (lf 3825606665) (lf 109961632350236) (lf 3825606665) (lf 3825606665)) (node (lf 119311039013061) (lf 2056240) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 9530507278) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 8265006130714777223212) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 138001863180336) (lf 5436416017) (lf 5436416017)) (node (lf 140204310323415) (lf 91270471270436) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339658901) (lf 900806791724777488) (lf 99516339658901) (lf 99516339658901)) (node (lf 499763) (lf 9371864829330008408128) (lf 499763) (lf 499763)) (node (lf 119311441666201) (lf 138005085618292) (lf 119311441666201) (lf 119311441666201)) (node (lf 3522845) (lf 747687701318516772) (lf 3522845) (lf 3522845))) (node (node (lf 1269899) (lf 7527046284777389129752) (lf 1269899) (lf 1269899)) (node (lf 96718788228421268288241712) (lf 882790748511567884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942147) (lf 74775381016584) (lf 942147) (lf 942147)) (node (lf 3359063) (lf 8560226106682844512324) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 900805692213452828) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 16846225512) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 936826796409225230) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239499) (lf 13422362691) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337364) (lf 7379508373079091216430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 1130511270958104632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134155989614776) (lf 134151559610406) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 2080579607) (lf 954858784151683088) (lf 2080579607) (lf 2080579607)) (node (lf 1548443) (lf 117661435084876) (lf 1548443) (lf 1548443)) (node (lf 1558312546783019034) (lf 7674485120582419595272) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3440943) (lf 8560181053094384680996) (lf 3440943) (lf 3440943))) (node (node (lf 10551816850382935736334) (lf 8264952076524132401176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663171) (lf 1130494775464869902) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044953869933412360) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 1130512369127571492) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843176) (lf 7674737328758622568468) (lf 15973843176) (lf 15973843176))) (node (node (lf 26939175837705) (lf 15033172003) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 138003206406212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70927023611969) (lf 14497022008) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 963857191810515078) (lf 1144019866924613648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 747672307484549128) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 972859992011096072) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 1044953871946678310) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1130538755930636302) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845)) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 95662008287248) (lf 1335429) (lf 1335429)) (node (lf 3825606695) (lf 7379508363183486566428) (lf 3825606695) (lf 3825606695)) (node (lf 57729259970569) (lf 891797948437413910) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 972859992413749262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 878307492130979886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 95669054717996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5033746447) (lf 1062940781927301158) (lf 5033746447) (lf 5033746447)) (node (lf 16443547829) (lf 891795194289455126) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 774704900767711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 116560312827956) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 1044949473161969744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490065) (lf 130855843250256) (lf 3490065) (lf 3490065))) (node (node (lf 119309428007049) (lf 6420178589958019465240) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341871) (lf 1130537656016338952) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 738665114269679624) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391821) (lf 135254426697776) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 900803493190197272) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606016802824) (lf 116558702215196) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 119310502109321) (lf 13154607172) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429720636300764741676) (lf 6789149494732342476814) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552966797) (lf 963875884313002048) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 8265042159511796252716) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 138002668585008) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577798361) (lf 114360215797796) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136316053) (lf 783720896249823248) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 123709622493337) (lf 1130534363923857512) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473695) (lf 8560036937906308562980) (lf 3473695) (lf 3473695))) (node (node (lf 1279055281468424204) (lf 94568200896536) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 106115624304824) (lf 118757658820620) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 8560117987306438590472) (lf 1990885) (lf 1990885)) (node (lf 3490135) (lf 8560226107782356140102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764917767) (lf 963856087936163868) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 7379481342685233922078) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 16846274670) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 9932505108) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 963882483530252364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 9371756733043346669614) (lf 134702322573461) (lf 134702322573461)) (node (lf 1531270608053633044) (lf 1130517868027969592) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056427) (lf 13153894448) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 1144009971319816208) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 123159530176596) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 81372987424776) (lf 2056413) (lf 2056413)) (node (lf 3391797) (lf 1044925282094219300) (lf 3391797) (lf 3391797))) (node (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926090784102505085681668) (lf 1130504671069667342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 118756383653896) (lf 7852630117) (lf 7852630117)) (lf 3309923))) (node (node (node (lf 4899086345) (lf 963857187447791646) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1071946881670430756) (lf 121510062301325) (lf 121510062301325)) (node (lf 15839592656) (lf 10066722838) (lf 15839592656) (lf 15839592656))) (node (node (lf 10035244958226898321416) (lf 17046986878) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825524759) (lf 117659421818926) (lf 3825524759) (lf 3825524759)) (node (lf 1761367) (lf 1130533261996294212) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 12349079608) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301641) (lf 1144024264971190288) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 137997836484616) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 118759604289584) (lf 3506497) (lf 3506497))) (node (node (lf 810742502000967812) (lf 7895918118056491204636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1130494775867523092) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 747674507178983436) (lf 7047274567) (lf 7047274567)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 116553870237712) (lf 1335431) (lf 1335431)) (node (lf 7046897703) (lf 7527136358968959959068) (lf 7046897703) (lf 7046897703)) (node (lf 119310502125765) (lf 138003206029334) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908965) (lf 107761669537806) (lf 1908965) (lf 1908965))) (node (node (lf 24740152582149) (lf 11678277678) (lf 24740152582149) (lf 24740152582149)) (node (lf 1071961176664227982) (lf 7527082324569524437036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050588686) (lf 1098969578946330662) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8523800679) (lf 7305739397988488773654) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 918820090991050768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 7527172407557188288576) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408153) (lf 15973679214) (lf 3408153) (lf 3408153))) (node (node (lf 7969822186296669536392) (lf 7526983234382605828120) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 698139315498287116) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 972868788104249352) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408207) (lf 882806690624864312) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 963853888912908312) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 139648446742556) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 16845946950) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 118756785651726) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828892453707914) (lf 13087801408) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 138004279394352) (lf 15101206729) (lf 15101206729)) (node (lf 16443580601) (lf 11006902308) (lf 16443580601) (lf 16443580601))) (node (node (lf 117110136283269) (lf 954857684640038928) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 7896125307828606435400) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 76974940848136) (lf 15101272265) (lf 15101272265)) (node (lf 3375401) (lf 891802890870849572) (lf 3375401) (lf 3375401))) (node (node (lf 990878240020267148) (lf 7527055291976643887128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567416) (lf 1130533258238197772) (lf 12953567416) (lf 12953567416)) (node (lf 1990887) (lf 972885280778911752) (lf 1990887) (lf 1990887)) (node (lf 3440987) (lf 118761215492176) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 1144000075715338268) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 9371729702649489375262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 2056320) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 14496727060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95668115988614) (lf 963886874261880899) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1130534360702631992) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893577470014) (lf 15570108464) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 118207768879239) (lf 954862082686615568) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 7674512142180183867400) (lf 2056415) (lf 2056415)) (node (lf 3424567) (lf 1098969576328527910) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 109961363914776) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 1130512367651176462) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 81373255860236) (lf 16443580645) (lf 16443580645)) (lf 3195245))) (node (node (node (lf 110511187370117) (lf 10603749406) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049810471) (lf 9371864810638310735902) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 1130504672680280102) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 114359276273686) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605734408) (lf 711652306021711888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7986274327) (lf 7527136372163099492404) (lf 7986274327) (lf 7986274327)) (node (lf 1540295949585891398) (lf 118760544362566) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3449251) (lf 127556503011396) (lf 3449251) (lf 3449251))) (node (node (lf 1261038683667218452) (lf 1144030862041055248) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12685058205) (lf 1130511267736879112) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 108860778528776) (lf 17114603743) (lf 17114603743)) (node (lf 3195205) (lf 101163660148784) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1130512368053829652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 828739301008605196) (lf 16040927463) (lf 16040927463)) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 548880) (lf 1597579) (lf 1597579)) (node (lf 7046832165) (lf 105563585773596) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614601) (lf 11007123492) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 954862087988478004) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365777) (lf 9371756731943835041836) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448841) (lf 91269868027942) (lf 5436448841) (lf 5436448841)) (node (lf 17114783975) (lf 9076680872263355498518) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626131) (lf 774706000279355408) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 9371846814931498893376) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 138002668978256) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391773) (lf 135255500439656) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 9371657641756916432920) (lf 253979) (lf 253979)) (node (lf 1144019871287591070) (lf 747682759690207244) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 827459) (lf 891787497708060680) (lf 827459) (lf 827459)) (node (lf 3375445) (lf 7674737355146901635140) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 711654507528044572) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 1769627) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 972878684111699982) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973579) (lf 954873085252239432) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864341) (lf 9371909854331165917228) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 138004682096688) (lf 16309199059) (lf 16309199059)) (node (lf 135256306679992) (lf 114360350015526) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822230218758660702340) (lf 810743593928343568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558540946620442) (lf 117661166649416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8265118743802991411352) (lf 9076428662987640897544) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3440941) (lf 90168543805476) (lf 3440941) (lf 3440941))) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 698140415144149006) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 8560181037701221892104) (lf 1925315) (lf 1925315)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 783713201077731358) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386380) (lf 828752501791981604) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040960209) (lf 9933160468) (lf 16040960209) (lf 16040960209))) (node (node (lf 44531361898509) (lf 14362632278) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 7822320302841473335342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 936856485035114564) (lf 134705007206597) (lf 134705007206597)) (node (lf 1148555360443678910) (lf 1048624) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7895918115861830975622) (lf 918839882200645648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 1130485978969063432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 6789077433839769534472) (lf 1728667) (lf 1728667)) (node (lf 3391803) (lf 972878685722312742) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 9371864807339775852568) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 1130531059349127182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9395634188) (lf 15906676933) (lf 15906676933)) (lf 3482023))) (node (node (node (lf 900803497552822404) (lf 878297596391964716) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 123155906297886) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 891803993939427366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 135249997512726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 864774695634010128) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245633052694) (lf 7527172400960118521908) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 119311441748119) (lf 1130531063107223622) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 6346382606463792283672) (lf 101715094462613) (lf 101715094462613)) (node (lf 532543) (lf 1130517864806744072) (lf 532543) (lf 532543)) (node (lf 17114587295) (lf 130851011411976) (lf 17114587295) (lf 17114587295)) (node (lf 3342661) (lf 1044942872669356080) (lf 3342661) (lf 3342661))) (node (node (lf 95668720124038) (lf 9371720694350722990108) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120453701) (lf 1044920335634071572) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 7305739392490930634764) (lf 16577847527) (lf 16577847527)) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 86865915133968) (lf 1106053) (lf 1106053)) (node (lf 3825524773) (lf 7895990175650529263644) (lf 3825524773) (lf 3825524773)) (node (lf 57729259986953) (lf 16845553686) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 9076842996352382992396) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 11544059948) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 7822203208151649861676) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436399631) (lf 138003206160422) (lf 5436399631) (lf 5436399631)) (node (lf 16443662549) (lf 6789149499130388987926) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 10200743952) (lf 1220629) (lf 1220629)) (node (lf 466997) (lf 7822338320538517733428) (lf 466997) (lf 466997)) (node (lf 135804653068487) (lf 1130538759688732742) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408145) (lf 13288603718) (lf 3408145) (lf 3408145))) (node (node (lf 101715094446217) (lf 7895909108658213191704) (lf 101715094446217) (lf 101715094446217)) (node (lf 516127) (lf 1130533257969762312) (lf 516127) (lf 516127)) (node (lf 193522637217872) (lf 6789140484234552836104) (lf 193522637217872) (lf 193522637217872)) (node (lf 3424585) (lf 114357799878704) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483101701) (lf 711652308504789016) (lf 2483101701) (lf 2483101701)) (node (lf 7046897713) (lf 7822338307344378200092) (lf 7046897713) (lf 7046897713)) (node (lf 128107132035269) (lf 12349300792) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 738668407435853838) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 900825489529700416) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702993) (lf 105564659515436) (lf 3288702993) (lf 3288702993)) (node (lf 6510223377) (lf 108862053597232) (lf 6510223377) (lf 6510223377)) (node (lf 1144050111280365782) (lf 11006246948) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 117108525703317) (lf 918821190502694928) (lf 117108525703317) (lf 117108525703317)) (node (lf 499755) (lf 7896161332227578953792) (lf 499755) (lf 499755)) (node (lf 14564384921) (lf 1062977065811017832) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007))) (node (node (lf 10478020865789331144716) (lf 7822194189957278826520) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806492703664705601592) (lf 891797947766325260) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 7305739390291907379208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408215) (lf 936856483223175236) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543577607) (lf 900827138327379996) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416811) (lf 9371720695450234617886) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 15838961772) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 1044953870336065550) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154370575) (lf 13423370312) (lf 3154370575) (lf 3154370575)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 891813891691561016) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 135251071254566) (lf 1040507) (lf 1040507))) (node (node (lf 47830836387863) (lf 963865983540641808) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 972855593964519432) (lf 1827037) (lf 1827037)) (node (lf 3457327) (lf 1044953871812460580) (lf 3457327) (lf 3457327))) (node (node (lf 105014031999119) (lf 98966247473176) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 85221681004558) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1062968268442927112) (lf 7315726437) (lf 7315726437)) (lf 3514795))) (node (node (node (lf 1122313) (lf 900806791725080606) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 105563719991326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301381) (lf 118758262923300) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723298000) (lf 8560181044298291658772) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 44531361882121) (lf 15033720928) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 9371864819434403758126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 1044942876092203076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 211114890608736) (lf 127555697705016) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 1253401) (lf 954873077803057168) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 8559964864919107715080) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 1044926381605847078) (lf 3408193) (lf 3408193))) (node (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839069255) (lf 10403086356) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 9396289548) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 107214061027344) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 7527082315773431414812) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874249) (lf 1130512368188047382) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 90169483231246) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 918829992434565166) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 9371729710346070769708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 1130533259983028262) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 118757322522646) (lf 16443416757) (lf 16443416757))) (node (node (lf 29138736029701) (lf 783712100156669968) (lf 29138736029701) (lf 29138736029701)) (node (lf 466969) (lf 117659824472116) (lf 466969) (lf 466969)) (node (lf 9076798002144061571222) (lf 1130531063778312272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522833) (lf 135253889826896) (lf 3522833) (lf 3522833))) (node (node (lf 828746454143238280) (lf 6641539518842936737816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341855) (lf 1130538755527983112) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764496) (lf 747672308155727880) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457357) (lf 14496563248) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848202760) (lf 9371900838335818137628) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 128106595131529) (lf 16845930564) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194860736556) (lf 972868788506902542) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 774704907278172292) (lf 1008911880586788928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 434227) (lf 109962706092076) (lf 434227) (lf 434227)) (node (lf 53331750363153) (lf 14496784432) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577798329) (lf 127554355527716) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339626117) (lf 810742494416699408) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 123158187999296) (lf 516139) (lf 516139)) (node (lf 14564368585) (lf 1130537662458789992) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 8781397866791225835556) (lf 3490079) (lf 3490079))) (node (node (lf 103914386137229) (lf 9371720692151699734552) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 1044920335097200652) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 828737106817253384) (lf 1876163) (lf 1876163)) (node (lf 3539287) (lf 1044953874094161990) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 7895990176750040891422) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 16846323828) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 101165002326036) (lf 17114718439) (lf 17114718439))) (node (node (lf 86871016292486) (lf 13691543628) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447589) (lf 7379562416274619760686) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304852) (lf 138003206307896) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2089087) (lf 13288128560) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879251) (lf 864790088797028368) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 139652204838996) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 6051198663690790535176) (lf 1810587) (lf 1810587)) (node (lf 3424565) (lf 828753594659766310) (lf 3424565) (lf 3424565))) (node (node (lf 999903581552459926) (lf 9371810764144247308312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1044909888931430408) (lf 7315693637) (lf 7315693637)) (lf 3178857))) (node (node (node (lf 4899151881) (lf 963877533244899358) (lf 4899151881) (lf 4899151881)) (node (lf 26941189316623) (lf 109961766567966) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 91269867372582) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389073414974177288) (lf 17046683715) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7986421799) (lf 9371909855430677545006) (lf 7986421799) (lf 7986421799)) (node (lf 65426781003847) (lf 1130534361507938372) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 13690830864) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 828747552714588168) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 9127198728) (lf 14832738461) (lf 14832738461)) (node (lf 3522881) (lf 1044936275599491120) (lf 3522881) (lf 3522881))) (node (node (lf 1026919682631049378) (lf 86871887822876) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 137998641790996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 6789149493632830849036) (lf 7047274535) (lf 7047274535)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 117653516083216) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 7822284264148849655836) (lf 7046750217) (lf 7046750217)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 108861181181966) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957921293) (lf 11677491246) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 7822230229749414133804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262754050555918) (lf 1130537658029604902) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 8523800663) (lf 7674674279463350894614) (lf 8523800663) (lf 8523800663))) (node (node (lf 86321931657363) (lf 954848888546885648) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 7822320312737077985344) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 1130537660848177232) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424537) (lf 16510550134) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850667656) (lf 7822131139562495524888) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 10403020812) (lf 12819226783) (lf 12819226783)) (node (lf 123709958062288) (lf 747672313524437000) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457359) (lf 8560226100085774745656) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 10939990040) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 6420241643651337650206) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 13959913552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307900154029) (lf 1044913185855242254) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 918844280247222307) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1089970077883973778) (lf 116559775957036) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123159329734856) (lf 129752774836272) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443449529) (lf 11140464678) (lf 16443449529) (lf 16443449529))) (node (node (lf 6641530511650192507012) (lf 1008900880973791248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417819) (lf 112163608428616) (lf 417819) (lf 417819)) (node (lf 123709622395033) (lf 6124949611188743929864) (lf 123709622395033) (lf 123709622395033)) (node (lf 3408169) (lf 118758262046756) (lf 3408169) (lf 3408169))) (node (node (lf 990895282651873428) (lf 7895990173451506008088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953551032) (lf 1071941932861472780) (lf 12953551032) (lf 12953551032)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (node (lf 3473755) (lf 1108013066178445416) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355786375) (lf 774708756708950046) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 7379508364282998194206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 747687700647411739) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 127553281785876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 14228414548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 1107986673805738040) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093889002893577404478) (lf 15972810800) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 118208171532435) (lf 12080021520) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 698134917183275016) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 972858892499451912) (lf 1826971) (lf 1826971)) (node (lf 3506487) (lf 1107976775717486630) (lf 3506487) (lf 3506487))) (node (node (lf 319523) (lf 9371846792941266337816) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 936833944174329870) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 82472767504396) (lf 15638241477) (lf 15638241477)) (lf 3244397))) (node (node (node (lf 83572078723204) (lf 13087522846) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 882796796832153638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 14496743446) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 774702701744422928) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579666500304918) (lf 8265006135112823734324) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1540278906820018198) (lf 138003206422598) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3482023) (lf 130855037943876) (lf 3482023) (lf 3482023))) (node (node (lf 1261038683667218440) (lf 14362001424) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12684992669) (lf 891797947497889800) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 114358336749576) (lf 15101321375) (lf 15101321375)) (node (lf 3227973) (lf 891820483057057840) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 936833944576983060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 936825693676109836) (lf 16577798375) (lf 16577798375)) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 1597456) (lf 1335443) (lf 1335443)) (node (lf 3825508361) (lf 9371810766343270563868) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906183) (lf 11141341222) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 954862082686738484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 7379562415175108132908) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 101165472088112) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 8560226081394077073430) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670547) (lf 783713199668314128) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 7822338327135587500096) (lf 12953526425) (lf 12953526425)) (node (lf 15101272279) (lf 127557845606504) (lf 15101272279) (lf 15101272279)) (node (lf 3440925) (lf 15570305128) (lf 3440925) (lf 3440925))) (node (node (lf 1286299) (lf 6420241640352802766872) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 936823494652854280) (lf 942183) (lf 942183)) (node (lf 3391829) (lf 972886384317087812) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 783715955829489692) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 7822194193255813709854) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 1769595) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307497500845) (lf 972885281181564942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603766799) (lf 963880277192015939) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 138005084799024) (lf 14295916691) (lf 14295916691)) (node (lf 135256306548920) (lf 14496874534) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7822230220957683957892) (lf 864786790262095888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 78074452492296) (lf 680011) (lf 680011)) (node (lf 3457325) (lf 8560118002699601379364) (lf 3457325) (lf 3457325))) (node (node (lf 1288046537603203086) (lf 7379508360984463310872) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 680003) (lf 1130485979371716622) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 8560226073697495678984) (lf 1925283) (lf 1925283)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 878297595452440606) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 9371756724247253647390) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 882795697320525860) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927441) (lf 828743699055116308) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175854089) (lf 14362001475) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759972) (lf 8265042160611307880494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1130517868833275972) (lf 134704470204565) (lf 134704470204565)) (node (lf 1148555360443547838) (lf 107764488110136) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 963857191877664914) (lf 954868679756480528) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548349) (lf 10402988040) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 7231799291609604079624) (lf 2056395) (lf 2056395)) (node (lf 3473723) (lf 8560118003799113007142) (lf 3473723) (lf 3473723))) (node (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1130533258372415502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 101164465455116) (lf 15906676901) (lf 15906676901)) (lf 3195253))) (node (node (node (lf 109961364447366) (lf 864785697394393132) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943850287122169870) (lf 9371954882630858309662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1130512369261789222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 10067378198) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 900803493189845008) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544570589206) (lf 7822320306140008218676) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 122610110881991) (lf 1130533262130511942) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 14497136710) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 6641530511643681980440) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 118757658787848) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 134149546344456) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 936857579513495600) (lf 3162439) (lf 3162439))) (node (node (lf 126455515504802) (lf 7084333436405832597532) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729259987013) (lf 1130531059751780372) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8707691942095406694412) (lf 16040911047) (lf 16040911047)) (lf 3211649))))) (node (node (node (node (node (lf 1138821) (lf 107212987154448) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 95667980976156) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 747682760361295894) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 82472901722126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 11543273516) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 7895990184446622285868) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747471) (lf 1044926383417786406) (lf 7449747471) (lf 7449747471)) (node (lf 16443662517) (lf 972868789043773462) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509587) (lf 1143997876691730448) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825639449) (lf 112162266251316) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 138001997889606) (lf 135804116066455) (lf 135804116066455)) (node (lf 3440913) (lf 14497218640) (lf 3440913) (lf 3440913))) (node (node (lf 119307280490633) (lf 85772107743256) (lf 119307280490633) (lf 119307280490633)) (node (lf 1040447) (lf 1071941932593037320) (lf 1040447) (lf 1040447)) (node (lf 193522637217872) (lf 7305649318299359805448) (lf 193522637217872) (lf 193522637217872)) (node (lf 3457353) (lf 127557845188656) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 878288798956634136) (lf 4630585349) (lf 4630585349)) (node (lf 7046832137) (lf 112160655638556) (lf 7046832137) (lf 7046832137)) (node (lf 114912455598217) (lf 16845832248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 972867688995258382) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 900827140743299136) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605713) (lf 9371810775139363586092) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 138001997414448) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896681) (lf 101166076067876) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516071190661) (lf 10603446288) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 8265096213702441074752) (lf 499739) (lf 499739)) (node (lf 123709622493385) (lf 1130533264412213352) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408159) (lf 7305658340891777351716) (lf 3408159) (lf 3408159))) (node (node (lf 1279038238836817932) (lf 7895981166252251250712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11806492703664705601584) (lf 1130512367516958732) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892581) (lf 7674674271766769500168) (lf 1892581) (lf 1892581)) (node (lf 3424599) (lf 1044953873959944260) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 918841536836894748) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 6641611579735509680158) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 16846258284) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 82473304375316) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938911371) (lf 1144024264971190339) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 7896017207143898185774) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1130512370469748792) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089211) (lf 11141120038) (lf 2089211) (lf 2089211))) (node (node (lf 5838675991) (lf 1008901980485435408) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 8559928836122088685576) (lf 1810643) (lf 1810643)) (node (lf 3506479) (lf 1108004266595762212) (lf 3506479) (lf 3506479))) (node (node (lf 122606218043535) (lf 9371756720948718764056) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 137998239137806) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1071975467697684488) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 1677860873) (lf 900827138461597726) (lf 1677860873) (lf 1677860873)) (node (lf 8707709974640019669132) (lf 9371810767442782191646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1044925283906158628) (lf 130306155323589) (lf 130306155323589)) (node (lf 15973843152) (lf 8560226080294565445652) (lf 15973843152) (lf 15973843152))) (node (node (lf 44533509398541) (lf 15033172035) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825623079) (lf 116559910174766) (lf 3825623079) (lf 3825623079)) (node (lf 9003002017000365523092) (lf 1130531062973005892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1729453183866765376) (lf 130854232637496) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 13745439023113) (lf 1008916274136809488) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 9076473698983914684424) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 891813885987192880) (lf 3440961) (lf 3440961))) (node (node (lf 125906229502117) (lf 6641539521041959993372) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 16845537300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 738667307924226060) (lf 1892455) (lf 1892455)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 109955995164688) (lf 1138823) (lf 1138823)) (node (lf 7046832167) (lf 98966515908636) (lf 7046832167) (lf 7046832167)) (node (lf 12101424440460528091144) (lf 936833944711200790) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257865) (lf 91268994875406) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740152582155) (lf 954858784151855150) (lf 24740152582155) (lf 24740152582155)) (node (lf 1071952929991475342) (lf 7084360466799689891884) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504262754050588742) (lf 1071947981182058534) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1103514964915290292) (lf 1044917583901753366) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 810733698323546128) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 123157382692916) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 1062963871671484496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277077) (lf 13959692368) (lf 3277077) (lf 3277077))) (node (node (lf 972861642219094152) (lf 7084261376612771282968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 698136016963354636) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 6789149491433807593480) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3539277) (lf 127551939608624) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630683653) (lf 918841536568459288) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786848186376) (lf 117658213859356) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 119311039013001) (lf 13288128539) (lf 119311039013001) (lf 119311039013001)) (node (lf 1639370194458083372) (lf 8560036925811680657422) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 918820095354028164) (lf 12886237248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3557187603) (lf 7822338316140471222316) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 16846094384) (lf 14027432137) (lf 14027432137)) (node (lf 16577667257) (lf 134151425392676) (lf 16577667257) (lf 16577667257))) (node (node (lf 117108525670533) (lf 864785690750451728) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 139650862661696) (lf 516123) (lf 516123)) (node (lf 119311307448473) (lf 1071986464089030764) (lf 119311307448473) (lf 119311307448473)) (node (lf 3522847) (lf 747687706687225892) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730837) (lf 7084333434206809341976) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115624304824) (lf 1130531059214909452) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 7305793433487435923464) (lf 1876131) (lf 1876131)) (node (lf 3359067) (lf 1062968272603676742) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 16846340214) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 107762072190996) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667109314694) (lf 13690830915) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447573) (lf 7527136368864564609070) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 1130531062167699512) (lf 119311307530437) (lf 119311307530437)) (node (lf 70927023792239) (lf 13959299120) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 87421443301511) (lf 900818886352863248) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 123159664394326) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 666607514862911496) (lf 1827027) (lf 1827027)) (node (lf 3359031) (lf 118758396264486) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459918) (lf 7527172385566955733016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 1130511268139532302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549)) (lf 3211625))) (node (node (node (lf 79791760533807327459983364) (lf 10603487262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026184060967) (lf 9371846796239801221150) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 137999849750566) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 107762206408726) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750796) (lf 17047249022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7986421783) (lf 123156980039726) (lf 7986421783) (lf 7986421783)) (node (lf 65426781003799) (lf 936857584546742342) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 1144026463994478608) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559197) (lf 1130504670667014152) (lf 12953559197) (lf 12953559197)) (node (lf 1008927826794610844) (lf 101164197019656) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3547567) (lf 1098979471933243440) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 6420241642551826022428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 1130511268542185492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 7305658327697637818380) (lf 7986798663) (lf 7986798663)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 117660831105040) (lf 1204363) (lf 1204363)) (node (lf 3825606693) (lf 7896071240443822080028) (lf 3825606693) (lf 3825606693)) (node (lf 110514274869385) (lf 1071941933532561430) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 114358739402766) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 13087653934) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 7896017206044386557996) (lf 3288719405) (lf 3288719405)) (node (lf 1504262753647902734) (lf 1107976778201088038) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 17114783987) (lf 7674728322658879438870) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516071190675) (lf 10469212176) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 8265042170506912530496) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764553) (lf 1107999867945271376) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490073) (lf 1769600) (lf 3490073) (lf 3490073))) (node (node (lf 972878684850651272) (lf 7895918115857467949080) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325167) (lf 16845471756) (lf 17114325167) (lf 17114325167)) (node (lf 123709823844560) (lf 828737101985349640) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490127) (lf 1044953873154637880) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 6641602572536254922782) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 16846028880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 1062927584633159694) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453707908) (lf 918844288233209928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 9371900847131911159852) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 138004547862576) (lf 5839167571) (lf 5839167571)) (node (lf 15638143161) (lf 101166210285606) (lf 15638143161) (lf 15638143161))) (node (node (lf 7822122132367603810436) (lf 11543085072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1007667) (lf 9371864833728054919240) (lf 1007667) (lf 1007667)) (node (lf 15101272217) (lf 972854494452875272) (lf 15101272217) (lf 15101272217)) (node (lf 3457321) (lf 1044925280483147812) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651873420) (lf 95667712540696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 1130534357749841932) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 7674737322161552801800) (lf 1892515) (lf 1892515)) (lf 3539291))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 7822230222052832739358) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 747687708499165220) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1144045712696983726) (lf 129752305074196) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9346855575561) (lf 14227767363) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 9371810776238875213870) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 891820486613844036) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093884496544902529086) (lf 16375513136) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171532423) (lf 1144013269854748688) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 8559955857719852957704) (lf 1728715) (lf 1728715)) (node (lf 3522871) (lf 91268055433254) (lf 3522871) (lf 3522871))) (node (node (lf 1351843) (lf 7896125281440327368728) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1130517865209397262) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 90169349013516) (lf 15638241445) (lf 15638241445)) (lf 3309933))) (node (node (node (lf 900803497552822404) (lf 1144001175226966046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91276186993368266130636814) (lf 117658348077086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 1130511269750145062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 127553416003606) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 783709901133381648) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544570687526) (lf 105565196386356) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1540295949585891350) (lf 1044943975603830854) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3514795) (lf 135253084520516) (lf 3514795) (lf 3514795))) (node (node (lf 1261038683667202056) (lf 15033171984) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 864795044384964764) (lf 1130512367248523272) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 14496628744) (lf 17114587351) (lf 17114587351)) (node (lf 3260741) (lf 936856480001851440) (lf 3260741) (lf 3260741))) (node (node (lf 385063) (lf 7895981168451274506268) (lf 385063) (lf 385063)) (node (lf 1035945575395639430) (lf 1130517865612050452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 118756651433996) (lf 15638257863) (lf 15638257863)) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 139648916504592) (lf 1597587) (lf 1597587)) (node (lf 7046897701) (lf 7527172387765978988572) (lf 7046897701) (lf 7046897701)) (node (lf 119310502125705) (lf 16845684774) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 130851414065166) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 12080930868) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 7527136367765052981292) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 138001057775664) (lf 5436448785) (lf 5436448785)) (node (lf 16577781975) (lf 1044953870872936470) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 810734797835190288) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532881048) (lf 7896125303430559924288) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509721) (lf 138004280311912) (lf 123709622509721) (lf 123709622509721)) (node (lf 3473693) (lf 135255903092846) (lf 3473693) (lf 3473693))) (node (node (lf 1302683) (lf 6641602569237720039448) (lf 1302683) (lf 1302683)) (node (lf 70922862534705) (lf 85221546786828) (lf 70922862534705) (lf 70922862534705)) (node (lf 843843) (lf 118756382998536) (lf 843843) (lf 843843)) (node (lf 3424597) (lf 8560181070686570725444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 783712101566103580) (lf 11074183301) (lf 11074183301)) (node (lf 15771984011) (lf 7895981169550786134046) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443753096) (lf 2056408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1067481769849749676) (lf 972886380693209102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080514063) (lf 963880284506996808) (lf 2080514063) (lf 2080514063)) (node (lf 93089501971846011145191444) (lf 139649520484396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 135250333057072) (lf 16309215443) (lf 16309215443)) (node (lf 1108019664322756792) (lf 127554489745446) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7822230220957885309060) (lf 900815587817930768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 1007691) (lf 6124958618387998687240) (lf 1007691) (lf 1007691)) (node (lf 3359023) (lf 828752499980042276) (lf 3359023) (lf 3359023))) (node (node (lf 1288063580369010710) (lf 7527082313574408159256) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1614019) (lf 10403037198) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 9002947931467330224136) (lf 1990819) (lf 1990819)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 810734798842003486) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 7379562407478526738462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 891802896575283236) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906709713) (lf 118757188304916) (lf 15906709713) (lf 15906709713))) (node (node (lf 44531361898505) (lf 14362894422) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 118760409694235) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555359906676926) (lf 108863999754296) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 963853893275631750) (lf 1008911876090232848) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 16845438984) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 7305586267904576503816) (lf 1663131) (lf 1663131)) (node (lf 3506491) (lf 828753599491670054) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1071941932995690510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 114358605185036) (lf 16443547845) (lf 16443547845)) (lf 3228021))) (node (node (node (lf 109961364447364) (lf 900827139401121836) (lf 109961364447364) (lf 109961364447364)) (node (lf 91277957943850287122137102) (lf 139648580960286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 936839992360697894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675403390463279188) (lf 738672805482364950) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14161207443) (lf 918817891967762448) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544167936022) (lf 7896107282434980642868) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 122610110881943) (lf 1071965573368102982) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 7084252369413516525592) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 138003205914632) (lf 4362592287) (lf 4362592287)) (node (lf 193522637217872) (lf 135249057988616) (lf 193522637217872) (lf 193522637217872)) (node (lf 3211591) (lf 118760543928368) (lf 3211591) (lf 3211591))) (node (node (lf 126455045701766) (lf 7379481341585722294300) (lf 126455045701766) (lf 126455045701766)) (node (lf 40136939708425) (lf 1130534358286712852) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 972885281047347212) (lf 16040911015) (lf 16040911015)) (lf 107212584452112))))) (node (node (node (node (node (lf 1204357) (lf 95668450738192) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 7084360458003596869660) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 85222217875478) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 13087637548) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 8264925065921484406828) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449698375) (lf 1130531060959739942) (lf 7449698375) (lf 7449698375)) (node (lf 16443547861) (lf 828744798566744086) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 711654505045000208) (lf 29139004497941) (lf 29139004497941)) (node (lf 532537) (lf 9371864822732938641460) (lf 532537) (lf 532537)) (node (lf 9076798002144061571270) (lf 138003206504528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3457297) (lf 127557308317776) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007061) (lf 6346391613663047041048) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228243487) (lf 1130534357481406472) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 972867688592605192) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375437) (lf 134154915053616) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 900809545872900120) (lf 1409392645) (lf 1409392645)) (node (lf 7046897673) (lf 9371864809538799108124) (lf 7046897673) (lf 7046897673)) (node (lf 128107668906181) (lf 13153894427) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639370194860933196) (lf 747675606690611214) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 112711552835717) (lf 918839888039215168) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 7527172396562072010796) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 114359611818032) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896633) (lf 108862657576996) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108257235077) (lf 1144001175226662928) (lf 117108257235077) (lf 117108257235077)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 15101272277) (lf 1071984265065775208) (lf 15101272277) (lf 15101272277)) (node (lf 3440927) (lf 972868789983297572) (lf 3440927) (lf 3440927))) (node (node (lf 1279055281468424212) (lf 8264916047727113371672) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11806492703664705568816) (lf 936833944040112140) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925349) (lf 972878683709046792) (lf 1925349) (lf 1925349)) (node (lf 3473751) (lf 1071975471724216388) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617434119) (lf 954848888547205148) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 7084333437505344225310) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 15973179502) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718443) (lf 7674521155976508391444) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938911367) (lf 954875284275494988) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531287650685304900) (lf 936849887965347896) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056435) (lf 12348489776) (lf 2056435) (lf 2056435))) (node (node (lf 5838725143) (lf 11677319184) (lf 5838725143) (lf 5838725143)) (node (lf 1564843) (lf 117661971955796) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 639585922467348488) (lf 1810635) (lf 1810635)) (node (lf 3522863) (lf 8781695104366632828964) (lf 3522863) (lf 3522863))) (node (node (lf 855771350710796430) (lf 7527136356769936703512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412161093) (lf 828747553117241358) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1108004264716713992) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 954849988058832926) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763625100) (lf 7527172388865490616350) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 1062939682415673380) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973810384) (lf 90170020102166) (lf 15973810384) (lf 15973810384))) (node (node (lf 44533509398537) (lf 15033983072) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825623063) (lf 9371900848231422787630) (lf 3825623063) (lf 3825623063)) (node (lf 9003002018649834291348) (lf 1062957274601717828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 135252279214136) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301653) (lf 13422362640) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 85221278351368) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 90169080578056) (lf 14832804045) (lf 14832804045)) (node (lf 3473729) (lf 936849882931986480) (lf 3473729) (lf 3473729))) (node (node (lf 125905692565637) (lf 7526983236581629083676) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 747682760227078164) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 109964249595920) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 7379562406379015110684) (lf 3825524745) (lf 3825524745)) (node (lf 114912455614661) (lf 1130517865746268182) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 9529851918) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957888523) (lf 954870335063883822) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 7379508371979579588652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504246260973486094) (lf 1130534359494672422) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 2023543) (lf 1107967979624464406) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 864776894657298448) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 1071971070926241872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375385) (lf 15571026024) (lf 3375385) (lf 3375385))) (node (node (lf 972878684850667668) (lf 7379409281792660979736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 1130481581190922252) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 7305658325498614562824) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359055) (lf 7305793459875714990136) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 954846689523949592) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 13288824902) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 828740400520232974) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828891447050372) (lf 12885450816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 127553751547952) (lf 15101206733) (lf 15101206733)) (node (lf 16443580633) (lf 135250937036836) (lf 16443580633) (lf 16443580633))) (node (node (lf 117110136348821) (lf 918828887084204048) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007679) (lf 7822338331533634011208) (lf 1007679) (lf 1007679)) (node (lf 14564368537) (lf 1130534364192292972) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 828752495148138532) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 7379481339386699038744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953567420) (lf 1062934733606715404) (lf 12953567420) (lf 12953567420)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (node (lf 3391835) (lf 118760544403526) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 95668115193886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 1269888) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 108861583835156) (lf 17114718383) (lf 17114718383))) (node (node (lf 95668115988618) (lf 13691805772) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 7822284274044454305838) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 1071957876786708536) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093889002893577470062) (lf 1769520) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 118208171548823) (lf 918833285130780688) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 139652339056726) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 7305577260705321746440) (lf 1827019) (lf 1827019)) (node (lf 3408183) (lf 1044926379994775590) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140077751713934) (lf 7822320290746845429784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 891797947900542990) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 972855594232954892) (lf 15906709733) (lf 15906709733)) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060943) (lf 112160789856286) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 828753601303609382) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 108861718052886) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605750792) (lf 702645106632753168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7986372631) (lf 139649654702126) (lf 7986372631) (lf 7986372631)) (node (lf 65426780905495) (lf 118760544624710) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 14497120324) (lf 3318163) (lf 3318163))) (node (node (lf 1261021641035644936) (lf 14227767312) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058221) (lf 882790748243132424) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 107761266884616) (lf 15101321431) (lf 15101321431)) (node (lf 3178821) (lf 1107986671322202160) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682161262724) (lf 6641602571436743295004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 891797948303196180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 9076545758776975998988) (lf 6912794663) (lf 6912794663)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 1335312) (lf 1335435) (lf 1335435)) (node (lf 3288637449) (lf 8265006121918684200988) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035271) (lf 1130534358420930582) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908937) (lf 14496677902) (lf 1908937) (lf 1908937))) (node (node (lf 42334217707533) (lf 864790095440904244) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622125) (lf 98967589650476) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1130538757541249062) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 8560172038198548529174) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235091) (lf 1144000075715018768) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 109964048269376) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 1130538760359821392) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 130857453863016) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 86871619387416) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 738675560435449868) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 882780298319101960) (lf 876645) (lf 876645)) (node (lf 3539279) (lf 1044936277210497080) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 7084324430306089467934) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 1769499) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 78073915899918) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 130852286480432) (lf 14430150867) (lf 14430150867)) (node (lf 135256306680024) (lf 108862791794726) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7822230220957885309074) (lf 1144008871808172048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 352283) (lf 116561655005256) (lf 352283) (lf 352283)) (node (lf 14564270233) (lf 8559919828922833928200) (lf 14564270233) (lf 14564270233)) (node (lf 3391789) (lf 1071946878650023972) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 9371729699350954491928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1098963530625744908) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 972886380290555912) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 783715955963707422) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 12248998395249496195084) (lf 90170355744804) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040960233) (lf 135249863294996) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854093) (lf 14228676692) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 7527172397661583638574) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1130512371275055172) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443678942) (lf 16509747248) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 711652314142883974) (lf 900825483422728208) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2056347) (lf 1130484879457419272) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 82472499068936) (lf 2056403) (lf 2056403)) (node (lf 3359035) (lf 7674674288259443916838) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 1044920335231418382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 91268860657676) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 109960357789828) (lf 783720904101576748) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169894) (lf 9371909846634584522782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 891803996086911014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16309182643) (lf 130851950936086) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 810731499300257808) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544570687510) (lf 9371810779537410097204) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 119311441748167) (lf 1044943973456347206) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 13154385988) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 17046683664) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 936833943771676680) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 127552476479496) (lf 14967038111) (lf 14967038111)) (node (lf 3293509) (lf 118760409694256) (lf 3293509) (lf 3293509))) (node (node (lf 127005338427527) (lf 94568469331996) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 138003206012948) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 76974404272140) (lf 15638257831) (lf 15638257831)) (lf 3506559)))) (node (node (node (node (lf 7158066364012550996100) (lf 139646432993296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 7822320292945868685340) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147913) (lf 1269808) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 135249460641806) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 12080144436) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622097) (lf 7822284272944942678060) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223433) (lf 107762541953072) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421719) (lf 118757323178006) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86321931657349) (lf 864777994168942608) (lf 86321931657349) (lf 86321931657349)) (node (lf 516157) (lf 112163071557696) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 138004548747372) (lf 14564384969) (lf 14564384969)) (node (lf 3490077) (lf 135256305746036) (lf 3490077) (lf 3490077))) (node (node (lf 1269907) (lf 7084324427007554584600) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 137998104920076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876611) (lf 1044909887320358920) (lf 876611) (lf 876611)) (node (lf 3539285) (lf 972891881875308612) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8264916051025648255006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 15570526312) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 972891878251429902) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 13423108168) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 7084360467899201519662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 10402922544) (lf 14430134419) (lf 14430134419)) (node (lf 135255501242552) (lf 130853024677926) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1237015) (lf 918829986595848208) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 116561923440716) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 639585917098639368) (lf 614427) (lf 614427)) (node (lf 3408175) (lf 972886382169604132) (lf 3408175) (lf 3408175))) (node (node (lf 1288063580369010702) (lf 7896017195049270280216) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1630403) (lf 747682759824424974) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 936823497874341896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 864780749256523806) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 7527136360068471586846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 891802894427799588) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857723298000) (lf 7674674278363839266836) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 44533509398543) (lf 1144031961552699459) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002839869819446395028) (lf 9371846805035894243374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 118760410406980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9408965512754617893054) (lf 114361557975096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963857191877664902) (lf 12885426192) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 7674521149379438624776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 3557138469) (lf 123155503644696) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172895966150788) (lf 1130534357884059662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 14496661516) (lf 16443547813) (lf 16443547813)) (lf 3277173))) (node (node (node (lf 1006739467) (lf 918828892922937388) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 7084333445201925619756) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436432455) (lf 1130517866820010022) (lf 5436432455) (lf 5436432455)) (node (lf 1675403390463279156) (lf 972867689532129302) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14161436819) (lf 954846689523597328) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 8265042163909842763828) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1130534361642156102) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 130855172161606) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 7379400274593406222360) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523358271) (lf 1044920334828765192) (lf 8523358271) (lf 8523358271)) (node (lf 23623114832) (lf 9127854088) (lf 23623114832) (lf 23623114832)) (node (lf 3293511) (lf 1044943972181000240) (lf 3293511) (lf 3293511))) (node (node (lf 1035923583015338118) (lf 7527055294175667142684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 10403102742) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 972886380558991372) (lf 16577781959) (lf 16577781959)) (lf 85766403489808))))))
set_option maxRecDepth 524288 in
private def p32115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfca87dc56709c11fa62fa83f1877e014c1f847d18fd21f42340c5cd098a1a02314c24b0b96114c31450df8ba6437a87cc5710b21437e26b90de8eaf1fbc3ab8338a1ef0e441d750f5830a43ce0188074a1e30efc2fa841f07e140ae0eb902aa1df05dc03c44e7806201ca271c4e30a8a139a1eec3bd07b943b62b481b0a1d715542a7850688df0ef401d846ea1d30b3416283588c53186431444718b6616d400f446f88e20f6a230c46f08c2157a873c6950b7d439633e86ef8dde1dda871c3b5004a0f3282dc17920b5437e1de90de8ef71c2439247718ef61dc286fc03f21bd43862fb84d8a1bf109c1ee50dd872e15e40e550db89ae04d23bed02d0ef91dfe3bf87cf8f9e182227ec54f08e513e627e84f90abd1f3e3db87ce8a1f423c3e541d1877e10540e8450d8a1a1534287503b80be40ea86cc51921af12dc28544d58bba13540f04fe5877a3f921f2c5ed09de0f9286ac17f2111434e01790aca1a31b6c32a50cf800e000c0ab50cd800605621f6c3bf07d9432e02c83f085c71a6c0ad42df85c60cf416f502b80be40aa864c14f0aee142a863c1230ad21382862caf502bf0d741af8a9682b7057c007815aa187430c8628eab04363b8a862c21f044e3a92861cd771ada08746b350c19a9235ec15d8d66a17f075401c81e8a17b0df483a50bb81ea04ca85cc4b1216f14c42c950b5802a027c7f6473b8fb21cea859c23104f507c62f081f0839b0d0419d857303993f8e13d86c31fc542c607a8138a15f020406650ad810202ba855d00f06b219d41595001833a40042af50a9823642822cac347075d164e2ca85430b25429e17b90a58fe61d463f28750a1470ef42ee83df0ad2136c7df50a18ad23efa84fc25f04ce08d405641b5833606d284ec08101591f6e3f487daa13702040655099858a04ca84bc1d9046a007a84ac38d07511f7e00885be80970edc02583e48faf1f5c3ef509383ae17f42df47e781fa13e4260477b8fd21bea37cc77b0fce1be23cec7e50f3907861de842903a300d41ee402983a200a42e381e0a1230dec1d043cb876a0f2a847c7e70ef54236846908f1d7a0804755508f84320834750508d9d463b441038eb2a117152c2ae8474a113013c03a49019202051c478466f8d8e19ba843c3b50b8a10141e5466f8cde157a842d08501ca035c70a50859b9a037c6ee508381ea04d205ac579072e1b72058c0b1000a02d2840c4a901d941d683a8580a0ff159c1e78474a0fb06641c18141037941ee0cc8387018606fa83cc617095a19a283bc58320eb0e94839c7c10f861da20e5c19d039541c62b8906f8d8a0e4436e43b389ea04f63788726826f04dc003813c8763075401985df05a207ba03ec3b306760ec203dc07d000601ea836c03f07b11bae25f801d001e142c28485ff07e11ba600086eb0dd141ae30f844687eb01741fa50698d8a1a5436d854d0cf1419e2c186d320cb1fb43dc50638f7a1c4e3f2871287eb0efc28285ff07e941861ca86dea0bf174c1eb44d983ae07f2268c4d109b2157a82ec68b0d79416e07a815c8dbf1b1436f5059877a0754020801ea0af104c82747e184660972377c6ef0fc12f765ef8bdd0abd415639787cca0a7178402083daa0a31edc3bb472f8fd21cba827c5f5209902260d0808887df0efc1f7504d877e0fc2822c5fb0c060a2a81dc3bf20891bde39685830dee1f12391d03b0e45412e31f828ea093123c823c6f30e513f863dc85828f273f843c941ff8d8a07fc2fe86010dbd411630183f0a08718040fe504183ae07fa81fc0f502ad3f162b28fc4a07b0dcc0d9478f8f1e40ee3f787b8a07304b408d801e824f045c093801ea06f08cc14741b38ad206ca81ac56709bd40ce1df83f4a0630efc30183f4a04b066c812502f83ae180c0ff47e386da0eba3b9c4b709c91bfe3b987e30dfd408e0cd90228e1b1fbc3c7411182221dd43eb870c8fa71f8c3e9502d8fd21dc2815c60303f91e863f787a0a0531c243dd46f38de61e4a39bc7eb0e6d1ea63e187a88de31bc43d250278f521f0c3a950258ad6408e1b681b4a0430dac8064fc78ad63f1a80fc74b0fca1c6a36cc6c50db140760ce81a10195406e0ef8b00a03308cc145501780ca35aa80ac36b07513f3e18a8fcea0270c8417b5011814a06d2807c1d903b60d62806c23304c5402e0268077000a032a7f3c3791fcd4026379870701d91c663b187098fd61c6237ac6f50e11401e1b7825ca00b0d7c5555003818e0732800c0fd03951d263f587489fff0f041e1855e9ffb12d427a4ffb814e078c1324ff9877e17ec02e83f09fef0d845104ff584660dbc1ac4ff386e23fc60908fbe9fdf030c4904fed836a06c41b881389fd709ec19882f69fd307d47594fe785560bda7f2c5dd07b9034605d8e0e819f033c00680d08f8f1fe41d0876b8dee1daa3a3c6f70e8d1b9e37387c70b453f8e7ee86d29fc31f643fa4fdf84f63f763fa87438fb21d0a39ec7ef0e793f6e07a801e9fb306740e64fd7896e13827eac7611fa71fbc3914fd18fee1cae3e1872a8fdb1fbc3f64fcf86d20ea27e6c36f04bd3f2e1d28fc98fda1fbc3b04fc7833602a47e2c37303693f0e0cb809303523f0607687190fd61c0a0d9c19b024606ca7dfc19b03653ef60cb8361034d3eee0cc837d03793ee622084729f6f0c241d3c379074d3ed631183530abd) (ReplayFast.packedGroup 6 0x47ae2ec83dc88ab10fc22a51e9825213828f3c7510e4d47962ee83daa3c717f40fd51e18c9e0e541458057051d477e3f686d2a3bb12ec08051db840a3d3a3cfc7210f3d476618d83a8a3af098c8eac25d0bb607ba8e9c36b21ed47461b591aea39f12dc28451cd83ea0bd28e5c56f0a3a163a8e4c43f0921471e18d807ca38b411c2484759855607d43ac874304ed470e2ff83ec89db030c361864509221e443cb86f30eb61cb43fa81c109da1b528ddc43f2375470632286d2a37f051c1f19049038146f608381a6a3771b4c3c98490a3730b841a6825ea36f15c48d151b5825e3efa8d9c31700f946c62b7851b0b1d46be1c683aea35b159489651ab8d261b428d4c2ab0ead467e2b7919ea34f466c22b51a586c6026408781a2a347149c8d0c5610b1d467e289858ea33b07cc14547478e8e1e5a8cdc78b0e391ea63d487f6a33317fc1f851978bbe07aa8cac4470abd1c463848710a327138426e803f1fd9464601e81e8a31f17540f5518d8aca408a8c5c5650369462602e83eea103025c05d8299037e42048c3c7070e51461647a80c311e1460e2ea9181806607b27edc0551fb545fe13d87430eb145f602c9114879b13141e6517b8bc210843db47ef80ae1fba8bcc36d075145de01c81ec89f7178427d5163807a458a8bac5771fb145ce33882b2a2e3000c0f6516f80b6136285dc03d05aa07a41b990ba85af00f42ef82d703dd45b63d184f0a2d700ec1ec46218bc201041ef423f8c4208fa8b4c0f5059e04e227dc04107b913de27d84f70abd459e26b906ca2cb174c21187b689b700fc26d47b780761eda3d6c78b0f59456e2e9915aa2c717548b0c2cf03dd415e02f9056a2bf017482744178bea105a8aec4410c45105e20b90caa2b7104c1ed46f98df201b28acc431006643528abc79d0f5d45562ef81ee9e633cc403b51538a86142a8a8c5a52099453e1b7900ca29b052c080514b80a243828a4c5d503d9451e34584e2a28b17840f75141868e098a89ec5e103d944ce027817d00e543c601981e8a063014c8784f45824211f61b8856b1f7d11de23b854708f939fe31c86628fdf0a143f744d39e8a39fa267c4d3099d400e2e2913c8137026c7054f478b021d6c3dd4f37847616fa04dd13301353cc629b807281373a9c04d805120613cae1c783ae8137026c70546ff8d16137204dd1331e5501fe2e5807f0056092c04d86ff07953cae7548f311e4a014c7954f31a00645047548f3100a612147a39033041a17ec79b5143841a3d0a8a0c41f1d4d170e2e1877ea27f170c304513d8eee404289dc7cd0c1144e61cb91378af23f62795c485206617ec7954f47890a40cc2fd8f46a26b0474080501180564042899c4831d510f362e683cc94d305140a08a68a26300d4897c5d307b544b61b68fbea2570e3c0e34f4589de3d12894c2af02013cee02880769e533ca479d8f23041a3cba893c4c5165d400e8018e0aa24b15cc0e45003a246400c75444db89b63f92891c05307dd447e2bc81cea133110c0444c6198ba31842af4f319e823c941068f30a10f17ec1f95011889e421a336c6c10cda1afa801c4831d4d3fb62ec83da9fcf15cc7ec4fc38aca06c27dac54d09c13ca67da8f3504123ca27dac21104463c823f7c5fd20811fae30183f28fcb17d41f947d9809a41323e4c19b1fd91f0e1b38fc283ff075c0ff47c18d923ed23dbc3bd223d0f961db83e48f6b03dc84c41a7832e069a0dfc199037d1ece2b590108353065c0d441a3832e068a0d2c19703490f261da83c88f630c047f341c1833207020dec199037906ee0cc81ba8edb0e4c80146d58d861b52368c6c30da11b3e36186ce8da71b0c36947558eda1d52396c76d0e591c863b687208e171db438547958f861f023afc7c30f291c563e187148dfb1d7c37e40018f6e00023c5c7d90f151e163ec87848e6b1f6439a47078fb21c1a3c1c7e50f051d2e3f2874a8eb71fac3ad46ed8fd61bb23c4c7eb0f111d763f7875c8e9b1fbc3a645a38f92168a2a0c7b50a811ebe3d885408f5b1ecc2a0475d8f5a15023adc7af0a810ce63ae83388eb31d6c19c46ed8eb20ce2000c6ed000143b60cd90eca1970efc86541f183aa07c23f3c3c30fcd41ae1e0906aa0db0ef48365015871a405282fc3bd20bd3f160cd8fc48203067c08046798d8e19e211fc1d9047d1b5e36286d68db71b1436d46dd8d8a1b720fdc1d703f5111e1e08446835f066c0d741b1833606c20dbc19b036d07be0ea81ee83d707540f541ed83aa07b20fcc1d703f10f661de83d887bf0ef41ef46238d92188a1f9c3bf07e50ace0ed82b289830f0c26041e983aa07a20e4c19d0391073e0ce81ce838f06740e343db877a0f6a1ebc3bd07ad43f62ff90fca243016c87040b58d8a02d2817c05f205d414e1de9052a23f119c1ed42678292007a130c261067e099a88ec4152099446e0299032a23304cc00a80aaa22f014c88ac5fb209911be2ec846ea22703ec0ae471f8e3e0ce43e1875ca22301440fec1d70bfa07f2887c051208544362a285068f9f110c23c47778f9e1dda885c15d002a0332830c57520c144260399107800a0332882c1d70c0207ea85ac56b2169410e0eb9042a2071eec3cdc7eb0f35440638c839e879b0ed41e647a58a821e943f287b0a1ff020c2af50f3830643ca267c4cf0abd43f61df805d0a0a)) (q (ReplayFast.packedGroup 6 0xc4125845308f227cc5f980e5125d27ce229854b0aba11ec2169115154e2fbc1fd8b6317f111e64f9842d222a2a9c23c8c2f07f630fa4f9c47900664a0c3f79085125d11e601a803300621abc0cd89f30682152c1a7855905c21394548810f155911465a98035006600c45d78b9704322eac22886af175111465c88b9717420d042a5834f0ab22edc17084e5150101fe5c9888110a60d041a982631526114423c807f044a2f5c5ce82850416321203fc22500fe338c0208855842e319203fc0e107fa01fa23cc479044a33d223cc0e10aba152c2fd904d07ee103c23d8479203a092c5e58453125d11e6070807f10a91146549847908a2089468444798aba152c23c80e104960d041a98263125d2d8e2a5855d08f62e345574a939526018c5b1824b10a60d041a982630aba067c2a585590342416401e85d508f608845b7927b09ca082c6398be71922114c2628aac971b196c9424b6f841631ba549ca93110101fe229807e952717c426c47d58faa41441e54881834206741a983491102032c1474a81898a0aec549488191023064540888116c6085c10c90410bee2dfa540cb930a961574429803508f60d041a982631102311c5d78035171a316c2298a8104da2dbc62a4b8d806a08641008c8908a6338c5c68c7299132a0414e892e98cf034c5ee48819102311a5c6c5f7208122062a5855d0342067c82c847b10a600cc1a0835304c622045a9820b173241042fb8225175522060d0819d049622042298a8116de034c64f4b6f9502154c1a490410c021b7c3228ab091032dbc1058c73208217dc42ac22519c5214e1a0835304c6339c429834106a6098c0cf8349034222045c68baf10aa0a2c0eb8887003d21565d7819f03424a0442a8d2d04da32240eb801f0b66410242ad28103420674069819f0342327c0eb801f077a21525d7cc6724fe2eba5c6c88110a60d041a982630aba067c1a4854b034211ec1de801f03ae0a2c5ce8c9f2502319c5c68bae98cf091c1258c66993f327c137826b1919327e2ae85530a9615645df826d17b92e760d0819d01a52206429834106a6098c2ae819f0692152c0d0819d19662e7465b8c571102093423d83bd003e075c1458c6b250209cc0698bc290a70d041a982630aba067c2a581a110a632cc5ce8d0d18ae220423c847b077a007c0eb8c6b040e196c657488198ae09340cf81a1110211442298ca7193e0ef400f81d70b5a31ac1ed8425040a2d9a686c34106a6098c6734b8d97322e345cb826b04924a02673c19f03424a2a429cd0d06820d4c131819f0342214c124824b25162e5a429cd0d06820d4c1318ce70aba152c691847b203a214a945c1ed03aa16ac00f528786fa0e8a440c19f034221fc440801ea50b4a14228844d17414a165d3845319b1214e1a9819f069206840ce82892502215400f8853250a21fa42ac19d11022154942c0c31796114c5c64d2386820d4c1318ce7033e068482c8d23250610ac5b1d2850402085c5b1528598aa082c5af5283a50608641068c54a50731941008c849a470d041a982630342067c1de801f0b5a339c2ae854b07b611e469182190402196c6424d238342067c82c8c189a1b0d041a9826319ce067c0d08c891a1a007c0ea8d229a1b0d041a9826319ce32246868d238402319a686c5ab03d9339e2ae819f0a9606840eb801f077a16ac23d9283175e339c0f68c6699cf0ef467382471102113c68682190cb6348a941c54b0aba0ef423d9283049222049429287251308645d552878a9615741de847b049222049428ba1089a196c5d35285877a114c2288cd90432196c67152838b560ef4941824b1102114c0f68c5aa50707b45cb5281833e068443c8877003d49fe1248b96a4fb050c0dd527b85a207aa93cc099035149de31786350b7d466e24d80990352466c22c52758bb2175c26e52738ea21d92938c6c90c3e157a937c569010e02042af83430369451e0989146a4db054c0aa801ea4d71b0c0cb875aa4d30ef41e08472a4cf0a8c03280f09fc708c405f8fe2a4cb15dc0a781c8a4c7123c930c6f30f4d497e2bb814f03953f8e14c83890c8a3f8a92ed0290b01496e25192599f42495e8148582a4ab02f425186f78dee06fa929c58501da494638587c4a49f0a8c03480f0a49b18341f38432a497177426d83dd249302940db52478aaa153c2855245837e490e39185809f430d9c04981a89b773e846dd83fd1f51187630e8446a48312d4265523f8a4e164a91ec39505231a6c2ba86da851b0a441a3828ca1db048c876521f86e2487a91dc5dd0d6d48e625a875ca46f193c919523582a2064a919c3950db948c62b28ff2a45f191413d522d87223f3a7efc6451fbe1b52915c38d051548a608984bf0201489e1c69225863645e290cc38b0d264862911c05703f148861c586d2a43f04840d7474784f61d1c248521d871a3f3a90dc0f90ce719cc2605219828e1b547e881c0a09702dc8255217a41e09ea90ac3170759484e2ed81eaa4231b0c59e520f8e561d12906c1f504e9482e257856321f1467e2b0919ea4130cc415f52078e7a09ea902c3850da147f624b91fca40715c42c747398e961ce222cc43f08b1480629a858ea3ff14d42c951fd8ade16428fdc63723f318c42df51f786fe1b428fac1f7051547ce24d857ca3e31ea427a51ef887e1d728f6c54f08f1) (ReplayFast.packedGroup 6 0x120c65b8659194d11462288caf043e315a228c22510a901fe03f8b5a811f195c03f8b5b08f2023c65b8221199d023e03f8451048e2d6c23c80210b1a017c047805709161572047c08f194515765e38221178511e63558451048e008403f8b5b0aba32f4110820b19a6325423c85f70ddd1a0618c815a8abb15741a485530be21b7c22885cf048e008400181ef00fe2d6c2fb858d05a2458c2f888b306a60d2414585f50a96156435a860f062e13848f58aa7175e1b343b8455d88a2091c01080032292173c0f7801303aa0d3c2ac868105a21572377c3530692015c14781fa8d03173c22882470042000c0f7801300fe2d6c0ea835306920d3c2ac858d00ae07ec147861b0b7e1a1433c458d8b1a1bec635458d8416083c64d455d8cf247e2123c039048d114603f845116ce2d7c03f821516d61ad45bd445188a2315c5db86b518c5114610d821719361ad46554431807e20ea12dc6ef0d01092e0bb8072848f176c12d81ec80ff092c60d805100fe307c01082470861092e03f8c230412307a03fc07f031230e203fc07f08a201340288053009e30146038bb918120834125445180fe067c0ce815717fd091e12d82468497304c23c848b1829026e298858c80ff01fc001802f004101fe03f8b9100e604fc2a98559009a0144029824b08f21aac288809b08a2080463e8881177d114665388811785092e9418caf16a631aa03fcb910bb60ec40f781ed059e096c010805100fe21dc2a58559085647ac35a84e080ff096c010804d00a60d241a98051051201fc16783b10336152c2ac84e508a22e5c23c8c9f1216250447a855d04952e5e010805110ed1146010804d00a611425c8c07b00e610b421780511902346c1068caa971b433c8994b858d6a0b725bfc92b0132253a5bbc3530682066c0d080ad016200e412f4b73805e01da5b7c52b08752b7e16784e0954f32fc1058c98916732dc1058c8c91173f541d1455d8aba2206242848319f915762ae85530a9615645e98bdd09022f3a43bcc1f187e083460d483b833e066c86d47d98fb231ac1128c848fb3082c1098cae8ee32b7c58c829b03ea31aa37dc22118dd11e600880130be23162238c44b0eb90f263dc857e820b1a6c283407f8042307c5c980d701c22ef40268b5a8047176401a842511010086010807f0066008c0828c1e80ff008c60f820d08e2136460d4023987e11e401181fd00fd092e261810916de2fca082c219183101fe61980210046075c0cf81a100fe00cc00f83bf0df501fe60f80210046041403f855d0a96075c553847506a60d0412e83c90496338c10c8c5a80ff0904123807f0ee1091e0198ce680ff091c815807e87934a245cb424787c20f24123848118d11dc65d382471d5104161a98349004617dc0109041051e041437dcc33185e120462346f982122f8a218cc19042a308a082c41f0fb1008e082802280ff15742a9854b0ab22e8c1238c608047008c60f807f0862307c37c834906a60a2437d834100460974010819b0ee216d443b883b048e026462e888b223a422a3b8cc1f0df6008c0108aa711660fdc941855d0aa6152c2ac904f0ee12a9e0cf81a1077a00d400f48b3983e1be41a986fb0682008c12e80210aba154c2a5855908ea4a0c459841f0ee31dc463b48b3a50615742a9854b0ab2413c62a87718402318237cc0230df2307a37dc1051866120c5de46f9973208045cb410586a6008c03f8c1f06922e74082828a8863327c082c6572505008e61981a1033e41642ae854b08ea07540108033003e008c60f8b930342067c0ea8033003e4164614844f07f222d460d820d187e10c461c4023877e30ba010c353069206840ce8bef18e6041467686fb1a1e008414580d309162f4a010cbef020a2ddc6398ced0046307c5c68b91004201140cf81a1042e08847548cc720b2458c890904319b22fcc6068d1507fa1be21e4c3c91745008e0cf81a1004641645d04105820a31cc5b986fb09022e1237dcc1f00fe2e445f78c730cae00821e4c4811765041660f8bef172231cc01081050416438463b410597de307c5c88c73004201fc87084810906195c2ae83530aa60d242a58559034206741458c66811f088466140218aba067c0cd854b034206745d58b7f1a1233d40108b8d08020edc0228c890ee2091c63281d520b211d421b8ce3143a22cc45a808f003e00f45fc81050df601b40b1816517cd041681686e9020a0f223b8cbab16fe342467a8b8d1912011420080210aba067c0cd854b0342085c63281d520b211d421b8ce3143a2a9c45a801f007a078c5fc8af9020e043c0368771079132260cf81a1089e338c82c885498e72e4461f8617209d31662e7834f0ab2186c2df86b10d5619e262acc7d18e631542278247154d2fbe5c88479187d2f9e8678c12974300840128ba0979730a41fe8c2e976f085c1108c58975f33bc1fe8cde8047008c0108b96975302644944b91983e08945ad4b8d81ce03845d34b6f833e066c01e813496c7186c8494b53840e315a556c3bd077e10e237cc3e502ca1be2549c19f033a14040ac4a8183c609724f9c5d90842220623283da88e3067c0d0847088a3114465148538d9a2cd223cc65d00fd11466538483178501fe03f8c1e84970394227892e80ff310c61c834106a6098c429888100fe2d6c22880351852152c2ae803508f6))) (q (q (ReplayFast.packedGroup 6 0x4b6296dc1450d260be296cc0b703914b5e3a6873d1fb2072c05b813f04ea4b5619882f2a5a7418462e89de99bf2d448858cdf149907fe2bc839703fd31be4ef8aed18de29e2968c2af01ea0b62967c34d05c13fae2bc80b516d6072c7ec863f0d1e04fc05b8feaa59b01ec6bf462d8d1e2ee2315d1010345165e31685970c5539fe31f8e7ea593148c96452cb86460e7a964c14f031d4576317915ca58f1a2c09482dea58b1d5c38b8fa0a0c30a9c18c9060a58717e435152c18d1e18fc36a52bf974229e295ec76125770c1c5d952b9816e1f0a95bc307073d4ad631c826088bf02d4323845ea567328c958c0bd20114abe88f8880a55b1dec44052ab81263762954c103034d4a9e8808880a54b0d1c1324c659576319462a8bb2a5470d844404c6595da319455d52a183ea2bb294fc63f0d1e325294ec3970af247a294dc04d00aa063294cd02b0a194a5e0a883e90a194a563b092939fa6328a235c46b0cc14a461f1883aa51f0df4651528d9fa206f2945c5450aaa11ea944c76307494a160ed8f369fe30dbc1c9921f1fe2027405185430a921db4931801ea097488482581bea3db150c8f652838d9208dc1ac528186de079434482da84cf0534133527f809a01da69ec0a91a7949ee1f18ef89c5307d47145137872e02dc89b5009a0121ca293cc4a10f8547760a491dca4df12841f1848ea37f1d3439e81f5060e46fa931c19f055e3fd2845c0c72115492609592489c5f07d471792231e95492e05d8387037d485e0678e0ea41307d475a51f98e761c728f4d1ab243d46fe8e6833104e946f62568e7ea2e7078c84e4cdf816a0e5c2bc917319bd46d6335825aa3573f640408cc28ebf1d7c3b44cdf8c96191c1b783970af206747ec8cc319be02048cdc36f0c6e079413251739fb244f60428cc2a2630464095801ea23f1c641d2511d879e11da88dcfd5037d442e43b86990c9e0e541198d26a1cf49b40e541ff83fe015c89b50db9fa641ea632c23118c934561a6833f06a6345285ac34d067e0b6a845c0c5003d421608a801ea103072c800815ca0d30ac433c425b84b60f32833c2db05ba00f40f65061860e3b1a828c2b10d0a41a27f7c69b20c13cde157801e9c673c6c10e8eb09c5b1a2435c4e2786de3fd480782b10b7d35160fa8e268c27184c3344d3fa0f60e1c90b4d3d8ad606da64fc129193d34b608c801e8deb1bd43b44d27851634341474d239e0e3aa41038eb89a37383470582071c3134267df8d09036934568078f3706b1343e14f82a5150d343602b84d89a1300dc0574cfd836a3efc01b90ac99eb185c3304cef8c2e197a676d0851bb23b3406c8e0e99cf185c3334ce381c6376266fc6c50af20e5c7ec8cc3201e006404285bf19b30ac41ac4cd3877a0efc2194ccf817606fa62ccc5905c129360678a4c99370dbc64d4a4d9c1e02fc05e8a4c998f222c83e4cc383963f6402a80cc997f3f541cf4cbd8af20e5c5b581cb1fb21a6c02a910a996f00540ae4cb39ad632ac7594caf887a446c2194cab80a207e2653c3cf08e5328e05e81be993f0f3c29684e29937097c64cc2c306b132562bc83970dbd324609781b6991b194c2df4c89817e321624e80ee977f15a45df4459893a1162640c23722b9316e2958c5a98fb1d8c384888098ef0dcc054826298e702dc7ec4c6f817605040e04c6b8ca24572634c64f0cc1319e11b862298cb02fc13d43e586e20f92631c1470379318609484e298bb0c4c7634c5b879e138a62cc34d04c9315e13d8c558e7a1d82623cc290cc1310e3858796987f0dc47df4c3386de30ca61cc49d185d30ce0f2823304bd30be04b92669853192432685be98370e0c8df4c15870e4202609c6c320cd30360cd926e98130d9c8cd4c07800a42d25d7c5dd175d301624d845897f30d948de4bf386ce49e25f7c38523551fa602987e89527017454943cd805a0f321f2c5692369012602483e497cf0e3c7f347b383361eca3b6c19d0ed90b261b681b281ef0b2407b4bdd808244f25ebc42b22611fae02f87ea83e301040f84bcf87163f4c3f68bce97a70e3c92f4bcf977206f4347813f0a152f1e904824e9787440493c45298ae614a42c7446fa0a611bc12e4bbf9f7e06d40409038977b04b40db4bb987161b425dbc563095e162a5d9c35f054a0e7a5d7c3d70ad6492a5d5cfd30fda06f417686d0974f1b842c04ba382823eea5d0c64f01690ece1d981bc973b0c1c1d34b99837e461c0774b97828606f25c8c58116f741943684b6b8af20e5c36d4b67887e15025afc68b23d12d4e8398582954f1a6c35d48b387222c5a440c095035121de1ca864f0db113ae275875a90ab1b6c36b83770c7e47140df446d8d32439a22fc3970af202d436d864b21cd0ca61cb911e85cb0cc41bc839f05ca09d217dc45f08da157a17cc2fb06520be241dc4b524c613ca07bc0f722e51fa620c8b728fbf10ac3f447d9809e03d40bb815c8ee31dc43ec82250426389a3ecce33041638b23b8cd3d1a7e08346a246fb9c46389c1028d3e8ddf2e4c06a8bbc8b1b01540b0455d9fde24f223cc0130fbd114622888f702122432228c10f021a23ba047c46520a501fe621808f00fe1f6422882470042017c047807f08a2091c01087d900ae11e41128bd719ea122c2418d270cb2342223cc08f00fe1f6422882470042015c6518bc30916) (ReplayFast.packedGroup 6 0x4e56003800f00e54e4e34385bea723098c12f938f807245529c6c017001202b29c5c54f1fb113e627c8ecea0c303746b5425186be0942646c651191931be8308c6f015d4e2684d8059009a10da9c3c00302694e068419352a6ab0a3c1458057213541860068003015d317600c800b01552eae1c581bc8e630e2c5d54315871606fa014c731062a2e849c08b51165641849aa802915760a9418a873118ba0dc49af8d6a98bb31740148abb06be0bfc152837f073e1d8c3848fa1145d4e161ea813120694e0618b8c5ca6bf0e4c9af536f8ace11ec2aa84e498bb4e04595906113be00a455d82a518b94d7e97a80c7009e071a5c6c31317650c5618a8b2b20c2277c53c837d00522aec152835f06124d7a18aca7900524e0418a89df26de2e32526c121149a487a9c1c0671ae94d7e1cf935f0ec12e360a080651cd22e346b553818e620da484a537f861639aa9bec54d039d364e1088d92a6f708e404f9098a6f30de41cf45d18baa174416f53778c7e02dc14653758e261c9a9b9c515096e4dc61e79034a6df0a8c55d536d87c63dea990c60b26414dae02d828ca6d307640eb828aa6cf0dc4648812f14994d968f382f2a6a70b649a981eca6c71a4c36a5361896e14542b383cf09b94d7e7e9935a85df1fb4177863f24410bbe361838303323f4c3f681bf05de02dc3ab822f051d4d769ab805b05114d6e1c18ca29773159c99b42ef870a2ee417781bc99b31b1c66c5359806e00e416f5357851e07f41444cb39aee35a41038d66950f0e5c8d5423f80060332042c085047d1cc60148a870e6232cc9aac06513bd32ce9508cb2a69b4bc4017800d015549262b5837124911cc618c8730a66712fc2af517786be0e92696c727180f1c4c0b847b387ca0dc40cd856b1e8a1ecc6038d2d187d31963458569269929369a9917705b11cc603e873120c24ccc0148d0f149a02d431f837918ca277a9a9c2d90bbe0b72526c07d0052343c52653518d1e1442999cb5115da0e24014807d1a1e4ccc59589df0c8a31961898c64a69f0e2405f8645093a10fc3a3533da696333a687cd0f267a2b429a6c12f266d4d2e3958338a69318fc333534785b6176c8335345811640929a1c7270e2605b29a0c7f70da94cfe256865ea67b0a7c14c8aa084a747e4129533b80aa055a99cc231049d4cde28b8fd68a77013403944f58e1a1e84248853b09e94cd629b86170d814cce8308b2aa45f0e2405f922ea6630e3c7ec532f8ace11ca996c3871fa606fa995c49d0f854ca68fc824ea64f148c35f4f4f843a3d3a1d6c39107594576323915ca64b155c2a484dea5b34b646b68eb504263b8a543c29d05462a1a991c49d1e694c8630086b8a3b71c641d143b3896a0eca79ac0bf01d91c4638881749b17362c79a91db1b3d362e6c58213043e3c8298fc361263b04240d3531b809a01441445319854e0a7456853179b423d541028f38a5fb0dbc16192fc9b1736041038d8aa62b0f7c31093138076097217ac36f03c60bd2988c00b003a04d2987c57702aa073a986c00d03f14c2e04a81a4a613153c04e8088a60f12f434b868520d1359634981451ac94a361c5928d24414c168b78d0d038d4c0e291850c9b6b0fec6da53019b2636841068dcaa5ff0a740fa8d8aa5fb095c1ac52fb828a39e297cc1cb00aa3f6297bc36f0256028c0d752f580e64bc401881aea5e715340e54ed39d66383c1398ed2a5e300bc03952efa5da2db41118b80a5db2da464e822719614bae0178074a5d301940fa8d68a5cf01340398005019142be02690aea5cb433c0278072a5c70e2c5f7814725194b6696c8211041e35da96ccebd044e35a2969c2c706b147d63a68716a213013488450558a4640ba6fac3891be93f767ae8d9304363cb26fac6450e5e3f7436a4c1f809e0572014c02916560c5c60f4cdfa3c6441436c4c6f800e05721d4c38f075130ce02884d885fb479c17e4c1f80521cc603e8b2a8e1f37d46ce80d51c611b8e3a6870e805341844ef8029183e0a9c18989df00ca3b1c3718a791ad605045c68e688dc7277c03288e711c608cc0cd836f07261b8c12e825f011602a43128b43093a03c4381878908b11b8e2e3823303c60b0c7fa86c70d922da461485bf23ea01ca348c3931fe9171e31b8c3285eb028c12e4029a0c200a4969422b827e073a014caed053e0dec4ef83130dc64a84637839f06460c844ef806519be1cc4114822b0e02090415a872f0e821d4417a86910b8e02fc96c80e90c1241540144cdf8e7a1d3413b86cd05e931be9508aed06f60a7c3b0873d0e5f191466f46e384820ad45a886e30ff61cbc57680bf13be01949508c6f0e021cc4074822b005208a2969d06113be0c4c576837b053e0e9c3b087ed18de2d448e08aec98df1cf47e98aed25424b4c63752e182820bda96fc13f039532462b48c90a5bb000c0fc502fa20a40bc0fc805b0a194b6605f92d7894203ba969c0b50c7e337e05f827c983f0a9c60f4c9b86f20c241d14c1f99be0dfc83092d30466308460f89df145e0d841848ec7073e1d8c3848881168618e4032914f193635ac0538393226629e40a08e68a5a74b4c17f8cdf06fe41841b789df11c6239c5178aed06c20e7c3b087630ece3f4c3a687090e0e1cd46378881168618e495080650452077496d8b4d0aee4b5c1a382650116028405380e924da)) (q (ReplayFast.packedGroup 6 0x160aa31c00d000602aaa2ad44f0b05507e30185bea0c31c5c3848fd30f7606fc06f85829b9b507ca2a8d3b01c237326e7c03b07b51c3e3878d43a92e350c0708dce9eff4184a318d3b01ce385211ec23d0c453de67bc83fd1efd369e6d38f851b3a089c7b454798d1251e262ccc5907b151e60f285e2a8835104a3c547b86c241daa3ccdb128f637026cfd4791b8208346c84d9980ba07226cbcd9f1b2e0fec6cc54998b4a0fcaa4bc0d701b634d2a4ac367034d511ea2387f6a9272dec2c151dfa3be1ee2a48c2a1054e24daa47c3451fb1523683983a6a91703e409a547d83aa51f28b9c36f04be45cc13154899b160b2c6588b69290f084c63652ef86fe304a976d2ef25d94d669ac909ca90b0d346934c9186e23242157c4bb055d520e03381729da335ac76882131d654bbe9778221044a3332a40d1311f7d51fe1b081a8a88351047d283fd1f5551f60ec825ea8f70fec6db5441880610247cd4919a8820a9c48c514da6b242b27cac4bf2299369e6d38221044637026d3cda7044a3e52a3cc20b044a3d82a25d44b07b151de2e983dca8eb0d7c5205473926e252414b896098b3010462c547186ce0a845e1544b86e204ac01d81ae99c7512c671546f9e663d341028d9ca8db0dc494282dd05b60754898546ba8d636441008d86a8d7085c1058f26a8d335cc783821f1d51278e04a89e2a26b0f6c00485be855f0abc89a54678b5a16ec31e514d855e4532a32cbdd09c9250e63189429e6f0b3c79b5463a0c2036c06f8d72a8c32b344fd88811275246648c82a12881517e2548b10a8bb5174153829d159551764ab829b1279421601b9084a8b71c245f951b986de46e2a2cc5d907ad515e17f83a2a8ab036c06b8d3081c70d841af89f681ab038ca2a8ddd01aa35caa2ac0d901ba34c2a29c05328a300cc03b544f8e4606f2071ce151b9a038c69d50619c1e41847665243a48606f2a26c0970126279a64cc03324fd0b2e1658c989e873d0ca268207043e3642a26cd8704263c9a7a1cf431b8208147b04c5986de00ec01f8c58a86b28cca1a544ba89637740708d72a89703940738d30a8930d3419f82e099c73b346718d6a94ff080c7514929925229fa79bd05305a2138a75fc371033609be8078f3706b109ae137826b1d7d511e3ca8582a86b28dc5238299123d29fea1a8a7f054624ea494c2a712515116a2382a72889511e48d829b123d511614e8a4694675114519829f1231511614b82a51235510e1be86f6a88328dc151891ea48b0e1c922543f86f645dc520543d895612a456b51cd87024732a1dc06925fd24a614d82a1125150e61af8934a86f0a7c152899a996f003465b5435853a0a544965433a74e50c63bd8c62a85f003c001813aa7271a0c9c94a7b86fe0df453d542d852a50b207dc19d01f6073aa16c23104ed50ae5ee9213217e11da9cec2ab020e4e74a15820528114e761558365020e41f49ce82bca8570e2c0a0936520f94fc633d93f0a7ef0aac9fb5429a52a2ecaa13d0bf232206ba39cc73905794fee09181b6a6770e0c9fd458d8ad206d207dc0fb06b10326064858ca157032499d4085810a42aaa12c3011619508e051811f035d50861cb829102b94ece1bc93b2a83f37646b580d51c1d08fe002823ea83b001400180caa8374e5460f5419806601ca064c015001e03228f3c38306060aac8f340fb81f6505e33a82b2a82b0aac9f9c38323cd4d8e05f93f2a14b0e143499363214a47322ebc5d70d19500e2b5811f28051f1e3e38beea1cf15dc8734d3d86e634f2a09c2131ea92ef62b4837301462ef2a08c38526c5333e1c48ccea81f411c9e952098606482286bc57721ad50368cb9213217e07c48c8936ea817003c09c5409870a05049a1d3430379501e0ef8ea285830d741605405807a0972a01c0a503611f0693887c0a7fb1a5c9fe54018d2e12f428353ff8d2e1a748fd53fd8d3a49da9fdc7270ea24b829fcc23105324d3a9fbc23106c61bb2795c36d1e5531de31c8c76a5c30aac18292e0a7eb10b487a53f38c8a4f4a9f8c10305814ab69568ca2a7df0c0465f53b386024eca9f6c015001e03329e7c69b279d4fae18282f6a7d3022c12e51a9870246a29f3c71d0e0e4c8a9f2c10309c9407e80f8bf8a7c70aac38f53e186ca041c3a58bf8a7bf19dc25f82b2a7bb1c5c7e993baa7b70e2c94a4cc78716331a853c38526c61a4c0a290a69c83137c270868707b536fe7208f8301b636fa825cfd30fda412a9ecc30505794abe1b092aea54f0a7c95353d78e324e9a9eac30f23b62fe28ecc38f23b14f4e21f849d09214f4606681cea77b05149de53cf8a2e435a9e6c38f27970dac1d753c98d261ec29e3c68f0f614f160a18170a787043c6e8527d817a49f29e0c5f50b7d4efe15b8ec6980f301c38d5119806e4462141c379176502161418084a77b0e1434990a717dd4eee1c58ca2a773097c01c93b78baa07ba9d1c093274509f601981ee84f309f41958278a23b12b488e53b5a6e2155483f53b3a7561ec29d8c1dd04c14ebe2fb8d0ca75b47349d5d273073d4ea634386c0a74f0d9408781a6a74b0de41d153a383be37c485f8f2ea0970e2c8254c638706318a9d0c1490565451602091448e971c6c3a582bca73f01a45cc51e7828e0bdc8f381bca73b1d2c393539b809a03329ccc52f0d7d4e5e181830715e5) (q (ReplayFast.packedGroup 6 0x175464b47778c2e334a3bac2d1264a1a3233ecb83044a32d22f6c5ed18e2088c63645ed8422083464e418798ea08346504181830251440c38c248b9b15fc3dc85c18e1a4d8a0c3c223184106060c08c4d0d5a3f3c1f08d1d0bd234740c38b7d19c213fc2a4855700660ec426e8d210b822fdc87982cf0306502a2e0c5c50eed061e6708d1d0b8a13fc2a4855708720ec426e8d21030e1ddc5fb418780660b3c0c19395027106067e783e1187a06040c38d1d182210e20c3c181187a17b47e784ff0d6610b43ba85c117022e242e286090f9a1f2c816908f29c201245ab8b5921ca061c8b484c30cf9170661e81810eea17b47e784ff0b9a43940c385c1188245843e687cb205a423c8718049098645a460145cd987a06043ba86b31f9e13fc3eb8d2b17f617343358ade8faf1acc2f685c522c21f3481684ff044a1f5c1e68cba8faf08945f54775885a3f3c6728b71044a32820c0cc3d22f630ac3598fcf29be06043ba84c322d21f5c625516189fe18223ebc4c517c91dd63ba85c51f9e537c0c091610d6617b427f85490aae19f487284e529da2e245ab87778eee0f3233ec4ff0b4a45bc33e8b890426324a33ec5c50cd618243e687db0cf91dd67e794df030245843598d2b1702173433594e50eea1f5ca75867ca9db273c0328962a9d7130c262916917f553962e684ff079a438c5fd84c322d1537e62084ff0bda171430487cb211e0124601477f8efe01228bdcfcf1a3a30f46088b7d96fa08946564c3da2f630f2a6bc02b175945ee8bd9450890f121c3ae54519f9e31028bdd17b0b8a17b47e784ff0c121f2c847804925da4584601517b9f9e33946608223194130460198ce10b8a17b427f85490aae0ec426e8d210c121f343e5902d211e53840248bf718220b3ca6b5161806610b486a50e5807a45827e7c6170c16175427f86c90d8e075446185be992f183c2df4adf879a131487244ff992e13fc8a283f709f62e1486f8c3c89ff2b7c27f8cf398622d741fe8c2a88e7156c2a48475048e11ca5c2c3430a920d442ab868b170a138264bcc971881332ea6f8b7507f62dc264bc4ff15be30c42018b5c95bf13fc1fb803328a22b7c9db9145192e33e4679807b00a231ec0c482111989325e56f914500664edca28805107ee01ec61583fb196234740c494e4981712045ef4adf87ee2b7c03d4bc9a2f62f7256fd451009e014400984ff0d921b1c0ea8bc918f6302c56f8cf90baa16fc2f982f11a052b7ea2884ff00a231ec1088cc503122b7a5e4d45100a22f241fd8ccb05fe08441a18351190631d40c28c9699970d0c1a88adf031206146608c9789aa0b7256fc4ff07ee15242ab8cf3199613ec1d88ade97935144026804f00a23f3c62085f30be20c645e48cb909162f125e4cbc9182e122c5dd4bc9992e2f041048bc8992f53ac63882ed192d53ae245820919a15396643820919993f3e1a5835528a20134028828900261b2436381d50b7e17540f28cb11f9e24a2a28c3f728a1538e1aa834303d207bc2ed826289ff0fdc27f945329c513fe27f93c129ca3394a74d3c103aa1784a0f94e7990e082c65854e589fe0fdc112821329ca40ec63a54e583aa1784a0f8c6ca9c7075427f8b710bc22e2ea0f8b6527822e2c5c044ffa9c610240ea84ff283e0fdca29915196ca2e2e1068b6889ff538c20483f722a2017402f805316b22d945be82f109fe2e2aa71cc41278307542ea93c089ff1b1c36285ff09fd507e36486c7077e507a8b4c03d22d153861fd83cca2f701041aa834322f627cc13153c18d921b1c1df93c089ff13fc35154df8806102466b54dd8a024622a6dc69d0a0d33ce67983fb19c153663db8262a9af05dc85854d38d921b1c0ea83bd0bc216fa6f0ccf919ca0ff45c04d318cb634c42578de09a63534c25780b11a62535c25780b11bb212bc058820d1bad535e25884af01623764a6a82191ba953560289450a9a712bc0588dd9044a12bc32d8de181623782a68c5dd1fad533e37091f6a99b0c5c84a54cb86da06baa64ccb3043e084c7505341871241ec322872b2681531e3708ba720e64e92a62c109180e4c72a61c6390cc953061be9076a97f02f42519442a71f0e4436d50ef8ae60e3c0e54fdd828241f41828d2c9f630b449c74faf809e00c487745038a06470a6c4cdc91f5e10047d847d59fba083c1018d888c53080c7aa45ef809a01d2025c5ef009500ae229802b0faa18a21d0c30d0741447e88f8fbca97b158c90154bb85420e7aa23d44723ed4f5e9eb839ea97315342c554b78ace13729c3c00f270d52c62b094b0a96b0694a59d0290afd52c626e854d0b1d52be881857ea1cf0e3c87354ad82820e0c92154ab8aca06da7ebc5610a263f5aa54c31b2669529e5fc877b172d4ef615593bca94b0e4c2bc91390396052484554a3872a1b62a50c5f507d9527e06191c49ef30d940d34f739ef210242018f72a93b07a40f580030b4a13627cac3611f2947761c181be87530db41d44117822e4772635c23b18d547061c491c08a531584294435386a601fc312834104c51d661c08758978f0d8c5e344ed871613b25e1c367178551be1b89131250a0b82963d46b28dd477e8ef85809f2b0d9c5514a6597de29921f9c5370a460fca7bdc319258d3dd608a8f949b373dd46cd83fd1ef5526e1be8b969287250c48d54978f76) (ReplayFast.packedGroup 6 0x31ea036c273004a2f7431283550686098c23c94d30bfa113c241806c84e700945ee862506aa0d0c131827308e611e6012914500820ef41a8855703aa11e2139c4ff04e633fa27fc025082a514a139c625004a2f741aa834304c600941398415228a01041de83510aae07542428bd108f30134040909b00e641641339085020109cea298272889f009402294d3228a4f042f8844f085613ec03d8129170911ce2418c0a889f2dd4226c481170d0f2e82e914486af439487d42d7a1ca138212dc06306aa0d5c1a592ed044a5222123cb6f0c41061e2408d28808b189424b802529a601149e081818bf6198a022c045189212046184045804a534c2fe85f1008900960c08497004a018c23c93c1030e180c02f903b2066147c21e4187804a11e49e0804585ae539a012c181092e11cc01284ff06aa0d0c0ea81870baa4f0466b8b750066460c9db824719f6098c226804519fe2df412d40458d921b1c2f880450b7d091e01293c119ae17540c0849708e613fc36486c70d8a07541238657174a33fc2278d05008a16fc2f9860d10a6340a0c3c18708f1096e2428bd0830f075412d83cb030e2e0c2ed941f22a1074e1068b64830f061c62283bf0d921b1c0ea85db283e16fc2fd8cb9041a323a0c3c1d503a633a42ed941f030d074e27f85e70302171430487cd205a40440298033077e125c23981d503a6091c2ed941f0df9074e1a185491762074c2428bda8797096c1df8181092e11cc27f86c906aa1b1c1a581d51a4a33945c082470bb62eb4a0f85bf1962113c64385fb1a520a2c1368ad7083a347212dc25b188230ac8158181089a00cc31283bf092e11cc27f86c90d8e075433185fb0b7e177c1e58c831926014c2a48557083a43d45f484e5224d0f2e029820d04223274656841d0527062403c425b87962e020e9c081213a01cc00f81131f7d060601284ff186a060414981d304b633e46728b810b9630843f494d70b35096e9e08b75085e196c1398cfe83a70a4c61a8181004a13fc36486c70a92155c0ea867d19ae33e41da85cb0baa1dd48b1825b17e2139468083cd098a1dbc0e988d70b7d074e2f285f10be617dc67f8d0318f6186433581d30dcd1dd60128cc5004a0884652467d85264f04658820b2056321a125c04f04950f2e5b4902b0795166e20c911718910b5e11294868527166c610425b8d8e177c16b825a84e700cc31f84ff06aa15441a594d524fe01dc63d8bd10526013c139893d039e02f4524459b986a11e42cd8479044a08348158b6488f300946184181804a13fc23c8cd719f6176c652865d19f219f45ba803303de0ad41118cc507620b3c680818117e119f632e8cf90b870894652447983aa4f0423c8d250bb6507c6588c8704162e042cdc41928a511e60ea8479283e176c81d84190cf911e661083cb841a307212dc6b30ee906062e283cd04b640b42cd913a804b06045ac80250796342c23c8d130b8613fc12385db19520894111820d16f2332463f8033221e4394a718d1716e22fd22e1c1810796198c012818116b20f2c68585c50bd213fc6548225041a2de463f910f0bfa345c8b7877f181d11e6654822504462de41d88cc8879700940c08b57030200941e586571a22122c5ea93af004a060468983cb0cae34446548b5909fe0d541a585490aae31fc145826d041233248b18bf509ca131456c888f0f950f2e0c08665004a06042ea84ff0d920d543638343069607542f885bf0016452465482631a320f2c66483ab073a185c45243cb804a2d640c085490aae458c7d88bf509ca344c26288d6804b2d640c0847309fe1b2436381d5004a0f2c2ea85f108f216fc005914903de195c1aa834304c6170c22680448b87002c2a48cb515be1fbc645820b17064bc47f9909c87972d641e5844d089e170c69282471759170e0128b590796113c3bc85c3048e1f5a2e1c02516b20f2c22785c2879700941e58b55048e2eb42418779171d2d56012818107c22d54658848317b21fbc643820b04122e04666804d28322f3464c4b55804a0f2c2e1c779090617a427f8bdb00da2f142fe822516aa443c8b78be11776170c024477983020f843f786fd00722e24636822504462d943bc8c70971300e40c083e1042608341088b69193a1de60268beb28311bf65cf820d17350f2e1e581810cd10f2e5ac8483004a13fc2ed83cb19621bf45ec87ef190d1bf65ac818108e615242ab820b04122e0466683b121ca34ac2728bfb098a2cfa036cbd9178a08345e0402596b2060423984ff0d92075424080251a5e091c2ed863d176a113c0368d29079717a4801406d8d8e011430591fa808b185c45a402589022d6427f85cb089a2e245c38045004a0f2c3bc902d0dfa1f345ef8cb901ce0884105806d19a2323c8b1912117fa059460b4bdf9a5217a489f4b898c4a12040c084730cc600cc1aa834323064edc2418bdf04c62df602680330a9242747f9941896e30ad48da4b598302336c5c48ce516e233a432b8b5896e3060466d8b5916fa18945c48ce50baa075436386c90be216fc00581ef03da1fbc63a8479030211cc1aa85491942082c5b894191fe645ca5bec18116fa336a5f5c077179b06242194b898302336c240848319d62f343f7818696fb120c5e64b59890233aa5abc6af1a0d1f2e36486c703aa1f2a56fc48317b51f5e2418b8e8f97))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1de8c1f008a196c25686590caa2fa4461881b00ee0604151888706d608cca6681ef04bd011660f8bd1020a2fa42a586170cd218e400585ab03da3aa444381df008a0c5c450454b9862041460f8be917a2004c00583c1077a230c373884f238e20dc03c806b0a9615fc6d786570d5e1eec99784771b7a1c2446b808b098a0692618c105183e2fa4612c5b90b66091c32a4c1f97a2041431f88ed070a304a5f4c8ed0dc222c25e5c37b07492ab61df83bd179521ae6658de090cb495c5f94861804a0d541a1825e90b740240df4825868a4d5a40ac3612981202ea5993a6900b0e44912454b877e0ef42a58dbb07f61dbe2018dae8a230efc1de8ef91dda0ff46b9410590c214440828865102a144443080130032032c439876f077e0f8c70980bd10351dbe3b7837d11862f4440d8aad017a018c1538b988edf14dc461454b877e0ef47cc85e51f511446430801d002600642888be902b2032c2a5886b10162014412876f10b6302e05f88bd853e383a3b7c8770d5a0c243b78e6a90172fa400c80130196144400e8159028e0efc7378e05091602f40618e770c9e202a435cbe910c2144440ac81510d61ff62518777817a0df45ec81be8a972fa428886e70a961ddc45e87fd10d51dde2888be910e6007400981590032032c3bb47fd895a302a3bbce731c2e050c05e87fc8a971b9c009801917d2032c70b87770a96203a60ec47f0eb51c4698e81090e2104162918104982f15fc608c78b0f7d1bf61df83bd11ba230c1f186fd1dd5303e1f1848c9817233c41b849b10c22374601cbd929352e2e1ca8b8a97fb41cc1d14bf7a8b61eea5e5cbcb16b522262bf9029263921e62a184e480db0e5c148404580da0112430c5b30026006440d88650196218443c88892082216c14e80bf1a8921e60098019019602f4009888907224f2c43c8e0e9113193c43b9043051921e6151829d10f1218643280190026032c4308bd117d6222432785b300262fd626c828c97d72f6483d4be9803a004c00c857917420e5ca1093d090cb00644324be1817e4f4a5efc10d1fb92f6e2bf902917f12f66391857e97ab0db487b4bd18946206a5e6c387294d05d6182817497931aac3344bc5828a53125e0c369072248525ddc30b03be0aac9f04bb58e2e2ec67e9907c97031a2c2978c6090cb15e45c043c3877e0f0c291857710c92eb61bd839e8f3f077c1508f2e89974e9c3cf84ca955b185c556451185220e5c1df801d00260f0c2ba869b02ae14425d2c297173f08c40618d3e97371dec9d34b8f8c2e01e25c5c64f051d2e26447815c90fb0da443e4b87872e497a5c2cedd1ada100c7714b8387fa35da5c0cba116fb0e5c66148c78e32069a44ac29d112921f61c792149087210c45a809910f920b6463810910592de69e9870d0e2d2dc6254858296d30424a5a44ed887e127427646efa03a1bbc5ad4b658dce164c25888c296b31a343604b57817a38125aac21904023d8216bc2d71ef92b7e2b78508914b004c0058078911f0e3c8ba4865829e14221cec39d1d95214e76d839d1d911f5e2b987cb8aca163a3bfc39324bd1de62a18fbe8dcf002c00983f700ee1b9a16ec2dd1eed1dd688184c88edf05040a2886a8dfb235c1e388ce820b15d408246e7877e0ef433eceef1df60ff46ba46638a46432230cc38328a9180e2408f1c8bdb158c934454b817a219204dc19b108612c42a9854b0135179e2f383cb1e29179e1df83bd1dee0fe478145e5881236d22e1c36929990f2e1e58f0c8b370e4c0e54105877e0f0c08244ff812a469a26ac71b0f3a132223cc369075d11ce1bf83a2889f125c3bb444d972a3ffa1e5cc4f0b0e16246288ffe85bb0ff47be42d79f1213bc74542b98d56371a088c4c5079a0ae4088427382fa307a12dcdc11b0e08646ce424786da46ba0e9c5730b1d061e7678d7501b6385a0c0cf731b2d04a67878f0507fe3bea047c4831c3d01b610c8045043a3d9a022cf93042a3e02012c06d008a341c0478025228a04a434581808253009403681290bc243942a4855709c213ec0c0c4ad0c4104a6012808f08461094976408f804a0d0c2f08bdd06aa023ca6c406d80da011461a406d97920092022c025228a0d0c1a8806d008a04a421484d509ae060416e412982520094a69818703a618042f641d3830e01140948607079600920c3c04500da00942f085490aae0ec416b4045804a18842f0806d03c201145ee86391a3d04a60368045004a17845ee85490aae04a421584291a4a061c1d890e509c218e4310418780da0094094842b196213fc67c85e1077a1b243638ccd0412321c8498186825301b4012914509f6074c123812900f5091e1a183510d160b720e9c02509f6414c03685e10aae0ec487290fb0303062403d406d804a01b40c081d329d20094a698cf90bee32941058c7a83a7060403685c3004a45140c081d50bc2507c303825a8303009403685e103aa2e2c5ba406d892e1b2401283bd0d8e1784036909329a617dc333406d804a534c03683e1008a125c5ee81810be2349431c824720a50606022802517ba12046978d290c2e18e4829406d8c0e00948a2825b22a1011624b802529a61894022844f00da06045ba8045089e01b45c08b6903a6011403680250bc20ef436486c721261132036c44f004a534c27f82730bfa01b467c8ca5041a) (ReplayFast.packedGroup 6 0x27e2674cce91abe3a4c0b58e4699d333a46a881691cbd33a60b381651b4922c614788b10511339624d892292cb00a44b24ce1851e4da44734cdb801a000c056488b911606f266bcb8120a63dea669c3931fcd2de65bc888099a312841f18492999b436c38b4ccb9946128c9584cc989561612663c4a9298132ee14f8f3496fb15e45be4cb98d32194ca514cb58726321a658c43f093a1c1c3c586f301d6115c2478063078a0f8421c4cad852e4242654c535090d32969dd87230905328692880ee89db06642764c9d9fb24be445c47f1897e054c28546cf8d8611fc240875b0fe21b3a129c09304a63e8264bc6e10c79132e37084ca99270c640c74c8f8ae24e3a463c361118e11ca3b6c5730ed932363228c12991715d436b4c878ae63f9c00581ca99070df463fcd2d037931eea4f907a89970dfc5c844878aca480a12cc10f0995095e12b825906b10ba617682e91ea50bae74782eb1d010ade15b84868bd301c4037801e8b8b17a42e283fb0c1131d60408037001531c67ec833b036931b65ee936e8cdf01641f744d18cde13443464c618c2e1ada62ec6c5072e4002626c4b509e5312e8d185271f693126a27857e8017002c7ed4c4780165292622c00b21cd30c600591349853002ca404c1f801651b25f4c00b28dd2f46005928484df002c1374bbf80163afa5b2c00b22612d8e005939284cf002c1334aad80164ff24dfc00b27fd23b60058c8c8f67002c3d948e78016422a46ec00b1c4d23260058d149187002c7f8445f8016117a45cc00b177d11b6005846c9163002c5b148a5801647ea439c00b185120de0058c46905b002c93641278016049a415c00b24ed206e0059038901f002c84b45bf801616fa00fc00b003d1be62ba869b0dad1b9e01a83d88bcf1dac2d5c301274914461848cc6890f059c4c58147137d120e2518582889f0df41b081a90e12418494443cb896e144c26e41a5821206921e1ce6b1ada05947254105800e433204dced1013635dc1058ebc813708941068d6880330c3415083a6801700644738105001500868e08fd120f5004e15383a68017002c010853700261ee400c88e70b5623b4370844e80430084461401391da3f4c00993bb1035004e009887280430064473800b0dce148c0104045854a45da009c01300160f0c00c88e7004300845f488ed0b021ee43f68bef11b9007636184b50afa1ee43f687a10da21b3c278832d090d004e009800a8033203c0054013820a307a005c0210796002c61888e680172d94009800b003215242a8853100ea2ab4461401996ca004c0058019003a15842b185890aca14c428d848300ea20b424c851080332d9400980190b0e15cc0658044803b2d947ff8591033622944648aad0a62007445c809b0df220aa1e5c83711ce2d941e585e7106e239c5b285311161179e41b85e711cd22c625088c2906f00844588bd110360a9c41b8fb70ed21e545d34c258b0a1ee43f691c0910f2e9c8398472889f113c2c1484f854e41d231ec35d061e0e8a2d9c64523bd16ae01088b0890b15c436b448396ca14c4461447386c211ca022c483008a1212135c0b704d5152e03280ee84d709ac7694021a38e002c2d5807d062e07bc00980730b660084820863d0c2e152c6c5463d802616cc01090410b56002c03e831703de230c612908c8b97050430c4021a3a200822dcd2510afd008601091c70b96125c41b881b109e221c1e0cfa101260efe38e870724cd0ef61b3931c8043471c2e584970042239c1df801300160ef42dc856b095a206c03a88c30afe1efc443870707821974151818087830f041de847b0116493a2dcc5b90b5618f401085cb008a30d667a84b2984b1ad43734b9387162e5a45ac06505462e62452c013001610b403a486b9e5221ac10a821904023d6a435cc3504063d3a421c6170d7d10be21780768db30664361838b267917b61c886d88b97172c0228ce6890b1214784848b1c29120e02284850902120c70e45cb8042239c02285ab0026002c46186e7238e199c41b86b503da01e4035849f077e0ef46cd8ea9042a3692015c5cb005500860108b650b1222d2226c3ff081636b2010cb6510d6161c2f68019001612bc05680210962125c29a88a5089a2ab44214485808a0efc77c8e13090a3bfa435c04510d62d92556c3bf077a33cc5568ffe803b2d9400e800b0a6a149c09a45ed833617b47ff8b650b0e22d6022886b8cce1bf635a807c8bdb0db41a583ae808b01144738b650a3614c461283bf003a004c41b88c311ba17b42b9887302b222d22f6c8c3008a239c2f6856503363ffc2c883bf0026002c1de865b00ea21aa2f6c6fd008a239c25785ed0c720ef41e0856318ba11d2464c52716c922d60a183e31cdd008600980211ffe0d0c1aa8845804a097237ecb93008a239c5b2851b0a4e1bf2416d311077e211446488b5105a0f8c7274b93808a2e4a61ecf231e5e082c6c14c359e96081c7b54c25808a307e473880f8a6a2d922f3cb650bce14c44074b9391ce14c45b2444d96ca37742c4858717261132022c0451862307a022d1c700892286a078ca2808b011445081051849228641b884f17b646cc45048cf8dc24bba022c0450936233a618c10517d12f4608288ec91af3ce47a4820d1e59225692b8bf88caf15ec259454b912a206a022c1050b7216cc2d583bf0026)) (q (ReplayFast.packedGroup 6 0x122a047ced7011e3c043ef8d7d20ae108a047c2171c3e023c7478f0a811f085c0474e8f8cb6122e2458f1c842f085c02680571afa180e761820b1dad085e10b8eaf00823c4c2138ed721c23b0c104820b0c053a1e1048ee68c0735f4149c2931dcd108e1058ec2842f3b5c3018f0b0846085c6be803524fd180e1008ec31dae085c6be87df0fde180c780420184023b5a741c6b51e25397e3578f1e9c9718449d44e4781061174835477d895e164a231c3db07ba118c22d84cd0abd0f3616891548763001c001815c809301243be83cc86af0ec41ab4e278dc2272270ed25d17f1386e2b3928b27c938361b09074918f0c044634df18d164cd466b4ca7870237c2474c4a311d131762b38ca684af009412b48c98af23172348c19d0d21179620285e484970c149de40318062092a3f8c5770fe11b7e1ca86de879715841e545d5868e232213ec5d504f932063198c809c170e047f54dfba5f24202172c32105c931be65b8c6e9be30a6c8df4c59a8b23162614c371185137a61a294849bcf0d749d94de1804a4bf2397c3890e5d37761c48fde96bf14bc5af4ddb87ca512a165c0250595375e1c192e091930d544644dd58f723f4c93e404586fa01126dec3910521363e8d590ec9b1b08cc63b481d853220725fecbfd0b0134be86d87b89a270864758426d872a0d62135c26b1da638741368e0c91af075c46b8d131eaa081c7c64d13840208647b14d0183ae075461e8201042e363240ac37d27de318a2d6c36106fa20541d280d9223507660eb81d90b5933ee1b0911e9863128c79a48e9853202fc3e1488386fe220a469c3651101225e1818307112d232e0eb81d51bca37a41018df091071b8483b487f89824652425c4cd0fcd209e32c828c903b492c05d9008902f363c1038db88b5b0e5467d42db83b607541b782d8849323a428d85ad103a23a42b7884b073600240ea8017104e0b6c1b7881706f2220c5db88cb0166519c04c83091bf62f0c1248de6902f207441945bd8ade004400d806d02ae142c28685451a2916b617f884b06c20de42d6839f0b770a9c40b45ad8736209c40e88e909d2212c1b087630e1216b43458d2e8b5b234c98f88328a2716ec2da85ad0b7a15841e58513096230c240ec8e91b7a23a41cd88270632075428e856f109607642c9858f176e344c2a2938d0a0e1a3c34d8dd5200e004400b80cb271a375c40e887f1a012076400881d2682201a43fc093012a21fa6ebc1d7051937560eb81d50cb621aa6dec14f1a3136d61f18ea68d670b8435982d891d30e6c47488269b374b7c0b848e991b223a44258d9b06de0bc4437943106c207640ea93e90351366e47488831b3615c44258009002e36d44198535176e232c05980991bb136d60b188e91106366c46c8011003605746d7c1451cd1366e14b8d97112123a61838d9b0736209c18c85b50b7a1a8c77388d90d2623a26cdc5b50b7a1a8c00d801102ba236447488330d264bea6cbc571246d360e14b839e85e306741784d7b862a4ddc9104d698e2e2fca6a2c13f09e534fe14b8bc28a2715bc289858a9a5f212c46c92a91fad34b63568b6a9a571b844744d298126068a178c6c5072e403a175c7690f2a120a174cd2905d20bac74342e985e20ba47a54d299ede0ba4747462983ae075479c86291ee1349614a81f503be3c82690c6450186486238fc71f2349329e2568ca69a3f07d47414b8fa2863c9a46bc1d703aa235a45fcd95040a3d2a44cc1d503ae42340048011113222fc7598a7f040a0c6c30b80791ad522fe0eb80090022080410a82171ad23ad418d8b8e913307540eb908d001200447508ea30416359c30b91c700f113160eb81d51d823b541008eac84b312d412c442f885e16b40048011003616f485c80751a3e149c346813907ba22fc2628899102d347e2d680090b2612bc68983db0cfa22fa413c817217216b4004842f104e149c1ee801b027216f4346801100ea22fc262889980ce20ca262c1d51ade35248608d7b098a2262413c009002242e403a85bb0b6a16b42de8593095e344c618867d104e228c15390169a3315cc0088017224a1bbe0e58393019910be217831b1a3e14d42c9881700120764008801b03b6075400b90b9095e344c03b80ad0dde34842a285430a9234640c68d250cba1aac130850706ea05841ac81c31b9934960eb81d51a39348600485350b2612bc2d690b907b6004403b842f1a3e075c00d81d503a646c40b0818d027652c43588d1c885f347c29a8593102e00240088017085e074c85c84af019601dc0568dcc885f14d42c985ad001200442de85611a321a340ca842f0d81347e40b8011002e14d42b281d30196164c0eb800903aa42e425780771a3a19746e680af06e651f268ed4c919663af41028eaa9a33002400d85610aca04ea68bc69327e53456689858a99cf12c46734d138b6a0044258904c99eb1a4c67a4c838286320a688c3112739342e77d8f1309de39ca269c4d31e7d341e1b293d49a0b15d49e74d03853e4f5a16dc0090036076c0ea82db05b21a2c09a4857817e02f442b4cf9a09a143253fca7f19f134060eb81d51baa375c1018dda99ff0df4a1440d18532034267dc64f05150936705824d1c3533e60eb81d51d4a3ad41008ec694ff075c0ea8a7f1d6533d615593ea99e70c04a0a46df8c9e1b7a675c097012a) (q (ReplayFast.packedGroup 6 0x14c03a4b65877222340618c1b236223425b1c8ad027a526a5aac361061e44045fc4aff818623b257dc84d11aa135441a4aad828a379a53fc56506e63f140048fbe943f14c490144d5876a0eec08484d5263d282624e84fe939f040c04593b4937f20fc3d184f290a321d4795885092ff158c2fe49658ae615942c844ff876a0ee427f92a291db0edc1dc9049037d239e7dc80b28f5b1eb422b48d983320eec1dc85410e5a06f246bc709263d232e39386f11159230e2218126917322b43d5872d033220fc1978b96915b0eec1db814309e522ae24b8592915315dc8e7417580ca05d2453c0bf06f6128c83b84830646481c3dc48a58f2a15fa451cb55171d22764af829d15a5226641589ac84ab3244097837126ce095416c4897805225d2448cf971b96083c7b14873a052234a437c29d1911217e1c081f5053a09d241fc3b907761d6a0d1d1db034520de30b84ad087920ce21f81bf0e4a1ca43c487070de6115c07583fd091d20b676d8ee307f63b723f2c0590fc91196232945890570e242518c8c903718e4810481586be220a2c6c96515fd04ce00f8133027202742c6480186e606d23d9c6930995074e29a81d28df71bec3d9897f021e273a3d9c107021a287a37dca091376042457d4009801231d22f4c0090bd118a60048cb48b7f002464345bd80123272005c009001516ee0048c468b6b00246224555801230a2289c00917d113160048b6488db00245b142678012099a22fc009155910be00489be885b0024476442380121eca178c00911cd0ba600488c285b7002422f42bb801222e212bc00908d9092600488a483b7002443941d7801220da0eac0091059049e0048126826b002441540d38012206a059c0090b7d007e004801e80f3095c0f6404998ba15549b8401b835e06c419d80178a86072a008c645173d002644c88ad0b7629fc069804903ae00440ea80090d36006c00b8d8b21e6060c28f831d05a61ada00dc69b085e146c18c85bc8013002453f831900f210bc216400994fe01240eb801103aa00246c588d721e642e4216400994fe034c059804903ae0024008801b03aa1ac435586b50c2e43cc98b842d0ade2edc2898157026a14342b28d1483b312c42c940d391b229fc05980d3085e1a04024831905fe040c0ec886f190620ca0ecc5b5002240cc0eb81d510be051c73e8e811d12081c0ed86171d19034e53f81d703aa423400bc0b30092075c00881d5002e185c8799317085a21bc0ec80d30df6030c44841db91460f8c45440b38092075c0ea80b30c5221ac0ed842d016a0e5c14886170cb6092418384231f5e4372124c5b5002240cc45588a31152127c9b641db809202cc0eb81d510d6002400d857303b6468c09a88a70fad076e40a88ac816702cc03c90dd1a3210b2059c01b002201240bc94210012416c18e857705a601e4216851b176e1f5c289813480f3340446b404983ae004400d81d51a56012403c842d01660cec148816102ba2dac0ed817d0d56362a0edc1d703aa21ac35282df112e3cbc15d8e5a81670764008801b05e2055c0b085230166225c7708011002e034c0eb81d502fa200437d40b383b6075418c82d880f30124008801b085e01e418c815702ba146c3eb8249115901e6217804903ae004400d81db03aa21ac16c82df05b60dc4357824900f22edc2b9856f02c101e60048017016620fc465404983aa075c84681d700921ad435482e88093075c0ea8e5d1e663d347458205040636747b480790d620fdc215841f1f0e3ddc7be80490d563e2215dc1d505be131415d889c898b075c7a882031ed901e6004801100f21ac418c889d05761312695c8d70c52340635a8f8a90af0d7444148078cba097a400c8571002030c4034c3d86ba1442453c0090022005c21786af0d6a307a0bdc17b1f852056217923104911b761ae88148aa70d242a986dc90f7077c99447d58faa3d7479e82051b5520fe43d883f0132229a471c56f0a362eda216c42d11c52d5e0a38e04917f15cc6cb8cc28fbf0f8c6b8477982862d5a30dc71d0e0e30c2301c7e70abd17f62b9848b895e1642216cd2b1159108e0eb81d5187a340445f43f397ba00f427142939db235fc1058ec4844722047d08aae842f2d144408a3084031b844bb4111a3c6441436b408f8cce186c334405f83c62f42028d0311ae63b34028805f04163ae2028d0311ae63b3410590e11d7101063bc81ca805b00b478c8ed7044a08346be8ec30082444478e80511e021074789405180821204785842d1e2501060168f190082085c6be4041805a3c6402084231d5d01060208ec300a200b478c80331dae088c7894041805a3c641068ed6805b0a4c76182011e261ad42fe8d7d1e26456473c83f31cae03cc0208ef5005a023c77381670222397a1f9c2931d86458c7438ed6811f3c4c1fb85fd1afa023c757803309163c0402985f507e601e2245c5fd1afa023c757803307ee010477a83f91e16196c93f848a8bfb0a4c301408f8526023a245c48b1c3d0a4e741914b052635f2211c2191dad0a4e77382211dad085e1128ed684030804757408f84023b0a020ced71e26085c70f8423009a17f47578041011e3c64214822384460a4a211c4231af917f604782191e31085e2118d7d0bfa0144815821709b117f60478f19041a3b0a211c08f044a3c6210bcf010bfa) (ReplayFast.packedGroup 6 0x22bc37088d510e223ac1f28b6b278e227a213c413076e0eec27986f10f7a160220fc3e5113d106e1db83bb09e61eac3968199037a0cbc3d2441586da0e3c2de41d183a2104e26a88e483a31e343c381d1098613a43d341d18d86130c27485a1076a0eec2ce85990b3e0edc1dc8863105e1e943cc84c9098e04340b381651e8e1b3433f87dd0fb61f4c3e68627083607441fb8609083e104420a84131b81107e20f8db7084e36e220fc42908563eaa0e8c4d5076e14e40e88fad1b6e00d48f541d183a237146e19087000647aa0e8c0532932074220dc4d5076a0edc20d85391f4e3e6c6d88053210d106e1da859d0b320edc1fb860908363e6c6d8841f1f49106e1da83b708363e3c35a8f9c8837107420d8db28f4f13541da83b7186e30b43d38c268f0f1e3424d87869023022c60b84568f0f1e1c1da83bb076e15fc3dc87bb0f8a1e84431879b0ed613cc19683250992059c45787af8dc20e8a3c3c7871e5621323c3c78710e11e363c3878c8f4f104429c47a3a26e12523c6c8eb10e20ed41dd83b716d61a3c27887a30f561e6c3aa84c9021a227c43e88af1742224c0a2830905f307d417c478787760ee40cc8143115a1eac378872d037a0cbc3d744d589aa1e343c388130f4e237c4248821191e0e4441847a790261e1c40884d521720ee43d388c510a2207c05e8c1a8f4f20443d384d490631ab48bc482190261e1c3c688df090e2122409c78d11b61e1c41088eb102613541da83bb076e323c34784f10f461e6c45c8835099248b4087889e90431e1c40884d51042204426a8813076e0ee45f3883b21dd208643a87a7a0e2211c64747878d86219c41888670d861e1c42e87a7037220843ffc4af23fd1e9e85c884109aa0ee441c886917ce1e9c05b87ff0de649ba42ec7870ac62174433478790221e1a434c4d507760edc41c8d4521dd1e1e26a83b507722334426918d1e56022c43884570332218c3c348678f1a236a408d0b91182125c43390f911d6125c43385910ae621a4408485d89aa204c1da83bb076e2172434c6c30b2215cc26a8813076a0eec1db91ff10d2208442ed12d020613243cc87a10d2613c2410c8391042066442e48698d8620c60cb8693105d204624b878d10d2204441848678ac612644664831a3fe20c2423c63f0d1e211a41dc13f016e20ea431c3bb07721b0c3ae4813902623548db88ea90bb050c3d2484787760edc1dc848d24c213c2417c3bb076e2fa2411c5870aca44b48c6819b0d8a41c472384ce9027135445588130ae63cac8d188469027204c45583bb076e20bc433883907ca0b2442e8823028a0e1467a902709e520be85c882f23fe125c43185650592489445d88b690c7125c45586c3076e0ee4431848f017a1ffa431c199107e1e42417c863102620bc0a1838b0b26149c45687ab0de21a4c3aa87f30daa33d4322889b0b862232417d23f105d218e24b838b10c62062409c8ab0f1a21244688f2b0a4e21a42c9838b092e218c40948ab9156471c26a48bb871a2d92455c4d5032e1b0c3c688ab11a220bc45d886721de04fc3d248bb8716232c5cb48ab8a4e468c2b988710b26125c40c838b188920461c588038d86050446c478d8a361e3426ac4d5115d1e362b787cb115620646de880321720ed41dc88bb17ce2f4c05b919f137e025422b878d0e161c84075930b102220d24dfc3b5076e21044108067171d22ee47586c3137e22ec41c49bf876a0eec1dc8197012a1eb2408c9bf00ce1ffc0848810937f210408488b691770e2c43147a587760edc4df45fd824e007c1ea84de827b051c631813d09e5135626a88cd0ac617f43d2851b0f4a14d43c147a591761df485c87a491771354401c56f176e23323d2c3b5076e3bec77784ff87da0fbc2d2800307b513563d284ff00da13fc26a8487100520f61ed83ca900713fc2b892372172200a406c05d20991e9627f8571246e42e43d2880309fe1354243480987da470c57d480390b220344018b63094e218c41c480390b2200c404849915fd1e9627f8571246e135485c8b6b0fae1a3c8e188bb07760edc1dc880d107a1ffc0cb84f119e21e9241ec3b716c620f414f8f7c901b203450488409177204c45d8b63109113fe27f84d5188e164c24b8c29103d311e26a837f0b26125c40c8c4590c621c2614c87506fa218a414c5ff219513fe2b984ff0ac213542c744ffa17220a461484ff101918a61b98fc5013a3efc0518628985320a426a87d710322d8c4264b8f9aea3bbc5c78efa91db4324284869d219513fe26a90b90fae164c420849709fd20a6475837f1052219c85c88b71022129c431c0bd11d920a647586c307760ee4414886303321d6c39293bb1031218e85c883910c62d8c401482990e223ac36183b507760ee40cc875d0f32132408184d5089242e41da8fc322d63bba26ac82909aa23aa42cc37b06fa21625f4c83f22d92d8e25384fe9053146c29a88290f052bee3258484917f43746fd8cb720d520a61cb90dd196e22fa3c1c83511b62d8c4384781a2ae132226ac81917d2149c29a86c3089242e41da83bb076e0ee426a8783105220d457d888500ce3f14206916b0f02309c3ae4829a172230226ad0b9092e129c4318829116e259426a88408f07025c15290b9106a230403383b5076e03c420687830e092fa629a851b106a2d8c46d4b8f806a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c32284a3017e1d1c29f875881a303445a64553854a1446251881481a303444b9883914ea2ca428889dd0c9e0e54362837d0aa621dc3478ca30e4e3f4c18481410c021d443b082f716162ecc1548ff5156d144653a80d112e62d3c59486e113ba210455b8511107e1ee47e98ba290832ca437089dd06be144241cc839165120fe1b08a2d1f8e2d0441dc4a90afd20e653a897315d220d605d829f242d039622785ad01ae0394a2140d181a22d323d3c2990021034606887a710630e34417c64f294643dc19f8821a3c2410c14547a794ea25cc3d380d090270a8ca0347a7848e47445168b4f156e0da69ee8fa081a325cc3d391d301a226544d989a5070e0a6460a88e9199627549a2898281a31e9c5ea80cf23a625cc40991d312e643dc1b4882101a2280c562882389462f6a410c9f5150a2a54925881f8ef62fe240cca2d15d223a455b481393d2292c4748a3c8f4f27745a7897314ea2ba466787270ea21ca43a1838b00fa0bfc3d34811828231223edc63920f11f4e25187ab81760e1c032829d17311e9e53a814112e62ba405d81f525aa217a0fcd22303f2016c89547a3a35a46342b2819b0d8a15c48388c8f21f2121c72388232436157a316c7ed0c591e0e1b8918b0aca33f463791248f03191424d91ba8eeb07d4183829b1e9500de1b786110d12079431b8261237251e4334803708ce427a3aac0c31c091c8624d8675887e41ec06186452389180699d907c8bff15940e945f98a4e2eda2f0c37f06be470414b8fca8b33126c32288ce8a8308cc1ca864f10ee40649aa86750c02092480644958186388220fc0c30827033c71043f59086185c334866d0cce17e412443f383d2465c1f943bba84e3a8a1dac11b26e10cd62ff83f483a312f4059413d83a204f4475432d8f7247ca09ec3b510e2104c19a813d060e0cb209ec3bb027a1f4a1ddc1d111d50ee62ee83d6876f1a2c9b041d188260cd40e883bb07721b0c0cb8f46866b0edc4758335238e107c39081d1106a2fe48d9889e883f07440cb83bb07721b0c2a04335866a22ba1dbc3b7066a1e9a1dbc3b50f02236a1dac1d1032e0edc1dc806d16d602d45d082db0d3218fc0ff861107ea0ed441f87910f450ed61da83b719aa33dc2f08c79040e317a1fad03307ea0164194433586f2104c370849508261b8419a87550b32235446d88350eea227c18c813d10e202d416d863f0d12107c24f933511811dd60e893a7021e1c6c3ce87748eab104c37088eb08261b8419a81d106c2236c41a83070b3e227c15587550d1e33cc4388ba111260a6c9d6475596d61e022cfc52f06322e047bd868b0bc21aec99a825719ae191c6408bdc866b1254475830902c607440cb83bb076e236c3c18b6b0d1e13c441781450f560cd43aa82f6892b125447544118d3a1a5c05942bb871e15dc3ed888e8357500c04f80a504ce167a096c30f19fd00260d5812d0822002415d80591151200e2bb81d5039d1f763458c9e8f4b185c35f845f20f116d6347938e814b027c052801e89a306cc19d925e884f00ec851441b8102063494d802f003d0f462bb83e5096e15a40cd841b266e3efc26f81b10d0e0cec1a183d109a2072c04181d4883715dc25b811b025a104460681d5003e0fa445444118aee12dc2b4819b03923f6463881d5069643fa0e8c1d111b621343ee87a50d86104443887a50716106c401883488230ed41db8577071e16d420a888f0396040c46a8009084e40946138c37082230b23eec41b0f4a104c45788350dc20c241964775876a0eec264441b8836471c457441b8f4a104c37086c3109a074446d877508360cb443882ff25911dd63708103024623541da83bb0eea16022dac577076a0edc447838f299602040e585b500763bbc2808eea8823104483647db8012072a3d2c1d111d61e943e9c8db0f4f36f445747a591b6125634d8575076e0ee491b86f916d6224c42c863f10e2030c24a9047037d1e660a785230242324a2ddc4bf02a6046489444d58c961be20e8c84d03a216ec26a478d86361e1e29b884289ab13541da83bb1032233447284a90f0e040c09188d5295e13223c3c4d511ca12a41da83b90f0e15fc3dd878908ae025c4428373035d1e1e26a88e509520ed41dc88108f0304f4438467f893615fa2ddc1d10cfe06e42dd82c908262064457837d0946311233fc5bb0592104c4388819115e06cca0190ed067a027c08b826721ba167447585991056224a2d0c1230366500c2d045bb882604f443888d510323d147e39403113e22141b1867f115e0a941bc830120ea0a0c2cc8761072e16ec39e874d1c16224a33fd4030ad60ed41dd83b7077244b48118103013e132413384a30f3244ac38680b7091d04f61dd83b70279189e94987b88c130a941be929522ed1686876833d013e045c133801f067614bc2cfd29b038d16761c982f1038d123615286dc8853128c2bf4427876a0eec1dc878083a3074441a441f876e0ee4246878f0afd106e1dd83b903323d1a0e8c1d110990cb61dd83b90b020cb43dc8327064a1d720e8c4130836074421388af11aa050c09f841f10e243742cc441f8852107a2ccc6e111d510a61ae830f065b0eec1dc8bfd065a0cbc7a34427828610a220dc41b109a109c214cf2b10e1109e21381d10826213420d842889870b9417b4429876e0eec27987ab0eaa) (ReplayFast.packedGroup 6 0x2d3c37082ed16e22d046c68a2d0b5a113a176c6e10f721f147e987ed0ed63eec8fb82ed074d06fe5a6897302de2ca430d82e914ea0df41198b8b016e06fc3928709107628b49518b410c72457443b8c690c22095a41dc3950d8a08cc0cd83730a820d62174c4a317422d3c370837f11422d049579077145a0d741748b0a8c3725cc5948ae906f6186c53a924b1fa61d8441d8a2d06c24ada41dc973169a2ca4574861b14ea20ec7e38b409077492c7e987b91075186e5748b4d12e6186c4238b4e8c37186c5a08fc7169a2ba44b980b50c7e128c05f803716160c0442c4037806e0b6a30dcae9169a25cc4558a2d012a186c95148ab95d22d344b98847169e229e0b783970af24a7486e86db161604fc3478de691433f1c5168361113f0de483b4893806a065241fccdb21351fee0fa8df482f715c41cb90dd235605ea22bc3c708ad1f46124935520191e8e1e9808b1c3506ae1b99422822f14bc0d9812321da0cf408b81aa8f070c6c1d4477b86d604f618d90948003000409e47058c9e0e541199355229d1b9643b864f0d321a5409a8c6b04ae165e30886608b17120c391935a8a4b07ec2d885a50d1a4c82261c53f22fd104e925827b8ef63e82115c2271b2505be4b980d104f605bc11583bf854e2ca2115c9dd053a2ba46cb8b4f095e091c4bf8a2d14ea4eec39287090b8622145858ab7020e0d94694416f92e603444ee827b08260efc5948d97095e2d3c1bf816f14ea02f465187290e0e168c85b8b3882df0efc594897301a22774209827b095e158c2b9839312ca162c51685310a4e14942618b39168e1c6c03385a302121c4c05b822b02dd14962b984af0bf225945a3931f14590efe4b980d113ba104c13d8d9712fe2d3c53a80bd27761c9439487090e0e168c59c8247145a170c30b853116160efc9d38b4688272ba44ee80d112e6104c1bd852514ea02ec2cb8b4f199e1ca47e987070e861d849a0922f0b461a3c1918b39073e14c430b82ff0d7d165e068920b04f51496574841304f6277406889730ae612bc5db8965145a02fc26185a30a622ce2261c7030e124c7c2fc8b4688272ba413d89dd12e6130c53a80bb08262d3c66787290e0e00442d18ab70fb62ce2209cb2908262ba44b984c314ea02ec13d844901a215ec36590710c7e1b9406787fb173e1f4455b85970c7238d2209c4c315d225cc53a80bb0825130e068897f04f725cc3d18b29054e27744b987a316522d04068852514ea0df413d8ae909862d3c24e80bd27762e6439480670de62ce444993d2898715c4919863f017a228213dc52514ea27744b987a316522d0406888ad01760df418481410383130c0e0868f0e523f4c24287430ec218fc13d44c386fa0c240a081c10e521c9c7e987430ea21d84261452593ba25cc3d18b291682034441f8525145a0d8495187090ec6365c5a7837f06120e7a292c83f072603442b989dd12e61e8c5948b410c521f5c4b28cd303962adc3c18497016e04fc04b8b0b01da0c3c3828713290605c459c810d0a4a2d1a41fc9730f462ca45a08ae9107e28b4951809527cd20fe57489dd12e62d040688965107e2d3c2588b39017e4d8c62185a2907f1f5c2b9819d0d8a0e5c89c90dd14fe330c8d58783000a00540438fc3099e04e23d1cb4113ba03444b987a3107e29d444f8a2d053a2ba46cb8b4f012a127405e806510d1227e4b987a3048e22aa41fc9730f460e3c1d7836b05462ada3d1cb4101a225cc41f8a75113e2ba43d18b4f048e28b404a884d893a02f442647a38f46229c516489f913e22b65a78ccf0e521bcc9b1489f8f46227c516483f968203444b98f2b17ce28b405b883f23a24cac55b483f81a243bc41f8be691570a7457448a7913e365c574489f812a4c8c05d932d0e01226e03392cc906702f424e8832912718fc67346298aca18a22d1c06725ad04f609e85a2800304f400046e9827a1ba2446c7e50ccd22162e1836b0c7208cc40d93b90cd121d6356807c90e30e4c0ce863906de08cc2e3914f19b2218405381db24c63382434c31510bb461c075484da0120c52424d16b20da3f0a068c0d1169920de1e7852b106d0bd61198373072606742e38cd905ea076c1478ce1018e0314424926290870bc49bd43ab81524ad2068c0d112e6210c1d58b2913ba213442e8b4e90cf0a7c45388638c7e02d242ec5791652277405a92370c7e2ba414f84a3017e0c2442cc57f06f61ee43e2873d0ed609ee965827a90a30a7c1bd823118ae2eca426c84715d2128c1c9837f0dc2205455b82331b1a2d045b892ef0f8a18fc3b59019051e325c02b80c516160bd45df88498a92155240ac2a51029211e370882a82bb498c0ae4843875603445948a2d12e6210c5a78ba112e6210c5a790dd072e15e465b8cc290870d8425182a711050eae1d58b4c90830aac8e64793a6c61e4c8e048398a560efe25683cf0cce193465743ab81a20efc4b989dd0af248dc795881906d60e3c1d582ff1e5628b42bc923715d22dac347847916160aac5fc91f523990efe4b989dd01a220e41df8f2b14590efe25185c316162fe438e878b077e0dac119901505fe0aac9f081dd04be09743128639011630145a043bf956e024c2e18b0b077e2fe241ccb4f01a225cc1c7887d10722c2a41fcae913ba25cca0d922325d120e69e58ab706c62ba414c82310712)) (q (ReplayFast.packedGroup 6 0x1a3c45c93ed1176533c1d0809d0ff2230446a876b06ba515a07bc78112ee03dc6328bbd0ad2147c3c08fc706e60f448548fbf02660fa42aa850d027e18644818925187a254a31ed07323e5186648f8959093618622aacc650d1e15521e8c0f70a3e0f422aac2c706fe533c3fc876b02a90b1e4ac838516f647ca0e1c49b11f903de3c080f70b021ee43e28fd30ed625dc0e1851f17221a3c09c813f1756249209cc50d184e0fa42aa880081ef1e044bb81390f022e442c0868f0f8a1dac07b81c392be0dfc0aac9030c7a254a07bc51f038603dc1a388c525ee075207bc51f03862b243f8857706e603dc0db85450a8e141c163815483871fc42bb8373039e14349238c27068e0fa424381b70112131209cc781038625dc28f837317221a3c3f88c2d159206bc09c89e9157d070e3c081c30d1e2e444bb49f586f227d20e1c5bb0aee147c1b992f7136630b456481c3173206ba616c50d184e0164614c48710012e461c28b90937f0dcc0908f75137d309e2a291528c77079485a919a8c6718ec31980b295ff2bfc00f4c1780f60182606c6550cc12fa622180d2977f4edc8a28438845708ac4484ad5854e0a7456a4baf817e2b525cec373175e31625ccc373033609745c7c02525a52bee1a3919a8edf36ec2f2876f1f310b1e0f18373260e0f9c6308689016608dc318826482ab05540ea880f011103de98385bb02aa2b241b9819b0256131440780890ab611148748359058e03dc132842f21d61af45c7904e9593027457d49c586120c044e249d586f2278431e89d515912cd625584a916692e3e307861501652e2e25e850a97030acc9414abf914e4fb455f4b65863a1aea5b1d27119012d7e25b846d08220f4ca5b4aff901e426257dc0a303a92bc6255945e958b40ec8be9018949715dc0628a4b05e12afe8838138950b20ac5694a4b897e465251ec09d11d528261538b9c8b570d742d548eb82a223aa4dfc1b7090f027424348afa97e2cb2456c3730a8a12fc4008fbf014604e23c0c781297e2cb43c094bf0f020e2c7e38ca31fa61ee45b88b1e8f0322b445787811f8e29bc4cb8b71132b1f143b589be915b22bc53187818f0222b44ca8a0925ee2c3a504c15313c22bbc501c48306120a7ca4649f586122ff24f4c03d0fc126561bc89e105d618f2456c78106e6265405192f7035e00f445687e113d122b67e383730fc222b24cac9950f0127a64e185810f8a1dac56389d5853e3eda4cacfc702a626544158ae0932b2dc43e2876b02a626544dfc3090025265641589b4915b0d741bf88ad132a26961878bfc932b20ac4d848ad86ba0dfc2548b7111061f1414f876b0c7a26d23c0cb2d0f023f1c1b9899501464bdc0d7803d0fc222b24cac781132901d603a90d5009a07224cac1531f8e0024456899510562b3a4cacfc7137e26544d249bf90562b324d9c34725f2203a4d2c4a30af6376c2598eed078e20ac56549958a3e185c7878ecf205e083475d41538aee0e4c7ec81cb02a60bc23c0c0090aee3f1c2c087bd0e2627245938b1f021a0c141c28171027e072c0e48393016e1e0456945218a424a5a4c1d25f06ee49940a78577035616ec7f9921f0a8a027400f805926a22e42457cfc711a222bc5318a6f14fa12a452c837f06ba0a9c83b48af837e22bc1538ed892c3329c577493b83ea0bca13bc32304ed24e625b856716bd1f460fa872e8d4312942be469f846615d41ca864f0dbe1a7c35087d091d7052c00f48e5884a137246fc49b12d9236e0a58113031d234697b88d091ab148446a48d9901e0d6246ac01f0bd248d2468c1211eea487c04e801f02a223362918c9291970e243c0400986e615a428b880100123efa462c09d0112151c4004555813a15523c9c793138d0806100895e91830a6c49c48bb86e6475a1d0c9770da21fd43fc87430ed60e8449c81f50c8a09e21d0c35d074122e649d89610f0225623fdcad3113a1fea040c523035649940a793030fe2432402c8545003e020440048b780b2007a457cb87165a3f1c58f879315a522b65788793157d22ae1b292ac914f003c00181389143095c32585ec9077418c0ba481983b61992315c49d2565186e18781070c55179e3838c2e8b83438414645ada23a317402494631185144612b94a2890f028c00f444f817e0d945bc43bf827e379a1dac4bb07690e9e086817082f70194188817282df05bc8e3817b077e25ca176c7c506ba179a0dfc39304660dcc0d580410b3a0bc413393091fb101060a48113008105ee0b791c7089e06fc55b816f12e62ca40bd8a7505da2d3c1d3836914590e9e1be8ab724622c2c9dd8fd30ec20c345d942ed92e62ca40bd8a75089e06fc55b816f1b2e2ba405d8487145a0bb45a094bd0a6649e459c417b837e2adc227816f12e605ec2ff8a2d074e14d4574859319a6125c95c417b889e05bc0df8ab712e6365c89c920b016e2d0424e87c302f628b2243c16f1952113e0b791c7169a06fc55b89731652113c2888b4e889f25cc0df8ab7090e2e8453a837d089e328a243c1bf12e620640df8ab715d20dec4b988a714ea492c227cfd3257906fe0df816f0a6a3b3a1d3cb4f0ae614d45db87d7168228b495185c10e2d05ee0bd848685db29d459483611b2e2ba41bd92ad12e50ba61b281a8837f06fc8e3816e837f2d340b789731652186c1748a75037e) (q (ReplayFast.packedGroup 6 0x1eec3848fbd02064a8c3dc870d0fda15dc009851f00a220b40a78473110612dc86c93710d1e533c583488389061eec38492a3160a00ac1bf8c130c7e185c8de4473a27202dc239482d89061f143b583611936270a3f8c051141911ce0a7869b192a4c0c31f83e10925004e009895f002611cc398c49f12cd1b7e5b181d48abb127c4a644f7861a4a1a239c01312a610d617685828027128c21a805100261554221855509ee52fc2c187c50ed627ac239830114b1110e2218b2c8aab145c25b85750d3634146458ff90a0d10d6251805100263c5429184351e1a15542c287bb0e1213dc46787310c7e52fc14f857b096618e44f5947f1f7a022c07082610aba403419d901929aa35fa2aeca45020e262227bd4bf14f910d60288523026e15ec62885750d360a4462784350dae396419d83470966196432d86fb04be098c78d84fb08ba11a477b84f707f63c0a2aac55d0887329453143a18a16141c0a891148027128c00941d58a2e1e0486b4013802612dc2bb819d00a2145c0ea814f0dbe4324454869d233241340068003088615ec25980ad01a9075625b85170aee06740ea83931fb22b1428383a10887159c5b18780874315ec1d041d580a2145c03684b70aee067462885550ace2d8c2af844319860cec1a3878121ae07541ea80a7280a137a3c0c5170d3a2d7a015cb0f16964e9c5184013894615ec00984b30c7201b42bb80511e2a148c0158b17165a1e04119839302a63f640538ac500f6098427d87f08f03148c44d88988057148c2bd84b30c7201b42bb878104660e4c0a98fd9014e2b1403d826109f600ac3f8c26d0c16196c693402b826e1bec59e8e551c9239346e8802b119d1e062c287c50ed6148c03689d5054e1cc6441885706c2283221dc4fb04c1004e028873100261e04028925f08751e060368b2d07262a12009c05100261cc629184348027014421d92650efe1b7c25f8051029e08fc09d85850f8a1dac009927f03211b7e0a7857711d91a862d885a50d3a1a3634686b681bb3e0c71b80dd1b4118565908af711a6286a21ac1371e1a10d472c45558aaa18544a5895711f2256448784a5112918561bc861512ce1a841b086df1a0e23f418084a516a61eba36fc8f70612531a350c90d11de1a7e187835d298d185648289171a0e25522aac5170aaa2bc42ae8b17070a160c3dc87bd0fda1c4c368868f21ae04fc30a89c917b62bd230aca0712fa0c14a41455d93962bdc44a8a1a8aab0de42aa855d0956160c3dd87c50e121dac30a92a306c2220c14f8ae08c2b261464b8a0c8abb3fdc2ae84a9287a28744e68af9053e2d522aec58311061eec14f8709135e27f45fc8ac08aab0de459a89c516a60e8c228c3611461004e17f8012887b22bc53e443b826e3944782843589561bea1e6c90f274e252a136c26d079a0fec5c143cd9dfa10246b8426d9dd63bc42018d6e84cb067c99941e7970a00d4416413395fe028400f40f788a2244c47f810712a101461b980f7026601442b48bbd024606dc04e88eb1a09055e362823304d904e61b9801f090e04e20a5c373090e203c09cc11f036d014607b81330af604e421a80508273148c1e6405181ee0a441a386f90c8e13540998b8706e61a7c06785230d3601442ba814b0272000c7e383d90aa9052e291837302a2052c243911521d650040448249016623ac0f38264826703dc0998156884f126c4b5415782ae014407b857506e61a6c36f806d09aa1be43238fc7084e151425e88ad1f7e092405986110d1251e435b851f20d9109e0678e210af6142c28f84b30aba127c786415780a203dc09f806d05220ddc7e3857b1e2a490c28f8921124612cc2528f0c80a303dc1b980510ad22ef46828133024623ac04e81b68267341428b869b0aea12dc283805d0ad231945de837302ae046c099415786e63efa028c0f706e60144213815102ad109e07b869b00a24c0c09c805900a6109c2bd8f7f086b3f1c25944278a4603dc1e6c69b06e64a5c09c81578296121c0d7814b170e0dcc08f88eb101e231434f80ce8273148c34d8575184e142c25f8c2880a315ec35087311f8e0144251861880a33f1c07b869b0aea0dcc09c83cd02ae06bc7df80a30a8a141c02e848700a2109c8ad86b680a31a6c2ba8507094601449ca843c82af15d434d81391f8e055c01f83df207e18541f4804f0875055e2ba869b027203d421a805d02ad10d60188434879b15d434d813906e6185c64586db0d6e1afc8678659068e0f3412f41398a1604e445645b78b6e2e04868473180da03da2dbc5b10b6e4342350c51f0af63f1c25183a189663c320aac61f010e111a07bc78112ee0e8407b87811f8e1fc40aa896b124a254c4b3835d0d42132e1bf87b90f8a1cc43b587ae82ab1fc41bf83a101ee1e047e3896b12ce1a843e284cb0ed61a3c04081548fe31e044af461989663c121d0c7811f8e03dc6328b9d074115564b7896b12ce0f1c2aa43a18af612cc1d04555894a3e7a1d0c96f12d6259c1e384a51f4503de3c089770f023f1c1d080f712be0dfc4b5895306ba18f4163c30d074503de07b851f0f023f1c1638555252e26fc2a2854312d624945e7832c8aab1a3ca6787f70f2a0f468f9896a858f03dc28f87811f8e0b1c3479297137e309c09f8618874303dc7e3878124be06fc93281ab130602041a38377016e) (ReplayFast.packedGroup 6 0x19142274009802e004c0048133031e0b0428b83b712722c5c03d93831c4d0b0600b8133094611740998017001218e40c78b270a2a286419c89c90a4621c416088828673128c4448b69064615fc04587b9229e1cf4569889d245d063e00b813309461b0c004863915ea0d5c25b85171f8e28640cb83651046272436f8a63071602f49dd854b0e4a1cac3848f7903520aac081808b067243ec117818e8dbf159c25b819d0aee053c36f4357802e2bd42518b270a2a202c50c418f8d0e1a0c0c780cf03b6195a0c7c517096e40d41ea90fb0d0e4264475818d031e1ac41ab8f3b1a35152e2568617223a0f3c9c48e148a2b3f1c0044469871622aa004c01700122c7c254813308bb298c5ec93ba8013004c00b8b1f0952002422e836f0266286404a85151c4e2da4593851708d208cc0a981e32626451a234c09508d1145600b8a19012a1dfc234cad326c622743cb870b186104ce00b8133165911760048017163e12a457a8a192966234a004c133002e128c00482f511a2117458f85cd15a5117625189cb175e15fc3df870715aa152a004c009094604cc00b8b2d164e2bd415f89c9037e0204160c68f0ff50afe086883b0afd04ce00b8575246e01b414886f91152033c15f8133094622b2099c639068e0cec2ba86c5095a196c45982631c32029c234846708ba384413283fb081204cc70980531a750afe00b857b094601b42ba9237019e22a470a84b30a3e22e200bc0130dc21454251877700261b8428a801711320afc1608517076e24e459e807b27062782160c0130dc2145400b8899057e21c457780bf053e0de4518836109462d2c44489e10a46220c347830710a90afe5188361094618e458788c1096e145c1608a7d251e1c9438487490352069c045810321f619ec18082ab27620afa160c5170ace12dc587819d0aee2d8c0ea8781029e0b0480f89e0918352cc01548999f8e005e28a80130dc22d1425480170eef1ddc53e40fb86fa226200bc0130a2a1b845a284a9002e4c1c07d8a312546025438e87070f1632ec22c8aef0c4a171c02840fb89521b8417a88d115de278414f857f01f61efa00bc0130dc21454587835d002e085c384876306f21bfe18082a7073d0b0658784b70556198c4f089c516ca041c33d82c0802f004c3708515161e0d745a2801706ee0e4c57788c106020a7c347839f01021d9c4f080fb8e0e0194644401786e6004c3708515161e15dc0ce8b450dfe1a3c21788c10466403412f88611592005c05180fb1496233e2d381ee91830c041bc835d15de0a7c05f8855873e25843b046ff8012004c3708515161e02044f0830f0aee12a45a5810d0afe1ef43898d9a8a2b1b142ba923709aa01b414886f9068a0cec1a3834906ee191c28a86391f8e1d7c37f930701ca226c3088afb03ca1a249408461a8f20b8418c948b08c11d7e23684f68dff1ff45398a59149e27ac1ae83011a05145637c86470c7e0a441bb869b00da13542ba92370dfe4c1c05982490c221a24a3c86b70a3e13dc28a46ff8dfe1d7c254843f017a215244cc29f11311d7e2548a59149e0d74180843f017e0a7c1cf875f09211bfe5708a6f160a4a3c14f86fe915f10fc0618854913332fc92546ff86ba4fba0d1c4b70a2e1bfa028c1db0b81004e00993070346014444c895e9137135441680b2913301444608f150a46147c44c889b115d1bde06186f6918301b445dc0cf11523882221c44312bd226644c89ca9173033c4548e16915f2b2c4158b18915b033c70a88a9817a02fc52345c18466453c8b9866119b61702028c05100264c1c0d1c5c703b6068c32bc6391902198430580b283474c1c2e381db1152195c0d148a99db2147c30b8f1b0cc210bc10c86bf0d6e0b4475841a38cce1994305824881cb0dbc7fd405180a2004c07281a31e2a147c2918517115201ec482896900d635fa454cba70f76240c4b788d71229125634486110d81068e03681a3019e242c24a89069107432425e814f0a1a309c31c83190d761afc34486170c16413c059800319020f7432d8fb8905b08dc8ae451587ae177462c44f78a2e1a6c35b86170aa911ce1f394da83474c1c1b0836f0d360a4464584d5068a0d1c1bb864701660794344919b25020b8404582ff0206068a072c0e509061f143b5836106f20a9c1d242eda59e466a072c051105a0bb4009805110e201b407242ed80a252fc4f58013260e014424187bb0f120dbc03680e504660e4c2e381db051e054c8b981e30c4a1f840458c0514490396518882b1409004e072895f01ca004c27b847305da47cc2c184970a2a25ac31c9361079e159c3438683249a239a369c43f0936123a27bc47300a20394369835d124a24544b793a70e121d8c27b46d380a2004c0728473122a01b44bb86170da61eec38493a712dd1b4e1bf91f30b06125c4b793a712d61c5c3f68e7f0da51856061944288e7254c072c01300a2039444188ad08e6286424187b90f763f4c38488d31ef2040c9b9935b14bd11ce00988ad0a2a12dc44180e500a2128c45484830f721eec3f6870d0e12234c7bc8bf902064dcc4e390c90d1e11cc9028614915b039444188a909061eec38493a7164d22a602880e51431220e0728af490af0a7c5e540e589460392416d4bf13d5039607282ed09051fc6153885681cb01443f88a0d01ca29623f8c7f10906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c129400984ee00242cc849f1665166613b86a10b321b8436b459984ee166457080210daf1b5c5a245998b3209dc53746d78c2e147c2ba869b0dae1adc35f84d50c8e111418e459984ee1a8438f82770d420024009806d0b311c7e370806d16891bf625188de8b33128c49f859911bd1bee1b08bfc8def126c24f8b108deb52b453146a18012185624d8b1e8b2b0d9c9f142778936002600482770b2a26d4527837d1021165656982778b2a002435086e104ee2fac53e42778c2a1be4184863f0afe1ee43e2873d0ed60dec14d81f504ee0e7a30ac575132e18544eb46e98e422cb2350c00917d6298a30ac69b115d172e0108b448b2b16542e586150b061ee47e98ba3136918562e586150b29172e0048a4f0b2a00244cb85830f8a1dac2db4595801216544d685cb148d195e5d887b88c4f160c3dc8fd320fa272230fd07d138d165600485830f723f4c2ca860fa0fa298a2cac98d070e1bda2a5cb1f14322194551446f8462152a160cbf317f22a32004c2c108de1b84004806d15dd0026160846f0dc201b45a289e100122af41bd82010612165437a8bb28c0b0d841bd87c50ed6141e14d839e88df141c0368ae10b061ee43f6846e8a0f0b04004806d0a0e26d48f987c50ed62a242e2c35f193516de14d8fb6831f15fc0c787c48b331784415892e8a0f16648f987c50ed6145449b829f0a0d14561bd829722ed0b0658f806d001214541608ad3165a4fe455145158a2a257a2cac09705324c8a2b6c6e100da27822acc35f1959152e1b3819705561c7a28aca851659141e7db89aa89fb0a7c1528a88888b4c1c34480b2847b111411e446fa3822d12132c6e90f99004e00491d1002501fe03f826506a503965df909e802700248e380092366141c009800906d636f428b846f0c2e13f4072450f928e030c492450d9292030c493446f8026145c27e807b08dd141e9e680088027004c8e38008802700248d9800927960e3c009892512a625bc5ef890280c3488c03044bd897a252211bc237013504462ba811089fb145c81744dd843e3ce225ed07b124d11be7678ebb041635d2030d30d00c10f9e1f3860f08dd11cea0b88d888df1a74302445da0a611bc12f4447844a082c7b1442583f6478c2fb8660867308fc84e40df8706312206ecdbf01ba039c06f8d4684cb18945bb4237a83242320c0c54309f9035e4ec94ad14e1018696e880280970fa403040138012474400980090dfa004c28f85230a2e012c0048dbd06d615ec03e8317046e16c42d280d723c6199c32b84b281af16942d8807b0af6145419c84b30cae17ec2078065228a07bc1328181047e029c06b8770867301ec33386690bf618e4a2c84bd0ede0194132c1370df62b7414e8d4c81af035c2a5420791463ccc7a682071f09004e004801300f9005605e80bf14a1004e004836b1b7a0c5c18d902f0026185c132801501cb0ebc1a380e50d3a0f9c35b850d0c0a4e4497286590a1d039622e866104c6097c32a8039119d005625b861706d636f40ce8577071e0054239845d01c9005600a800727da200a132c01300121f6c30b831b062e0dac0258dbd0af61a84212856d033a15dc1c7833910c2198407286550c3e099219cc6310c6e10bc12483390d6e1b1c338855f06b208d422340e590c2198432a85b70b4e0392009c00906360c5c1b5857b00f61374308860b0d56141c1d78013019e0d1c9db88071efd141e1b5819d0aee0e3c19c83f587ea142a26ec31b00f60c5c1b58dbd046e1a7435086b7096e137425986390b2a4e4226ec69d0cce17eca6d850d0aee42ac7bf42378ff612cc31c86610caa169c11b826304be029c0f74461a772098a22ec631085e11b435b44198a8a150ca6d4411882211b435d43f78d7e1184360422b912208ac6d582131eb90fd68af8506875705a46a4435784660dac8ea9020823715641ab407399b64baa025c00923a200241d587db0c2e147c1fb91c71e560dac27480cf00e6319418b8479092a0fd41a38377262a40bc24b87810832012c52786270afd01ce004807d00123cac06783ab0c2e147c8e38dbd205e10942b48bbd00e6143c08d8bbf0eee103e0328cb282372ef42b484b70a3e0fa41f3840f09ba137c236811b08b9143e30b8b6f07ce1fea039c4b70c2e147c899807300a6143421786a711ca19a2212c51f205e033c30b83f709d21a843c087fb092e1064212882d00962b9415f8ac680970a747be8f771e9a3e14025850f0b8920b64da829d017e38c23fdc667011e19523c0c77700ca367c6ce47778ee202fc4da43ab801201f400491c71e5636f48e887770c7234f463b83ab21ca08dc8b185a518191dde067807b0af61d7e2598f7e8dbf2f6492545df8cda2d622abc6ab0cc1152e69b820d1a6514564e8806925fe26d225ed2e9287911862ef841088bb08dc00f84450111113e13185db04b90d5e2ab93df06b1022600f848701110d2611a88c4867312f49ef92830165039620894172505004e00190cf19f10026004801306720dbc983820105821b142ba84d50d360a44416889b0c723f1c1a2834706921d7c30881e50d1238b457d80e508c10ce60048013067208042ba923709aa01b4416875f1f8e254c4a3896f124a245466693a68673002400982c1840215d491b806d0d3625ac2138947115e24920c7c76b073d04ce1b28a18802f) (ReplayFast.packedGroup 6 0x11c60619244834b065c25a931d034a042423849bf86be0d7454c4983803224da422c36f04662114348496d86261dc2128c35d0542077c1288331057924ee93a85d4858316043dd87090581195e32b800902de25dc49cc4a9125f15fc491c7bd0e262342472c30b127523460a2850e88e31324193847091371a4c8f8444b8f361c2425a8109034a49ac22584c8903f00240b74657801214340b745b98f76195c468454b945a16041088a308a1b1604108c7b90fda2fba004c21113ae084400485b90422004c2a5850d13e919d63b08fd3251d16e691e854b0adb1b845a2454b8422140458f450f80ca0c2c0b945018422275c004838d042214043f1923d0b862c1c513801317762ac2280c0090b8608442808f2b0026143a280c009048e00242e182110a01141633a8a228a0328945378141160a207c5d5421188de0842196c5050a021ada108c54b001248f4108832d0b72389c2b689ca8b730cb41088f2b002624e2196c0090a9648f41968201002616e441dc92315790cb641d82111e560cb42dc8914865b15ec5f987170e1a223c05b8c090f9a189431f832c907708440048f2b002627dc2e18bdb152d0e9e18283a68a97152c44d821100da152c41d88e506be24bc4828961854a227a497c81512052396009854b135120ee2a589c90422152c00989a91e5624ba2a5c54b001208447f7863f227202dc2f3c83b23e5152e24d85e70a962dc43e2876b1411179e2a58013287225dc2c187c50ed623922a5c49b0422152c4b08f2b0b06257c2f387be92c33cac0098aa28a97004c058854b12c2525c3848bf3122a025c1518df692c300242e180130b061eec38488d713ed0cb661a866484230844196899692af389c4e5432d801248f4196435780d23602196c21113c20cb4108800906ae389c24d8009071a1f8c49cc57f0f761c244d48bf313090d5e713838d0fc626142e1849b138615fc1c682330f721eec7e98709062a0ba405b808b26ae000c1ab432d84220cb4009889b0b0627243e2876b120601144d4432d84222784004838d0fc60cb44d4849b125f160c3dd945b13090cb61c6823306590846108801314822494403c4a90b7316e461743a38f7e15fa108c009247a201c1d18211125e24e42548c2f0e0e1d9c596837d171924e6497809705462132497c013157a004c491c6e11545201e00483a30026091c1c684790162248c4038dd905462af2491c923012e249e1518dd8924727dc6888a96922703dc09b8dd08747109c4604211842248f4004421184220e8c47b85828747084400987bf0e0e24942548c2f148108468f983a3002600243dc87c51fa61dac123821127762af40228b2c84233f4c10848ff8fda3f4c5d58d7b027e4a6247bc4a919c91836326860c91db07dc14648e7861251d49d248cf816e233a472c3130f5d23661af8abc8f4f298c3708a7c85830b0450c43a38f4e23648f987c514c61dac1bc830907460d844f548d98cae47ca3d3c009071a1f8c46c89eb11b200241c684790f4e296246fc49b1891236632b867e91af2fe45f98a9691a31c2446248cf8c7e1f32462cbf917e628d2196d04b065922e63ca8744882b0e040fa942c802f125c3344009802e2b840098017001222e44628415149d231600b8947095226d4460c14101bd22e64a384a900262a244da8a0517e6179c38e4017801236f40098017001222e44ec86fd118a29c44608415144d23163d5896c9173002400b88b90026231420a8a7c918b005c51888c1802e230447489769183004c00b8abc9173005c0098abd182a25da459c36d1e56296ca138295280d228e24d94b28f4f126c5ed40178026005c1c486c30012275c4b58aaf04621e9c537838f11462c1418b83a900c202c4512830b03ea024c6f548a38012004c557896b06c60aac44e8415144922760cb92c48f4f005c0098aaf0f4e25aa33acbdf1415143e5578a2517762c12252c4a51891084683e8924802f00240098017082a11bc451850f019e19d428f8617205e227418b8e2b1c86084471c489d86da509c68d450fa7f2143a33ac89d019e11bc2bd84b30cea01ec035857f1a821efc2f3850e8ceb19d453548a38cea290244dc4a90385186633a89868b2b1294254896688df12a42134017802e226c2bb8009071e0e2436193cd08f2072c447807d075e04fc05b82ff06b6126c2ca89851352270c23789da8b2b0e242bf85950f7227dc39e8645052a42ca2cacbdb298a2c2200bc0090a2e004c2ca8017062e1a2c3608617093618622cac9f727f2245200bc3890d8616549fc8017152d16560cb893512a608c42ca8bf28c33145c2bd86189137002444d889c914327ac52088e912492276390899691371c844f5849b17b646cc52c42f986160be244cc3890d864fda448c3890b65220e05f9252882b0db41c785772662105411f90ad1105222e4748a30910f21546f1488390fa072c85881ae90cb2fcc48a4855812e278a41dc7b9105b1c343e6460d8c1a199a407c80f012a025c4f6480f9752242a403cceb122e026449b450d86be2aba00ac0150a19022640780888ff71b84a2347af86fe1eba03cc5db00f11f3624d91c885ab0b545c747818aca48023bbc5af114109561a682548b330e142cc47718dc2221a099c35d02651c7e009816e8daf0e5c70546a186fa222a2ccc14519e909de2b08c4a84a7)) (q (ReplayFast.packedGroup 6 0x127c23684e10a562872252cb05034b0c440d28bf8875b005c004857b01a225ac25189230b090bb65e080d685cb0a94a46425784ae282c0868a2284af041c0848b0283cb2fbc0a2889a81af005c5a280d70dc2079400b8b1f23663cac12b42c18dc6143a12bc017160a00245a08a6f17261c9c3a8859881af005c5a280d7002e00243d98b4081af005c12b8b2103ca3cac00b80d684af005c004850d168107960f28017144a25b45a241e584ae005c16081e5002e28945a28b0517f21c5c3a68598858321f458f42a98472007a12bc01714de095c0f28017163e170c5a2814317261c9c57087510d260be212bc01714de079400b8a25168a0e2ca538b0483cb002400b8b40806f0c3c1ae839e802f005c12b803681bf0c240ae4037802e037c004849b006d063e7ea815c806f00dc0b78c030afe063c520415d86be0dec6c14037806e300c8858a4f2216300c0ad8145124a033c05f8e04806f29d48858beb15d1005e24d815d01be0e6c00480170dc22d3c2528a7d006e20ec2bf818f8f8a1dac184837906be52ea01bc6e1169e15fc18987b90e9a1c3401b8aef05ea0e4c1198b0f05560de40a282f303e60a2c4678288806f0dec370843f169e15fc3e2876b0f721d34386873d0f760e6c0a28201053e02fc1cf848f05ca0c9c19284eb05ed005e0ae80df00120aa41608b6b17421a3c01b82db002e038c0f289f7140a0a5c1bd849b0612063a0f2c67f0f721eec3a6870917e60eb454440178c2218dc00b857f03ca1ee4502874d075907962bf8bdb0f721eec3a687091f7a51fc081808b09ea1a240f2836f05d913d656383ad828a0be201bcba1145a2ba424d837b061200dc69f8ab6806f28b401b8bdb16150b0615482c1075a13d424d8c030afe2fdc52043ad875a13d64f584a58936300a1d6c49b06c2442c601857f149e1f141bd876b0612141a160ca7506fa126c40842a98dc20e6c5a78a3105820aa42db883a85531b84518849b06c21b842bf8bdb0f721eec3de87c5161e1d3438487130ed651fc045830906f205141cf860502e6082c57782f305522112160c6e1169e0e6c51887a706fa526c0a184a5294e1c9459e8b0f0e12185c98f82c116950cd627a87b88653050c1c58c48834b041c60340df81be069412bc0b50c7e44e405b882d0cad03965b580b50c8e095c30886951e560cd43258ba106d60eb412486ad0cd212cc30783290762506c072460f847e442407245e786d60eb20d2c60f01be0694004816f0c4e091c1c881450dea0c5c0ad8cdf1272179c48d46f5828a1c82313c0df034a091c06f86f5034a0db4004875502b6189c06787b90f7a1c343a687130eb21f340bd8a448f9b2f8405f863f1c1217b435683ac8eb324742ca891a8eab1bd4004816f0e43126c2bf8c490f720e1c7e9927d12851bd60048681828a05ba313c8f70afd06965e091d3016200240b7814502b639cc6e98681101e189c42a890719ca0692340c87510ed189e0678755101d183e24d857f0f723f4c3074595855616f20d2c1450afe1ef438987bb0f361c243dc8391118a2f6c0d2836b075a295466f82ff03ea05cc742806b0a56294a225c2952671037e0ae80df089616547958201100e20ea2e2c1450d263ff22cac00902ba037c22585c50b2a2ca22e2d1b30b89179e1858d1e8b8b00240ae85c50bce056c1b6824700fa509c31381431cd239cc73386b5043239d2313ca4f1166290a2f3c5c500fa056c3498145005a1ab473945c582b646cc12385c514ee2bac55c8141052a39a22e2c6c314ea2ba455b8b0b033208c41b18601052a1b343ac444b81be057422585e710fa171448a880713ed171646b87090f7617122f3c83b143216de4518bf281bf002406f93cd165224e44af40df801215ec06f80d08b2b1e9c2ca8b2c81bf037c2ca8939124916560a1838b1726312439584970b2a1fdc30b93492821112e004815d0bce189c50c87a7165a2e4c0a1838b0e4a1294a53844b162e16dc57a462781be189c2e186571fa61d345c9859914b1037e53e81430936037a313c6270caf1ee433f463d8e561fdca0846279fa61fb45c98a4f0c8a50422f3cb29145a2d3c53a907d0e4a1c245fc8b0b0b861c8457445c588de15fa2dbc617164e0b06345852b1ce61a04360415d8012195c0ae85b7058218f42e285810f723f4ca4d88e68b8b171455b45b78012195c0ae85b716d61a3c0b785810f721f143a6876b0bcd16de0ae8657001218f488585b715d216043dc8fd32936293a2f3c30906f205148098c9a8b7315e41cb913d2271057632b815d05c72e8465e415d82ba0b8c40f84a90afe1ee47e9927d14c50b8e004816f095215fc3dc8fd3138e195c2f3836d0c4e21dc84a82e30d5a16e2313c4a90afe1efc3838627149e01944374627895237542bf45e7816249f444345418a82055a18fc31f110116e60a28e9e82bb195c16086f5139a195c0ae82c18b021ee43869139016e1f320aec15d0582126c3138a6285832f5432b415d82ba16e41608657227202dc2bc906f0c7e179a2dcc15d0b0216e4a5689ea8f9b218c3e645bd870223920aec5bd139a195c3628009295a247c1cb857921ba4be465b815d198527365e086568b7b195c00489c7139a0dcc4b985810f7a1c4c4a58145295a0e9c48f895b072e15e42de49cd921e38744a549c7a3a6195a4e2cd2f23e5) (q (ReplayFast.packedGroup 6 0x48490f8799187e05bc2a18a8728720dec1cd90750a1a51ca071c37b073624a407140ed81da0e6c862829f06f6037c3d486e1152e2c3c1188397016a01b45b5863f02de1a3c25180bf11d21d1c30290b310a2283429e853f160a1cfc3a086ed022e1bc41738ffd16111ea61cd90c50f2d03b606f80ed06320a7c1bd82db016a01b4344863f02de4cd489c80b70f522aac3c7c4290f1e33423d4d0b30e8b1d143cfc795085107767a2914d243d038e071907481db037c18c829f0736211c46c879f107608c43d48b450952025c3e3812106e23fcc2a1857f0f761efc39b8707049e03b40ee80b7291e0b623e3c39b111620ea3d4cf4511151e7e42388d90f2f0bac42b45e18d162ee206fc0df0bc21b8417189e08bc3240c4da88671056278206fc0df0736251c2f082e3040117862f082e312ed1786286871f0bc224d206fc0df0f2e1b841718aee8f2f265424140df940610a43de87c50e261dac468839b02de1c7c03680df10751e2e4158b0e8edb04fca4147598c9e199a2fec5670bf907c685f81f0867b051c9b291dc82030cf40804755800e000c0b04721807e0f6a385ca3f03be295a37bc5c50f52504237ac78908ad1b5e186879e85fb051c17e8c6283e307c4909847a8cff483c859466f869a0ac445846578ea247320c7c18f20f5192e1bf87c68c5b053c29181928c3318b447f450f86c2143a2fdc115024a007a2abc0bf017a2622282c565236113ae84887610e7a1d3436b4457887e126422b44618c16092423044a58c22076a234c64f104221da22cc43f0932303a191c9df094a11648e893cd064626c44c888fd08d2276466787290e860a743e84469864626c49e68991191e179c34782ff20f61c9c3a88317108226f2191d3cd08d20c8c4cb446989d64f34067836b0aca463404593cb00fa46cc8d8834705fe05bc33784691312262c32282ab214913ae8e989e08647240c4c289b5249602ec39287290e121d0c191888088d310fc24e93bb017a3854394886909621bcc22e9363091e38441fe89ae88b312944ef85fb048e02c422c89a111fa2604049892688b3155c2fd85c3048e02c4275845912f223cc2828469133911662fd824709d6155c05889850c32116230fc57323451166123864b132e2f9c05b84588c330d9c1c592ad1205155e30f85fa88b3378c03e8bf30e3a1e2c1b38b7908b218fc36686250aae00b22fdc5fb134226c432b88fc8bf7186405884eb0bf6141433f89b48a0b25e44c3857310fa468c09b85048cff192c14c8dd88c9723c42b9887d2346244a30ccf2b0c9619fc30c466f82b6033c8c289011c09192e337864a8caf0a6432b80b10532195c95589808caf3cac5ea89910022276230cc99b0cae186233fc90327f226d2337c1b90bf646345ea801501161f8c4d589b7120a12741bb829910b517ee2fd89848caf1274479464b9e562f544cc45fb935235a448189b501764cb2252c9df0bf612944e489d70c3e0dfc3258903132e18a4153898506c24a8c3848763256d192e30f837f120602f4947849d0e521bcc9e9863f19ce2744153939e8c7b0a9c95b46378c7a318a252c4a513ad18ae65387610ae1183e30886370cd115c61bd829b256d12964e489df0bf626d42b88903093a12922b8c62b136a15c405d837d060e192c94744a5a6c61e5c38584a5197515c60dc89050ae2461430790b911f5183e21f84990c1d192e14f87291fa61d0c3b0839f06470c8c42f462b93c20b8c4cb45fb93be17ec4eb89c91352365c325862b13c20dfc4c2830728e1192e15289028c57159448180970c56195c85c91b10eda192c4e84657909a265a315cd971206159431590b923621db44e9864b80f605bc1f780690fbd18ae04b899906fa18aa27ac4f507d9189e1558d168c3f365c4f045fb93be275c4da85fb0c3e267c4e593f911f1187e2fd89a912060a5c118934f13c117ee2fd89d68c1f22bc60d869b02dd17ee4e489b505c617ea302c43f017e12743a345fb93520dec14b85fb016213ac6ec45fb8aca287c481899713a2025c05d84a710b5143e9d3830d2201141e3498cf28a0b26749e189a289eb19bc2fd903b051913ae2758097012a25e2275c8ef013223ca252c08b012a3f144c243a7816a01b42b283a6874b1a6c242433585360e92176c9dd25c62782068c2ed01ae005c0048b4101a202d45b58ba10c7e1a3c0a28335061225ac57084a3053e02fc42c4335959a185419a8958874f15e41cb86c5117d0346004801705da2d040688a6f02b605140cc84a50e4a1c9c7e986f10f720e9c58283e518022cfc2bf84b5183a3132270c61101650e9e00b82ed14de00245a084a51fa61d8439387510e26051406880d7074e375c7ee83050d1e040c43b84e106e6428459f44e1963e2b840ae8aae85db035c5ea80d181a2005c51280d705c60bb217cc30905364eac17c42ed8012056c00b8b4114de0514252872505da1c2458f931f167d1296a4d861e85db39cc29587271fa61c4c3dc857f05da39ac18486f685db39cc17f86b502e639d42058b3281cb0e0c1d940d185da035c25280170af600240688b6b0d1e02d431f8ba101ca0514270891113fe128c19ac0bf066a15fa270c1a51586253c4748a90894b035c1c884790012005c06b8b41028a129450589e70a0a3f741c186010206312434785ed271e192c323854d0a86) (ReplayFast.packedGroup 6 0x9fc1658eb0901f1abc16f480787264d740e344dd9f1a13746d04447a602111ca098f8c8d9f1a8c833834d05624b0c14744c586e2031406384c50d9d1dc64e489e1060e1dc2401c3c310060eae0b383aa900739d41138d568ffb2fbc4d547f997de272a3eac4ad0c1a04d4309881885530aa49ab464d8c9a23b20e1c4a3038508ae11591490fa90a2e1a682b1085a0a2a23ac03508e91fce25b93848b770e4c2dd924905e24dec40146a38b52169435145578aae4612374c4a3120515c6a3282de88ff153409883d509c9005e8d980168537143453e4017802e13a433b80a305361ba41bd899702b6318c0a387250e4e3f4c378876108fe0f944c283610ae111fe0cc89db096a3134624847f18021d6a374c9c90537005c33b80a30dd213a414d815b1b5d12062408b9e8f9b18fc31b46e98dd2298a3bac68f09d215ec9e2924105fe19ec35c86bb0c2e14e2374c72312bd172e38b8864882b2d2c3e68a30802f46cc00b42758cca199c08bc60b0269005e33b80a3022e09d4594841514ea005c18c829b01860c1c7174017802e277220ac117168209d608b86770146002418c827520aa1dd213ac2750012148c3fc84150dd21e9a20ac275138a298a13ac0090a461fe458f856d14de002429187f90b95045e0b781170cee09d420a43e784620a5490642758e3e1fcc3709307070e1ff441d8231052e030c83d8b9f0e523f4c31f87430f7209d40f9857f092e127c59e861707ce04d432f47fd870e1fe43ec86f90a3e18fc5d289a90ffa2aaa3f9c7f320f63f4c3dc842904011fce1c387f90fb21be428f863f0fe6267c54d87fd893e20423f9c295173d105633b8471022f19dc05187f314ea1e9c983869b09aa1be43fc863f0c8e147c22280b30c221ae417f871f022e290420a8c5502b9045e52e8a37093e045c20a47f3814629d405187f30ced1fe6983869b09aa1be432384450166184435b47f394c6004c519943f0ed21e542c047a99c1a27aa2fdc1510bf519de33b91c70f511f8e255857e8fbf0e0c0a38c488fb30c6426a87d90df2191c22247dd854238323ecc523154d1f1e0a388de8f53028c52789470ffa2b4a3c9c37d0e83051c92146778cee2b1a391c27324f919de8d980a30cee26d232bc65715a519de5698a4f01a20504184907d0e4a1c9c38487130cee28141b081a702061d0434585e118b62ba40ad8add180639cc735817308161ad473a4677949e2b4c83e8fd30ec20c241be80d11f8e2a245d9894684e71c8c214401d97de1a4c3f986f10039037e8148fa08147028c06f887d158d037e05180df15a5028e05180df04e64f3457a42738cee09cc05180df238e252a33bc2730146037c33b82730f06028c06f8af48cef471c3c942b38cee0aca3d2c09501262a423c9ca8d11d2281a2f7c23f0bdd1b563ec90af2255157643590f125b109ce06f80a315ea4f3406f80a315ea15740fc82730daa1e4c0f48d1c8f27001c001823f171244aa36ad18f0d6a4b1a139d109272a44ac44782728abb028c06f807d15e91226251855c83ff147c3d240a38146122418c82db03fe184424a90dd02fe4b62367cbd126a5184e256861289130b8c05141e58912313200ec197096a007436784f0814721f406f8b2d03ca037c05183890f261ea40b782010d26191425186d520ca15fa3d4c013107623a410047939056257a051c87d0f26286418c80a304022cb441d8f4527f22c7a108c2110af91e4e3c98a1b121e1ea40098a1517de1fd437987c726c628423e3cbef0fea1bcc3498645094602fc00e8cd114261f7450747a99fc627c23c9c121187e150c1b88319014647a41a28a4c83cb21f40f246f7894602fc650842883cb037c3e381e512ae037c3e381e514322cb43c9816f0c8a0f9437b8b268f270804009883b0e8b08c414c8745245d079643e81e512fa272c47c879311f23f1c7f1899e83cb21f43d487df03ca004c415892d0c8a47043fa8743082907960b7882b07ca256c25a81e48fbf20ac48747d18946220a280c501057715ac89682bb03691f361de8abc8f8f037c3e387cd10fa08023e6c7a90c8a23a443e8aa30e3e10a43dc87ed28211f1e3e3889112ed1f1e41587a990fa2cb20c5c29903151e661f093028f172c1400b89c28e832b9408489b481fb0abc08e80fd21f5195e3708aee8c7703444f0453f846a426229ece0d20ea0d7c4844253a1ba052489c8b870af21b140ce856b0b422df4043855f098216a416d41dd8d26524a0c5c23104a5038e5188abd1f4225da06fc0df01c62b1c0ee853d0dc2062c577453d928e077418c80a3031628145778335854e0dfc70641dd86320cd43708aef128e2a2416d82a50d12128c89c80b703ba1f0c5024335928e2a241af8279854a128c44f40e381c6254c14f8335016a18fc5b5868f017e0c1c0fa862b04f20c8432b8740866b1e2c076c6e1161d038e07680df01c60c64051818b0736080438f837b12ee24541b08693299e1fe43b5833481db037c07180ed0dc20c64051818b14620d8421482e78f8a1dac2b840ed81be038c18c80a301da062e2bc831905b61a24543863a8147048490f8c3f014602742a1826703924e6c0c540ed853e0dec4158e0d1461038e076895301da037c18c837b0736038c100893505b602d414b86890c7e4cd489c8967016e127c8598117917215fa071c0df01c6)))) (q (q (ReplayFast.packedGroup 6 0x49642a944d147104760a386a0822b128c49240e380aa4daa01ccba1072601e40718f45243e04847f985431fb242b48698039063245340ca86af2185038e03c81c5022a038c1c9925f0632055c34491811dd23ac410e82031e36452c7624115822a04940bb859c81c7071403c839324be047429b817f2246071c2c080c70f761c2403c81850a6e0c647988c9905be038c3578e3303cd071603c8393023a0c640e2819503260454092814d05e20aa20e2c5370b021eec38480e3038a3ba46bf820f0436182c3088ec51d6245c426c41c5a1864b645ee902b04d9038e4b384a301c5055e16f803303da452435186bc81c7038c5558815162d054e5f78b4a823b487403cc11d001601e415a801723a2442c06e411d801601e415a80172216004c0a9400b80f20344005801302b6047400580790e3e055c15a8017221618e483c87a7026201ec0a1806b1aad055e03c83ad1f8e002c03c801302b61c7c15a80170b8607141d68157011607fc2c087bb0e12298ca3f89ea82af0e541b7823306a6098c227825d02ae33643198de10cde0a2c0f182d50a7607dc8708802838b01e4005871f0026056c0e281ff828639ea0e2c0790e3e002c14d4079801601e400480d1132e0e0c4ee87c713ad054e00582ed132d01e615a80170b8601e40e2815301b9071615a801702a601e415a80170016170c4cb89a9139227840e1c35f0213132c5d340fd81fa2c9a03cc07902120ad400b800b0b8611f408181530f4e0e0c0a0830b18fd042615a80170b8601e40e18109038a054c0ff86e106fa05bc5cb82258e4a1c2407141ff856a005c2e18079038604240e2800b03fd088625580de83ff2ca40a1815b1ce614ac0988b2d093e0ca20e2c68b09ee17841db812f1076040c0989495093e52ca084c1c300f20ad400b81c502121b840b78c032936125c3928709082a0e54327905104e9042615a801700f2070c0e2857b0016170c0ff814302120e54327887720a2056c34c81351ce61aa499f85388213050c097883b164e04241de87170e361e84389879d0eea3ff20ffc2b5002e170c59441c58b8648f441d81c50dc22ed420a41c58b8648f40978b27176a0ef20e1c00b056a005c2e180790f4e054e1ca864f10ee414434c813518d6165c2884079a95a01e2055d25b12bd01e608e800b14c629041af89f480170ad400b800b00f2170c5d08871015504c658b86e1167901e60058079056a005c5d085c3040220ec25180df07ca04ba06fc0df0afd02ae06880dc80f3002c15a801701560ad400b8079018e108c0058079016e047417180dd10760804251812f1f2a1f0c44482a5164d04be51886e11431047615a85c3002d02ae43e80aa81fb1b845a540dd9c4e278203cc00b056a005c1c9847900f202ae0688e27174218ea03cc00b056a005c1c984790af602ac03c83710b7649249bd8ba11076080415180dd01fa144c326935f1ad63a8c98282051d6503f68a481ed0bb61a8c309823681bb15ac1b886890d0a0b4c0ff86b103b611ac0db40ab856a005c1c9857b00f20dc42dd8ba101561b3c41685390d7502ae34486850faa076c14785d50c1601ec23a407980160ad400b839308f244e40e38fd9040215dc1d88cb7015633b46e684ad2111002e15a801701ba002c07e8009033a0dbc119868b072608ac06280c700f20b2c12e811d177a144a08ed09d02620ec401d81cb0a9a21e203cc0c7018a01e45de8c1e80f30dbc1199359150201e207ec2b5002e21c4005407986de08cc1c9819d0456031406382f104de0abc01292d08017002c15a80170b862e84004816f075a070c112400b801603742b382b5002e1a2c1c9819d00f204bc178853b055e12ec08e80fd106e071427286b518a20f4c23182fb0cd104be2b383d502621dcc27283b125e501e615a80170726071c15a801701ba1a2c0058153072644cc03c80fd0552016c1494079856a005c06e868b0016054c899839326ba08e41a6819d0d6a0884097944900f219841408446844302ac76c8f1b0586344a0a9c56707aa04c43b9822080170ad400b80dd0ace1a2c1c9800b025e492412a84c505be4d745ee85708017159c345839302a6002c15781cb08fe1672005c56707260ec465b827f01560d3419f90b526a64d1c5ee800b271611ea0a9c5170fe6054a161c2c3059e01e46364571a6fa139213fc80705e212ec08e8570846f14e435b422b8466201a06ec0dd075a070c06e82b5002e170c5d083ad045626a417a8771130908ae1d6863b120620544e442258b061ee43e287ed0ed61ff43fc835f0c760c1c3d7422187260ec40e341ff8d121a1435881db0ccd037615a801710e2037403d87d5260e204413f40dd8af635fc11080dd0aee07fa06ec2b5002e03741c98fd9039608dc890829284433b6430b82251e3507fe29c8f1481bb0ad400b887104420dc4416807b0af607fc15a801710e208841b8882d0a724924262816f17420e4c115902b104203746c48818905b1f5483c868505624d1a410c57b095a14e423a84950c16196c6f48d270baa1a14833422183fe0ad400b88711dd23b64110827f1afd07fe0ff807b1dd23b641108d7e903f371c6b084ef1b6d2066286896888eb15ec23a481186e24d7a23ac5391b4d09fe1c9807b272a4d34a0d84ad039616742a1854f08e908de0638ed90726067478d82370432) (ReplayFast.packedGroup 6 0x749478a40810b24d400cc0190c12006401c81c312a602140b7869b247a322c4a3863f174902161af8084838700640e18976803309bc2518039003a296400c858284ff19dc9d38ace84f30074520426f803a2492129d4bf12a508de155934b18c5087624f927a83cf0074531411d8c9e1d640f385cf0a210216180811c803b05fc00e80850a5e0c6c11b408582fe0e5c2bc801d043a363c0bf803906ea087412993ed010a2daa129d13902fd08e69459034810b0e5c362819d010a02d211bce4b05b508765d0817f803a05fc0b78577029e436410e823709461a3c1c29492846f08dc2138237003a05fc0b78577029e43643478519096e14241f0821d24ca02dc92f877f06ee1b443fa86f309261914369893e843b08dc0bf816f003a1bf42688239043a27e211cc17f02de0074268897724b628c211bc01d02fe05bc0eac14f033a159c25b857703aa18bc22087c0830b1a4c3fd417f830a08440bf422b8a5e048c2b490c709be1a1c6e74185846e00740c282c9007208e454c822b086a2a9211cc185003a08dc4bb81b306b60b2437e8961165908de00e85a1030908ae49b84a91561087601c893715622a644398582830b05fc25191c702fe061401c8abd152e1fc45514185a38e05fc251817f0072061410e925904fe286210ed2591461061692c8a0c82ff471c4af8977007209fc4a941278a5a16b2063c1cb038e153406380c5024e17f40c69371000e01da00ec237003a05fc0c2821d15ca2acc1b18f2b045508de0c28039161108ae5598239164d061610e801d02fe078c86e813f227202dc5c38f2b02de094c051822b094608dc0c24253803a05fc5c3816f21ba078c09f9139016e08dc4b5423986020a5c27541858afa1f145578b1f0ed60612115c23715c108765d0817e83c7069c129417f82fe087411581e302de0074932925f067633f42a280b7070a198c34786d10fee1e5411c401b800e047c20d801a8473120c4a388cb12d5078e0f18211894608420f1c42703c508ae10e817f003a1dfc0b78393045608e413f922504cf18541084239803a0e4c9128039218a2bd41bf884e8457109c108421d803a00e42b581a7043a499492f93ed067606d4052804d00b2497c19d814f17a618b498186ab1252509c26e421d803a05fc0b7821d04561e0c0d38a8484571e0c4af821d834e00e41bf815f043a13f483a421d8072057c0d380a3128e08ac49a41e3984a251a0d3d40302020524421826682030e4c2ce81cb022601042a6810082ff00740bf8783165905fe01c89bf157a09e44bb401d803a2acc00e817f043a496c00e826f02ff08e4051835d003a05fc4988797150505fe0bf925b14020bac28a417f92820dec14b853c803b05fc036801c82ff00741cb857902fe078c0b785810f721eec3d08709274e069c15441e3803a0e5c2bc8293039605bc09f81e30b010a4e50c817f803a16043dd870902fe4e9c12acba1014505fe2c087c50ed616ac2c087c50ed6095401c817f13dd095600e83970af200e44b985810f721eec3d0870904aa0f340d3c1cb027e069a12ac5810f8a1dac3dd87090472028c9d3829a84732e8400ec239003a095492d8ab284ab095400e821c84ab08e400e8255066a496c55a42558472007401c897112a20dfc18686fa803b08e412a828b0039086e241895e803b0a4c00e803917a60a8200ec0390436007492d8a948437086c4b942a980720a864a5925b15190a4e01c925d0525095611c82a104aa0dfc154803912560dfc3ee42a180720a4c15087090ec61eec24189828553128c153947a854300e44aa925b15310a4e9d389551f422a6211cc293146208e44fb429b9212145448542938efe152a00cc7c50ed60062145d25d274d09fe5f78fc90b5509be8e38a1284ab043c4634239922a3f8c5024237893610fc2be87b90e1a1e84248929f1ff908ae14b83010c9508768e3895a843700744aa420f83be112a0ffc4a3121907b6251891483c71ee43d081a78b6a3ff20c2c3010ab1055e2ea862281571bd43dd4039856a00e405180ab0212055c33b85810f8a1dac28a8a6282af02ac15a803901462902084d1c700f102ae15a803908e219da04fc0bf10bd011653e8bef14e900e601c8045013e02ac0848483124904263e2876b02fe2492055c039008a290204fc039008a01e48e38a62808b01140b783830e81011603c80ab008a148c18c8f7502420dc404f4045808a04240ab8079015604840c2835f12ee132c1e84045815604240ab8079024201143b08fd31f7604fc466415780f2471c2c5895e8213055c0b7879300f2471c084415780f202ac0908f750632471c0c281090a460dc40ab809fa49215ac9a981b7068a0d3404f80a511d64c6c0c8415782ae069c8f98aae834f18643dc415791b224dc5589491198d04262c5892c815700e40558a41015601e44fb921d15463e540ab81091579055e0558079243a27dc7ca80790b021ee43dd8fd30e12069c0818c63030a2ada055c0ab02ae00e449240ab8156078a0f3c64f0cc9078e03c921d14320d7c0f140ab86ce078c03c921d0155078e15090bc830b0c6498385230d363fbc3298651085a11142e886bc82af055c0c285c3297e2a8a0c2c15724b606140ab85810f723f4c91e81c598c605ba0c2c5c3297e329450d417f854a0de48bb4157807227ac92d80391481)) (q (ReplayFast.packedGroup 6 0x1ee41ba890301ae15fc398830502822f7c0b9896f00c620da1bac0fb238e0802194c96b0b9624d2186c925097a0c5417ec0c3128d01060ce837325f206ac020847285f715a49fd42eba49602ec1c3867e85973f04174427b8462227211bc199046d08d61c188aa83f709ec9ad40fb83f603ec8e382e2815b097c13085e3046a00ec23380ac83f703ec1c8882f03f50b0619f846883f703ec6de816f03f624941ba894684770aac1c182fc83f703ec154839103f6193c11d90f683f703ec6de816f03f6056c16080cf0ef20b2a160c0fb03f636f4160816e83f703ec18d81fb01f636f40b782c78706051c2518c4883f707ec07d85e71142293a160c2c1149d07ee07d836d07220aa40fd8569058e21dc3279237212a1a5435586610a9a11a4356893a858f03ec4028dbd02b605bc1638a4f0e460b2e067855716ad0b1e1ba82c1932e034e1558145058216f2050c0a10fb634f406983ed182d07ee07d8dbd02de0e441b68805055207ec43b864f212a1a543558661008604d424b857f04ff1ee47e98c63065107ee0fd80fb1b7a05bc21487b91fa6318c52741fb81f636f40b7880509461b7c2bf87bd0e2607ec15f899683f723444c941118af61f6c054807b0a721c3a07dc0fb05c604420d4c0bf04620a642618746831f0a7c55641118222257c08880fb031e48f443b816f02b61a3c0d48601139106a615a8997028a0c1418e8e6a831f033c08888a901f6128c4568a6313920eb40688141095a38142aa815a822303ec0d48903124a03440c78947247a21dc0b7868f0221063e187818f20f624d43928fc70e122fe448a41a981f606a4885923d10ee05bc3478cf3132e29040a282a51bcd06a607d80cf03a206a40fd80130aaa383ca1a9437054a0eda0fdc0fb03a205bc0ad8e05117a26d40a18a4e8353128c07d81d11c2a06a4256800883a302fc05e8a4e8353128c07d816f02b6302c4da8a4f01a2050c05e84ad1c0d057e1ae86fe823b1a6c993411199e6249207dc0fb002648f434d8523022204cc15a811c82671be432384d50aea185c30881d10595047635b9197211903ee07d82eb023a057c09981a883e301a437b41a996d61a3c16d8635174206a416d85a50b5215fc24b82c68353169c2d287b90f761d34384841113f609fc0d48f7908da1e8a0afc16f056a057c88588770c9e48dc65c868f0d2a150c0f8411d823a0bac5b5868f174204cc0fd8429128e44dc31542eb81f605bc15a856b03c60474175910b10ee193c91b8cb90d1e1a540f8c54f026a07c421086110cbe12b48e191e714ba0bec51b42eb81f6078c08e815f82de2b4c1ba8a62823b03ec0b786e5023a5114186892502921e7c3b440fb81f605bc0af8ba116d61a3c09982eb0c2a15fc3dc87bb0e9a1c24a30841186062102175c2c303f615fa161c4a3084d07ee155830d0f721f143a6876b239a0524153894682bf057c88588770d1e479c48c830303f6298a0afc2c302be04761758947060e0472175c2a70db90b0e0999445149e298c0f48a6f124a31f44f541fb86f229bc4f58bc3148107a61ae830d1759057e181811d15a503ee0b780fb1742442c43b868f03d21854679815e83d30aac18193f3123215fc3dc87c51fa61dac6318a6302930d749bc40fb82de052420881e905860ad430a82eb01f507a620a81f5056a15ec18181e908361a3c0fd85250c164e62208c14905fe104407d82c385862b8207dc61506ba109c07d815e882305240b78411082b1f7c52744118af60dd4a2281ac83d321044528752835b3b3c20a8ecc8293066c36282b505b615e45b58397039616a430885b9198646ac89c81492742001404390ed0ce60d642af8373035a24a40f48ea31c9210449df41b1a17e46440d844219972055c288441b9eae3d6420ac537096510468998d2d1f0a367410f8f3287a326144e883d113b50f9e83e8a5887a723ac914801e87a3127c40543cd8e963de21dec12f0a1e03f21dbcbdf15650eb65938bdf13910e864058b26872b27ac1bac30302390d9e30b883886bf050c0d24353932e270c1818627023a26da163c13506a5047615580c303ea0b1a021c04302390d6e32d86ab0bd90d4e33286690c8e13821a6c3ef231201640e340ed81da2bd219ec3191be10cd61738996865303444cb42e7828a069211dc33f1a4d03ce173857e818327dc0ef8a0c808708ec2344027965a2264569400198c6293c5398a6f10da29ac25a83c708ae10fc22c83e309e613c422a84c709921034013848f0c82190c07980430b9219ac060800085f7077c6da421b8afe30ec10d42f1845643b2176c00b15e90bae186849b16090b5658d8b23087e306a165c69b0a460e8437c409ba056026a163c38306790b0e224846e85770e041f342b386da1402157c36d057503460b180d0855316943bb400b82c6002a00bc2b5002d03fe07f82b28143028429f40d782c6035a150c51708210a6e2108462852727dc4698a9684f3290449a93bb15790216251808484df12a492b425185463a8a00cd1c70031086e91c87b883cf136468e41c3861a09420afc49b14dd00760ef8a588033007400c821a803b057c00c801d0f723f4c0e18a6312be492c2ba923715a5070e0b787b91fa6318c00c81e682bf006400e8442810b12b47544019803200e40af827906fa2a5c0428761058d02167e980850032) (q (ReplayFast.packedGroup 6 0x1ec0328d86811f0044047817b0e3a1c6c383871302e600440048099011e024c2519267249e274204cc7d50d064d82047c00912062f6c24b87310c1a185c047936080c305bc0088bd300c2026448a89eb02e20e0c51289f71442049604b8832813303ec008816f00c202c428c8bd3071a15ec1b2813d06360cfc09282c30132088c38b8fd302e212cc0a1827882e30e3409e833f063614643c68e4b0d2e1a740ed8d268287024c6f986c306ca4eec53782ab070a3024121889c81330b0c3618365032e02c4008832912d624d44928fd301320e2c60482ab062a1d5c05b8243048a0a3c6f98de50c92196c1fb412582de2f4c07d8977024a290c11a8ab0824b3e8438b8fd326b629f2030c519071a04f418d833f00c2184430582a10c92349a030c6c10d7e19b4343845f03ad009e07d91c7004e012606b89d7120626144d484a901bd009e2748011004e01240308367010b261451083050b3205143a987152905018611d8049922a0b9c4814027804e08ec131402781f624541738904802303ec0088657004e03ec008804901ba035c7e380fb002205c4411812e809305c4024829f0dc2009c07d857b00c23f1c5a284a9035901860b88049053e0dec00880fb025e018404283bc80c303ec097829f0dc201845a24085802203ec01381710c72128c05f81248093009c0088171009202147e38b1f09521732047c08f08d9012600880fb02e204bc0248b1f11a61c5c38693631659012600880fb025e009c38f8171010a0e2402480fd07424e9c12c84ab0e2e19ec09887ed0c2e14dc8de92c10d6d01260138639002203ec38f81710a5e02fc322878f026220dc62e804900de230a092c2cb011644740f88130804f004407d8657002203ec013883a81a7185c2568837079e14ac1da843300a6029483f8be9276900560458014804f009c0b880bf06020a0c3b0873d0575009e04283890d8608c40b8829906c6004407d84a30c8a48bc0d4873f0666009a042c01101f62cb2030c4a9012a02fc165401181f6018400880d7238e26d2030c0fb0022035c15a8061010a0db49e6942701a626a40fc8d2481a702143c18060810b01849e6801101f6035c0b891c713ae261446991f9041d018607d801101ae0ad4030871f238e0d4a030c0fb0022035c15a8061010a26a418d82c90a4a4822042c0fb0022035c0b8808513ae30544cb408580c20db415a831b0592509c2928d2480c305c4008808505320182042ca41056a492c392870905262aba030c363046201844f5812510f63e82030c413182a2892008c0d300222a24030856b06da05c415a812703be0214157912d0f0640944da80650daa359a042c0d30022293c15a806106da15ac093817103be050c04289b4828705c41518061244a40941bb808b1995034e7e38060802301847958010802b30c4928842880230ad4030836d0ad6049c0b880d302de471c00889a90fa62902008c171238e005400881df010b01946b3808500f500560b891c701f6077c13880651ace01ec973851f002a3892069c17101a6471c0d289a9028629020d2c74502e100460b882990022265a069d1c704e203ec0698170824f42fc8c881b681a7050c53e40618442281409380d302de088438f817101f62f4c4c2838f056a0304188829d00ca01840fa822904e60694399427396c243c46294221824e034c0b78bd30e3e05c4110817b0e361c4c0fd89b484e303ec4f0422197a605ec38e873b041e041c38d871302e9083e1b289a90126083a069c221140a471c110898501a605c2131c0fb146108868e381710442098c3ed8add09562f6c4da4263a38e05c411dc18b02f508868e3817104421f6c31c842500f60b9ca1d89d0844305ec38d871311d205ce0fd89a8824f05c409381730e3e08845278a0502e203ec0bd87171fa64eec5774221856a08844c289eb01820a743d5849728563a8a110c17b0e2e1c6c7e987132496265c0fdc10702e905ee7d08bf9135105ce0b98a4f140a03ec0bd838b294e26d20bdc35f136d05ce0b88173130a27ac0a1c14324964dd40bd417381f60ad419a8bcd06a5049e0b880fb024e05bc38f8173149e281411d81fb151505ce0b880fb02e627ac0cc924b0e4a0696518889913ed05ce0b8819706ca069411086c3044a1c5c7e9924b02e62902112cfa1274e2aca110c0fb04421c5c7e9924b14f908867d093a7156906961b28171034a1b0c1c4822114820aac13d4221896e159c1b2852302e2492c05d87250e521c243798fa105d23de4045810305564dcc26f86d915560f5411784ab019e42649a0864511d61a3c3cc8492834b03ec53e817101f608949254127824e281411081a502e1088607d8127149e05c4110823b86d22a22110ca8b28623e82093c171024e08844f5823784e6492a110c1a5046e29045398259044219eca548a6a846f104c9258b9b1565049e1ca8171024e06961b593cb0c720d1c131808b05d2062e38487bb0851049e1b28171034a1b0c1c481271482492c39587f7282208dc34982710475049e209818b0c4a049c1108a6a834b05c407d8abd0826062c3128127044229b20b9c231235105c607d8947040205cc1ba890301ae0694157856b075205bc89682ff020605142ca86e302e1069607d817306ea240c100838f122a0b9c0b7857725be06920b9c0fb124a0c343938fd30e26) (ReplayFast.packedGroup 6 0x182008c625002100060428099002e2494000910b14820de421487c50ed64aea000c099002e02140048a5900f21f642cf816f124a005453784a90afe1efc3c287bb0f361e243dc87a10e1a3f4c33b829f0632033c0e880010dee185c29b8e43044e38e200ac085002e026449280090cee0a7c52c80790142023c4f58371024215ac00a40a1802e026408a408f810a0d8400480f30ced021604c80170086298a00ac015036d005e00b84a30109005e0218017001203b404280790fbe05bc1c180a102e61c7c41d80970a460c6406f857f189204bc3df813f02421c1c0c88063011d02860218017014220ec3ef871e8143005c04287df02de010c00480ed00f20e0c291831901be15fc624812f0f7e04fc1b8856b02421c1c0c881b700c6022c047c2a301e1021600b80430401005e00b84a3010a01e43ec87df02dd021600b8009011e05bc38f923d0df219dc31f8085152d023e1638017801203040508013221605bc33b8017028e0e1c2cf831912de023c1d9868f0f0e1cc2050c0c1001201e42cf87d902de051c4b780a10cee21dc34780e48143023c02180c100f21f640b7859f12de051c1c381bd0e4e1bc4626895f126a0a5c240408f818201e43ec816f0b3e25bc25a8147033215fc62487b9065e3f4c3d0875d03ca06ea042c29905d5010e0848043001203048e389c301ae0284042819d01463cac50684a301562a5c80a881b011e022c5b48b08815700248e389c30142021406084a31e560f0450640a18086030400491c71386035c0dc80a1152e1f6c1f38b011fa612ac1e440a18372030400491c71386028433b83e70e4a1c247d082471419028600491c7138603043d584a3018102160048a588087010c042922d048e005a021c04300122a5c050910b0ced028600480430156030454b82690f160264067808507220aa46de811102b6337c05040438132002452c80ab010a0db41c880090552030c33b88770c9e010c84a86951a4e0d6c2ea86610c6a1e2a061c0c10156002460a80c301a226f2061c08506da090414c82eb0c7e41bc2a181270bda1a5404c8269019e02ec1548009026a030c40e849719de1222061c13504990306004895281572014042c0850132002405591d300f203044ce8a351b7a1c8c0b740c18156026403c8085001220c433b80c30012104c05d838712f607fc45a40ab97820e449e58009152e00240608677010a026405580c391d22792060c391018102ae0428391001202ac33b80c1858204f2055c4131419021604c8391279600240428bc1125502660048254810b36f40b780090156125c0608677010a0262060c3910085021663187290e860212055c0090fbe02665e0891c810b030c15d401b8726040400d81c6804f02ac3f14011980a3044214400981f6009c00480fd0022037410084a3057d004600480fb0022009c07e80850a6e030409780ff01321e9a07fc20109460e4c0d3925f02e605bc21f8c370435026607d8098818303ec10084a310150216008800901f6009c07e8131010a15ec06087a70726069c92f834d096608740b740c181f6002404cc20108521ee47e9928f27762cb2042c0fb040212ac405812e809302f442e935a801300441c68027056a471c024819b06da3cac042809902de1c7c004856b024e030430b851f095a1f5433386c70d2e1adc33883590502050a060c2b506da049c795817109460afc03284a308521efc3de87070e2605d408181b7011603ac93380bd1475026601391c7002201247958085013236340604099804e471c0248f2b010a0264060c27f085102668e380491e560db40138085056a15ac09380ff01310216481896f17be2492024d1c70022009c15a810f009205bc38f8009010a185c256942b0cce18340918142810b0ad409b807b010a03044c280651452043415f8d4b092e50aa042c2250e361c4c0fd83d0809300441c693cb238e03ec0248085056a12b4a15817b018207b4754417b821e009c0c582248287128c6914123850a30cc26c946301a9021608791c7004e03ec1e884a317b6021415f8a2a821f009c8e380fb122a240c4b7836501ae0c44388806b12ce1f6c48a896f021e0aac18183cd03be24d2013c14301f6048c06e802701ae034c098820100ce00446c6883b0ad20ad403d81df027306c46b3412381f6050c01380110a5e05ec0df83731b1a1e9c17d81730116048c10084a90c2e02f465883a282470dcc17d809d177a363411981230a5e15a415a822b08ba12e425d84e308c204e48aa9391040e07dc124417b81f6050c41d852f04020ad41f9881282e715b458f417180f626a44e881df05460d5a0a1c011048e009a07fc4a3125d0266274815b1352265c0ef82a3028e39f2013c01101f602641cd835d040204bc01380ff0e3e0e6c10086e10a5e050c0c582168287004c1cd82010c7241e409884f5014f0f8c1538f7c813303ec0138099040204bc05380ff90460372053c0fb040214bc0538b1f0316234a053c0fb0402004438f80130c7241e409884a309ea0f8c2148f7d0f761efc384878505d23de404580e1020610341e2823881334744008408f86d60e34119881b0c72159c44280a708ce21849c8835901fe1ed4272406180c204ba013c0fb004e04bc10080619076062c7d0402780220ad4013816f00c200240478915130a145c04c80c107e6))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c36e4009a38e00243ff800b80022caa004c00914c6257c56984ed163d00260008009001620143ff8b508013000400582c9001220145a88a7d15de2d145a5918d033202ec25a91dd01161c94396878916ce115c85c9210801700045958ca9165900265ea897680030004010801100720dbc1198013033a0e4c66c85c710e2076c80c828f00ae031400a80090016022ca3f82c324ad002e119836f108a017c12e4009802a0024008807901da002c25181848017002c48a4015801200440098021000200e4438807901da48741334009801600440098021000200e44388009002e114400a4017802201e40108009243a2cb2009c013002201e4010921d01da005c3d98a62802f0044015807880270004008807900424874004843d12ed004600b801900260004008801c8033006438f80010a19007600989528033004c04740178026002c5064015801600240008b4512ee09bc10b40138002004c00a80170b021eec3848bf9000216043dc87ed1206496c5f7871f1351005e00a80170026002c0008985122a143438f816f13ee0d8c022800b0a2e0c1415583850012035c00087b90f761ef47e987ed0e921c4c83e86d1014227ac3478a210eda435a00ac01300c20072009c00101da16043dc87ed17de000407685810f721fb47e980190026002403f836b18c6005203fc0010b021f143b58009000216ac5964061801200044f0897709462252022c1ed0b09005e00480010b021ee43dd87ed0e12011400b93a702a5011600580451452002c00085810f721fb45f780ed0f7a1c4c3dd870901a224540868174808b002400e80c31695007600580aa802f1c7c076800b000216043dd870917f23de49d380f724b6268a00ad1d90089002e04c80610012005406b80211b1a005c005801d0aa62a5a030c0611e5601fa04cc017002a002c047c009161d018600a80170016018452c407f802e0bb400a4061802a0004a56401d802a005c0058952802f007400a80210012035c6c6869f061e005c0048001157a0b942c0401d8132008400a800901ae36342b5800b0146018403f808f003901fe00a807f0002092c0b7401d94820db4093801d04a10186051806100fd028e04c80a31e562492051c099002a008400480d71b1a24d41b1838d00fe1b0c000819907160c14155907d02821c94393928d0dda1d4431f822f233a0bca050d37327e24d8204cc0150142002406b80d3162e00846c68aa30016058c4af80670131028600a8001164e04342c087bd0e2605d44af4099a81a01ec0ef82a31b0101fe00b80c10946002403f8f2b14f901fe4608015802a01e44e180150dd2000421a801513921ba400a80a102de023c4cb8021071a01fc000809913520d8c1778fe08143005403f800125c63cac4cb409980fe0e1400081dd0e3d01fe04c801580fe028c050801501ba00840008019037e03b40c284a914dd037600080191f8e00840008019037e03b43bd80090002297c532906516e102860518021000200640df80a0814701fc000858a80ff240c0108001003206fc49280170057000497180ec8043000401080a30056387407280dd0042023c0b780a3000200ac125807e805700ac06f89b501db000438f801881bf00ac004800101ba471c4db821111e9037603f80df01ba008405184a30fe103960158a0481bf00ac569407f805601fa06ec02b128d034606e89848057034401540dda74e276a068c389000216ca061c0010515023e5e982b28057002401580210146000400b808f0186387451840c38012035c0008fc7204a022c55e82990fa1023e015802101460024596837b011d00ae061800901a2278401080a30012000406f837b06ba00ac00b8857053e1d8c3b487090f2a33245188b3d28f633ec174852d092e273a015c35d056a002400080dd10ae1d8c384802a81bf030400b829d004207e47f440dd801200044b8828b122d034606180010012008405186fd0b061eec384801714620d9410b40c38042030c00480011f8e05fc4f040c38042028c00480010dfa160c3e2876b01860d7442b89768187008479580c180122cb2055c0091461023e1ae808e813300244f040218042293c000809910560084050c00914f90266010892480c30e2c030407f80122bba010c0010042329403f408f8002269203fc009046e2bba030c00124a9008600b89470002008200bc977001303ec12a8001001200e41b780170e0a18e403f8540802f023c00b80fb0cee026414f800900c2000401c8fc706f61ea204cc925011f000407d841f0ced018607d8677002e0dec0008009007201e438f808f053e01842cf8a6f14e6160483a84b50f720c9c19291ee80c3492c7e9876100c1023e07d8677000224944e2896a801303ec12a80fb011e03ec0048af4811f29640008252810b254c58292a3141901860008a088087249405f8a4e804f02f417e40178012257c00088ba802b00047e380188023496c54b4009802200241714011801236f4000816f1062033c0ad8e211cf605142ab40098002474c00c40018002010c00a8173001203b400b87a701460e4c0ce8201004e0dbc11985c705ea336409781db012a00442e040278086000400480ed00f2005419e80fd040205cc00b87a7014620ec04b8027026214dc07f85b7025d00560218009000203b403c80170f4e028c1008871034e) (ReplayFast.packedGroup 6 0x5de30586110141025e04a809713ed05d60fa8acc82e7210493981e882e305c47af82051e8105c610f82131e49054e20e9122829b0c1c18189b882970cec952414382861dbc2f2844c82472a4c09141499cea059472941158c420b842ec8114828f39446ba81651ce504ee827915f001e000c0c9818d063204ea0a1c76f0286101c1fc8db8828736cc2008f9c827b0d8430d413586f218f2099c68b1fad04c616e8d9c825f36747be84031f0904a6a2c843a824f0f0c6ab816b1c890496257866882472f8c5ad816517fd04861b18231052a077c39c824e823f1a4c3228ddd0662429a08ec2ab020e4f6208dc5d30bb219a208ac03f07bd044e215803507b90446130810f895e414a084cf2b014500060008322820300042c640ff80024a8207ec001134d03ee00088e081e7000457640ed80022d0a072c001145d037e0008b2481bb00045a440d780022d32068c00114c1031600089c08187000457940c18002277a05dc001142d02d60008ada8157000455440498092502404581032955029e184814106fa0a7c05d81c0814b336c5b940a38aca3fcc02540a18d8e1b24059407986c2440498f406f86764502031c00116a101662b28c3e80af00044ba804b801205bc291804b000201045954013801205bc932801324bd0106004816f0a46012c004816f00ae2e1c0208291247a0cec099806f023a0bfc00d80790775015e004816f0082018c932925f0efe4fb419d806f014215ac0da80a500b21a3c02b40a1808200240b780630efe023c0008b4316a24fe457640638082018a04cc00114f1018e0008a7b00c6023c5d987611fa64a3c53c408f80022aea044c46722d502060008aa103be2bca037c06f0002343a03cc0010e1501be000895d12660a5c4a24041a38e00e6004816f0a46012c004816f007206fc11981ab1f8e0dcc29180410d3a0044217900d04be027403c8bc9096601bc1e980cb104901be1f4806f177d01e6000800902de23ac46d88d5032612cc1f8827d272e01e41538ec680f300040948b14808300240b78fc706e6148c0208079022605e40c18011184e06d4243852100b21d7a03cc1ab06e63efc0d78a3d184d0106004816f007206ac11983730366148c46d8041013a20040d78c2702ee0044806844f19c619742ef40418a4623ac00f88d52606064c1f583f080730004004816f00721a3c34d80410bfe004498c805780022bb45a892a11be90106004816f0a460104025c56f0f950106004816f00721a6c1cc842f0d3a06ac7e383730a46033c1a488eb00f21aac882804b00ae01047df81af031a150c28487e91791012e1b9800902de066c00794172506195432f84b30bd2012a03cc001001205bc47580cf032632ac9cb80112632018403c4039801205bc04080cf001205bc0d58523069223ac61391b1000200240b7808103560d2447593030a46309c92383731f7e00e4029819305fe004498c800b00c30004030407f80022cea02cc15100b24c0a03cc00115a2298405d8e2880c70004a124061803629e202bc3730336047c08980390ab611ca020c3730a8a12fc0a5811a8073047c08980888057319c059401b80022c3433a814880130024918801880130024913801b0a6a1df400d8ca90056159402b803903a642e44a98b05161e2a5c52c8b0106fe049201cc01b005600243148fc5011642e41bc895314b22c144198b0080570024913801b195214d42b281d3003a1e042c9854d095e0bc4424802b00ae01042c9849700720184031850714e5018e36184b50a0e2904537843f078e025c66e87ac80c32aac2468a6a808313a401c804112ce25bc4b589250d26051c2819189078e3a6202bc01b003a1e042a685350b2612bc17884970aca074c02b405f962602f416a4057963e2c9c4af8a63162e10fc0a380bd252100ae00d801d0f02153429a8593095e0bc4424800909d213d402280090a6a0074274856509ea3f1404587810a9a164c25782f11092125c0e98ca90056010428380a714d501064b3896f008225aa015ca7d005625dc0318048808b2c7c5938b1700830f8c1e38f9a807325dc55e82a50dba29f2015c67d1679007629981d8803700045868009244e000400484e9003a1b2c005897506021a4c2838a79037e069c55d8b43054a025c24e81df00563aa425985370c2e006c09f814d0f621d3c39b8749178e19ec99a86b702fa410c7a1402b83d643c48c790bf293a1a8c69c8def0426380a014d28f1fa61d840af401d800200240058b51257e33cc3478876801300749188009158e471c00e85ff00520074918800914b220d457a4029803a48c4004895280430004014401d8012005c00cc001112d005e0008b0c802b44940e58013867633f2004c0090bfe000457680090bfe00040098009002a0a7c00b8b5100322aec11880bf0d26377200cc0010d863f1c81e8b43169212d49b1934f087e1e4419b875a802f00040098009002a0a7c1bd82b50d8a078c2bc8397168602d431f86db0c0a01041188aba802b00043c18b2a802700242ff8011800225d2004c0090022293c29a80cf004e385a008c00115da00260088015001214d485c87810b2629ac2a680cf017e12bc1788a6f002629ca004c009106a005600889250a6a42e43c0859312ce15340678027095e0bc44b5896f002721241e38e3a80230004004897514f2)) (q (ReplayFast.packedGroup 6 0x274c9dd88fa80cb0fd435f40638e2e3f4c03f91c713a2018c30f907d14d5018e8e389d1060a0144510810706ca0ad403f8b37026e2f1459c88e31666471c4e880511442259c83e809500c629aa028c02900a215ac89681032046022c0328fc70156040412380b506060aac0904065805201442b58bd5236205bc59e8693005a019443a859280cb12bc028402980522c5a028c029162e3cac1b691af019e01440328921017e0a74707406580a201fc5ea8565167a019469091b11661019621f8d210c8a31ec8fe816e80a30db48d78adc806f383c0bd8e68805300dc03f802906f20144510836100ca01e4000830900da149c28d816f01a2258c56c92a7165d01b603f802900ca014403c8001061228841b0803706f20e6c047806d16d605bc347814528ba0e7c3b087630e7a1d3438482f70662027c17c893c813f00dc951809f15ad01e603f8037073614d403c808f28ba2dac34780df160101e603f85350632125416d808e80cb00a4905807e80a300dc56e802900fe482c014807f19520e9c0008967014e29aa014c029167900de0148037167901262e3930700a100de6cb807e805300a45558967200a01fc1cd80490146288401b8fa08093259c0148aab06fe27441898bb30ec61c243b087a100ca01ec03f8fa114421594024901b0271012603f856507ca2cdc8d885c502dd00a603f839b005229ac0248a210072274418980e880930d8403f802914d615cc4b3837f054e03644e8831300f201241cf40d986c201fc0148a6b0ae6259c29a8bb7026a012638c80dc8053259c0148add199e3f4c3b080491fee04d2024c02915ba0e6c4b3807f0aca00e44e887ab23fa0362014c02916020dbc1cd896700fe03c451080391b1a27445998309093a019402440f192ce0d849ed813481df0c746b640ed8c720492042c23f24fd00a64b3839b00fe03b40518a21056a0dfc0148a6b0a5225fc18082a7010903b60768a6b0053259c1bf802881db259c1bf807f0ae6274418780e9144203b403cc96706fe01fc2fc8b37054e01e2076cb33012a0a9c09e40e992ce01fc2b2862923622b740b7829f017e047a072c51b0d19037e1df90dc81bb4a8c59940d9862605bc4b3838b172e3f4c3b08d17064204d206bc15b26fd03460a28309298902161b0839f0ec61c240428881274e2cfa066c5452971031e3d28b7e81870fb42d885af001f0fbc006800f10fd03060a3800081770f0c1d581268133153c2c7409386260c44061408fa97a28841b08379166629ac9568966807348c401c408d87b653441ec4063a79a02c46e840618a3a0632020d0dd00aa44e201bc7190269006e06880c3017650cc06f4017806e03040088021002e0c0c030801b244e0c6c1c680e52796023c15193a28037010404c8021002e0c0c00582a70035010601080171742018c1c291c700160104153835d026a03943b087630a1e1d3438480dd254603b40ea80d7279204fc0634061802200dc06080f301fe471c14e83810042005c18182ab001601041ae80e50a1e04d40b980dd0ec214bc3a682f3027e018434790d701ae1a4c5b58062808f01bc14440378126033400580990022006400b80d901ae15dc03680e9072631cc0058011006e011c04740378022002c046803701d903a6031800b0022006400b835d06120de4079829f073e1d8439e80ff0e5d036606c806316d62e84347818f01e5036634982a71559034e2e2902725b5024e0668099279a023c0b1887d002e3cac07280110546024a066c0cd2366005c18282ab02820e0c069806320fa1c9c3a882f301fe344412380e481a7005c18282ab02820e0c5ea80e5020e0d949a1907d0e4a1c9c3a48751023a081417940cd8016004400c801706ba41f47e987610269024e08380931c9244646ec40c78a5e0e4c06340b9a08a4132054ce6f02ca393a048c137099e468201bc065054e00dc3b38707190900de1538021002e07a401b408d80ca0a9c010801702c618e4046809101ca041c05480f3072608cc6b58e492636139a054c065054e008400b837b03d204f4287876701160374383911d01de128403f4091811a18e403282a70042005c18781631b1a34f4054856b01e6040c0f487670eca1c1c38985a301de05b403f8497027e447423b91ed0f9e229c8a280cd0296073a046c08d1b1a0242046c0b700ca0a9c010801701ca44e4031837f02be04f43b380d90e0e008400b80ef01e202dc045808d012302fc079408d8726058c6c6863901ca40341308107038e42ec72440478042005c0968099011a1d9c3838c3901da011c0c2408d8042005c187815d006f00dc07940478042005c0ef824100ca0a9c0b184972856011c07980bf1b02442471140478942008400b812d0132077c03282a7061e0d7401b87630ece1d9439b87490e0e1cd4389822d04520234074824f01720cac198813d057a03940858046811b0194010801703be0c3c153812d013200dc3b38735045208b43b287130ec61d2439b84a1011a024c04880e5008f17ac03f81df061e0d7407d80d301ba043415e816d03860ab40238265227d00de1538021006e005a0c2c021002e04b404c81df04820194153830f073603bc05f80f3030a1cd43b38037806e0dfc5d08062830b01940b1822d0452181c0f9831d0ab905fe41e83cb007e3f5a0bdc56514fe34220bcd10d0b1d) (q (ReplayFast.packedGroup 6 0x2ac33080971a61011e1538047001601a4011800100ce0074024892901b2012c28d902f017a05d46c8404b8046012449480d900d2011c005809b0002019c00e816f0096017414e80a5011e36b2025c16f004624a406c800b0002019c025801d00be470c8c48d6515a90126034800b0136011c011800100ce012c00e8d97009205bc27a805f20a6417ca2c83d90cc2000c0fe840e80bf023c6db8dad0d6a018c6dc8b21041a034a024c0691b2e002c04d8047063a008c0008067003a146c9838dc900be171c02481db1b6e40ac14684171b3d017e03380ab017a0224829905f28b24b1c6a187ef0cc1012606c85c7017a36c40ed8b2101d237146e086cd0571011e005809b063a01a424b80230002019c00e8113054e0a8c54f80d9008e146c0248d9f1b62370481580da808f08cc000806702de017c27a8145011e29cc6ae8b750ae6011c34880552225012632e85050091026e025800b00460004033801d1ad901a6259802380960074005802300d20064077404787264d740e74023803a12bc7bf802322fa238c4464023803a011c49484af1efe008c0258085003a3dfc2d88d0d00160c741588685013601e45ee82a70546103c4cf409b8d6a1aac0668678808f00742578f7f0096002c023831d11c603b43f280859dba3b7c07e8d6c808f12bca61863f01da17c400e8f7f0016238c307816f010a019c0238b5b0135011e471816f00ce00742578f7f0096011c0a28d590d6a358204dc28701410216153829d135a365c43889cb0c6e2632025c00b002e00bc153804b010a0a7415189ad133e12bc4718d9710e2530c0b789cb0f9a2632042c01d002e012c00580850a3605bc033809b0ae6056c0a28d56804709d425280228137158c245408580961df400b406f80c635ba025c00b06160002023c8e312fe0322017c30b0299008e05a86670236076a00ec00b00f5006e00b90b90017007400d802f0016402c676401d805e338c00dc0230016006c00b91c7014600bc00e84af008e196c32e804b010a1c3c06793af1b62370c22980ab00de4062042cd35009703846a18dfd082e0212023c01d0136012c023409b803a026c0238db101b703a46db40bd80c636c2042c0f11bfd012e07080291bf9011e70080e11b81008e0058017238e028c05e80170016402c094801b238e028c017801d0046196432e804701ce32ac43540478cba402ca2994d5104e021406d40238016402c00d826129aa011c0428e16803b008c257801d0096246200ec10f095e098400e8fec81cf1f8419d90368047008c08880bd923212bc0254047904e08cc023404b854602ac03480bd13ed00be00b91c70146002c017883f002e12bc00b801b0b2500be00b91c70146006c025802f00ee1df466d40db9c7638f40748e42814b044c03182a71599012e025801b01b635d204ac08f02dd021615388a88097005c8e380a3003634ec0738e3f095e336c0258e3b005203c4721904f1c79012e8b287b70b4a413472180ff1c79006e8e3801a808b3c1c0148eec80430084025401b8a6a148c297816f0032012c00582a700350076a0e8dcc8017002c29a813f0016011404a8be7003a021204ac2a7027e04a4022800b195615cc086816f176e042414e89fb159a02540a084b1014a448c0478df9041237b20a0c59300150436005813f008a04349324113854e044a09fc00b0ae604240228535176e03cc19c818681e735d40708dde80a3158425b91cf00a2157a005d1c701e60a7c00540f3808a03ca09ec125007e224a022d1c7002e365c1c9925f02de14d485c877d069a14a409e8611054e011209ec12507ae1a8c91d41399aae13bc6b8404587ae011209ac08f1b6d04c600183dc825f3b946bc81691ced00262b28009239605ba050c649014104a600b817d0312060c3be90b9025104b661391ca824b0494787412981d6448c0b78d0b0d4e1aac13b81279e1e1b9c092408d806a0232092cefb01d23bba075d1cb0a8a309c8cc8ade817b025405e849d01d61c043818fd30e120c7c65141218ade14242a2858e823f0a34494411d806a0f642b08e408133151c04c4113959e0a744ad410da1720212014c409005101a603480288217129c0144107893200a2081c40700510406202802881ff100c01440fd880200a207dc3ff005103c61fe802881d30fec01440df87f200a206ec40b005103060608faa81b345ac094405d80ba202206bc5d30225028605088dc81a3174c3904043805204c482f812e804f009c021405d802e0e9428d869b236202fc613805d21724452062c0c50dae03f2063c6971715030674e84ef1f6502fe2b7817880cf019c01440b9894200a205ac07922fa199a055c2a3054e2a72053c18d0181027e2ec81e0811f0f8c014408b8726411405c84f521964c3a035c06b0051021e08d83dc80ff09b40144079886e050c014406da88200a2031c3c70051014604388b6805300a48d98b0100da018c0288bf9144101b68e389d080c7018c38b8fd3238e01e44dd887d131e01b46de81c480db471c43e806c80f3018c5808079062e21f427491c7028a035a03cc063176a01fc57e887d00f101fe045807f0a36018c38e870700a2288452991b10b26158c24b93cd129a2a3c0639266811736f403f87170e1a21f453688e30b86299c5249363124101e68e38afd062e29a406b406d931e) (ReplayFast.packedGroup 6 0x2404080c9020a0f741ec85a908b6180a01fc03b0192008c05b806d00ae00fc0429476807f01b4011803b019200fc08680f900ae022406d8465020e13ec03e80b7009a0104002800307621bba020c03b0102008c05b806d00ae0f747f283d90d72116c35188c921ba0104a10404d9fb2038406c810b068a052c1d89381125200bc026403f806a01d201dc06d016e00ec04e803f010b0ec40e481cb072608fa01fc0570046040401dc1070046015c27d807d00da00ec06b90df014200bc042403b814601b40838023010e00ec01a803f0156507406a8902810f008c02b8086814702dc03681050046015ca3b80a2821b008c02b84fb016e01b4218819d02b60d041a782d917fe2f8c60c82b71845041e05b8057004604c207dce4d1c9e03c46a4406f820e35da033c06700dd02ae05580fb19d205940b580fd1d2103ee055814319d2059c6b180fb1ab902ae055810d1cc603f4732410d8156050406e8e60814702dc051805700da0ec40ad8101821a0f62051d4dd00b900a608080a30052037474a40a5808a037405241479aee03ec6b841439b4a368c07d8da881bf3b6c06f8edc8267421c33340f9801202040649167007e135c233845b053604cc2d4814301f20314260413f810203242af813f109616a41eb4095816e02520a1c03f01f21f24a45413187de0fb42d28130815702ac6a8412b825627ca0a0c0ff01f6354209fc0af01921334099413d8fce04ca09bcd751e1e00a47774077811e01da099c55f010600261a18008825b39c473780df1cd9048e09180008257001430e41019abe356c0808d628243041405341079aea03fc77d40b98172041c4b5411989b6065203bcecb1d4e085476e40718166076c0ab404f809e01c400c404f818a0334027805302321514041407182520314770812900ee00cc038902b206221aa038c0331d4e01c48a582031d6d01c60948071018a04f203bc04700ed0036002800d00ed00660628096802f006400b406580ca005a00ac015002d01860308016811b023400b411d8242005a08dc12d002d046656f8016822b047400b405180a2005a072c0e5002d044e47180168133026400b40bf817e005a048c091002d04463c08016821f121400b410d92fe005a085ccd3002d04263eb8016820743bc00b40ef97ce005a076c529002d03ae8d8801681d3467c00b40e7a346005a070d125002d036e7e1801681b3073400b40d3a172005a066c56f002d03262c38016818b147400b40b78a36005a057c561002d02762b98016813712bc00b40978b26005a049c591002d020e2c780168103162400b40738ac6005a036c535002d01662fa903b21960a3202bc527002d009600b85510a92163c004c00900ae01b401280170a6a149c09b851b004612bc0bb86e702a603dc5fd8bed01d22fc2012c01700da015c00485350a4e04dc011802506aa12bc000807304ba2f9402c825680db005c0368535004612bc000806716b901b600b8057001214d4293813701ee2f9202cc0971729015e004802506a21acc00b85350a4e4e1c00b93f50a62146c257817722ce0162004c0170a9206d400483e50a6202240bb805680b30fbc03f4057802e48c403d8c2b16ba00a4620403980ae005a004c0170a4e005c29880170a923efc00488a70a360fbc00b8549036a02241a58fbf0012229c9fa83af007201fa02bc4af000100e635a802f198a2db40788cc0806f10e403640319aea3bec0788eee804350bc82640198a3a03aa00ac09b2961004e6b686b51ae900460358d671aee08646b5400f802600640098015001e3cac18e400f801e15ac7e381b11e56004c008800b002a3b1c7518093018a020200acf2b00ad004e4bf800f9e56003c00a80390aca004a00ac00f1e560084008400f802e033402c811906e2462c0008031001e00543148487013a02bc89280b72446020c7638d6b02d200da057c03100b60384041c30b1d6a082c6b64015819a0164095837123161594795819b01b600540578c6f1842020c27c400f819a259401883712316003c00a850518dd003e02c82cf058a0b4c095811907ca0dc48c58573013a26cc7e680c9022a15940cd90b90a0a1974318807f001e16c41f640cd8002036406680d300623cac0058d6a819b3cac06c800b0002024c06640e186163b1a06dc929215a334a06cc0db01b2004206dcf2b002200c401780ee81b3000485c806a81a742e403340cd863a3b1a064c56506960d0c2df8fbe802b15942b98014809b3d946ca80ff1ed500c6026804f00624bc47e1404d8ae644940e5804d06764bd205ec0bd1dd9012e0258f7c817b35cc0788ef8816b018c0838eec815b35bc0808d768157355407d8d4e814b040c77840a39d36040c74b40a18d6a203a04dd1b70d6e09dc351872080d335fc77b80f11e0501966bc8eff01fe03c47888f171de6149ca3b4045808a35ca02ec05d00ca3bc406f8efc80cb040407d8eea80bf150c2a2806480bb3be477680e91e0d012e6ce80f11eed01267c28f7701d23df2015c2490055011e25880168017005c85c800a804714c400b400b8046042c005402380460a9c58f400b8016007402380230002019c6b94047803a002c011800100ce026c03480470a4e0c7479b804902de51ac12d902b22421aac40f40498a4e3cdc3458561026612dc63281a302fe03441669193015a)))) (q (q (ReplayFast.packedGroup 5 0xf5c00185a503cd002e00680d3018a03ac00580130325002e062800b001a00dc06981510051003600580c501a6013c1f081248017006400580d3018a033430586110cba196c8e3801f206204a40068099002e02fca0088eb1f5e1a94038802b006624a416f801b1ed1007e066811101a6031400f86ab027602fa00fc0c51dc200648e3865b0cba1844305800b018a006c98380b3047a064c2fd819480370c1c181894a8017006c07580cd01ce002c00f815101a6031401080230053413487e85b10b4a017c18c80e48047002c06680c501a6039c08980428043031406680e70222044c069813b0085002e00f814f019a044c06980c5009e05f47d783e101d6025c04c807d011a500420c800b20160084308865d00e2009c718402187c2012200fc0d3002e03140c980d300270c640668111018a039c08e811b00c21a74010400f812e002605b80230052002400786b50026007c02981328027003c35a80130053002400786b50046015c014802d020e051c07e80dd1df900be40b8d84805b0024011800f0d6a015c01484fb28d100a604f8668803f011405280ac802700f4004c023016e01b402b80c901020024009815301360fbc00180c30342066c0cf8123270e007a009c00f0d6a008c0368013008201fc21880f88027008c036807b0026003c356802d0d6a008c05b806d02de04e401c80a901fe0522009c00f0d6a008c05b806d00ae010403f808101920ec40ad83dd07b206742d4845b0279003e007809b001e004c05b802329421aa43578073007601f403680930a9a060408b9069005e037c76f4013804602dc01d801300f21fac96c40138076008c05b815300b9003e0078013016e01b43408000801f008ca6e800e802702dc00980232942003a009c00f0076008c05b8057002600a4064808100122ffc0614013801e02dc0a9400f8046004c007803b025a00fc026806d000200ec42983131f2100fe05b803f0046015c5a3806316810136009803b00fa008c05b8057007e2c7405a8b22807f01b40a28000807b008c02e40138076008c009804100fd004e011807d016e05bc007806d000200ec354865b021e01ec0978069005a1b340478edd073a2cb2007c03b004602dc0368057007e05bc020801301ea01fc32d804d02b2003c841803d00ed0136011807f0d52043c016806900da000402b800300b60154071806504d61b345738ae300ce2522009c01300da008c01d8001008203ec0b580951ae1004e011803b008201fc76d8edd01e2004a020c02300da01ea01fc06d004601ec01180b9004602f401dc10d004602dc0368057007603e401f80410136000437380ba8083) (ReplayFast.packedGroup 4 0xcfc04d80ef0206000c023800b0cb6457c890922b0bde08fc89780090061002e003838f075e0d0c19f847901364f340778103008e000c00594dd001a01ec03f400d800e0e3c1d7834301de040c0ce809b008e04fc09581550cc1002e058809d033a020c04c85450122002c0798d9c801717bc08a808b0249001e004800d000e002c02380130cb601640184013801204da008c0cd0012011c32d80590c22182ca008070801b000c023809b20a6001c00080110136011c001905f01a244bc02b80e90241002e01380cf0012385a003c003008e01ea002c5b1101a031a001c0d30012002c0b7800f0026026c00a912f000a417c076800301961974829916504c2001c5eb80d100165284006816103221aac16b400d8cb6471c0068bf51251005600b8015003a3b3a00ac017002a257c09483071dc1005e0058013294200c200ac12900f9004e0058013002a1afc36091c3023200da00ac01300160c6400a80370fd60fbc1f680030b4a07bc7a140158026002c007816f013613fc00b8019002a0f6200cc6b720a6000c821808f02e200ba00bc4ff20a61a9c2ee83b907b603b43aa80c109a6005c07f881e802f030410f8db6802704a4007809b0d82004c01a91e48027002c8918124801b17dc08f400b819a039c08980d300161b9c82f905307b2)) (q (ReplayFast.packedGroup 3 0x2c0048007013a026c02380e7000a049c004800b000a011c0374005800e027407380eb0006011c81d800500220034196866121fa175c02f82d100f63472006c00d000e02740ce809b008e000c070859b0dd620a42f7823f00a2142ca4580a68023001c04e804722fa366488a400d86860092005c009000e0274005809b008e020c04c80af20be003400a80bf0be61974023865b000e0274308801100250056003804722be105c0704013800601eca00804b005624a2006c0470012000c0b794a100f604d2005c007008e002c004838f075e0d0c23c809d033a000c0418099015e024407b807b1aa5002e003838f075e) (q (ReplayFast.packedGroup 1 0x403580050012042400340058012026c023800b000a003489184ff026d0036023809b000a05bc0058009000e027400680af010500360938134800b) (ReplayFast.packedGroup 0 0x3c02380030136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32115 : (runProg 6 (evenMask 217) (s32115,get4 s32115 0) p32115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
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
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h44 h46 h47 h62 h72 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32115 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3982 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),Z5108,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1825,(R (R Z6235 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z7016 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4336,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z5422,Z1187,Z1187⟩,⟨(R u39 Z1983 39),(R Z6422 u44 44),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),(R Z7320 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z455,(R Z4745 u72 72),Z455,Z455⟩,⟨(R u27 Z1414 27),(R (R Z5615 u62 62) u126 126),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,⟨Z3392,(R (R Z7459 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z601,Z4912,Z601,Z601⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6008,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47),(R Z6794 u88 88),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3652,(R Z7661 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4051,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),(R (R Z5155 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1855,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1855,Z1855⟩,⟨(R u113 Z2720 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,(R (R Z4464 u62 62) u126 126),Z283,Z283⟩,⟨(R u20 Z1212 20),Z5459,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z2037 39),(R Z6456 u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3042,(R (R Z7398 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z497,(R Z4774 u72 72),Z497,Z497⟩,⟨(R u29 Z1469 29),Z5724,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2277,(R Z6644 u44 44),Z2277,Z2277⟩,⟨Z3458,(R Z7489 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4957,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1628,Z6062,Z1628,Z1628⟩,⟨(R u49 Z2502 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3716,Z7742,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5220 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R (R Z6328 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2803 39),(R Z7151 u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4583 u62 62) u126 126),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1330,Z5511,Z1330,Z1330⟩,⟨Z2133,Z6496,Z2133,Z2133⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7420 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4819 u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1487 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6740,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3539,Z7533,Z3539,Z3539⟩⟩,⟨⟨(R Z750 u47 47),Z4986,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6120,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R Z6863 u44 44),Z2522,Z2522⟩,Z3762⟩⟩,⟨⟨⟨Z139,Z4212,Z139,Z139⟩,⟨(R Z1144 u88 88),Z5263,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,Z6368,Z1957,Z1957⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7257,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,(R (R Z4701 u62 62) u126 126),Z365,Z365⟩,⟨Z1358,(R (R Z5557 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2185,(R Z6544 u44 44),Z2185,Z2185⟩,⟨Z3274,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R Z564 u91 91),(R Z4858 u72 72),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1503 29),Z5977,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z6772 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3614,(R Z7612 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z908,(R (R Z5056 u62 62) u126 126),Z908,Z908⟩,⟨Z1765,Z6164,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3995 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z994 20),Z5117,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1834,Z6258,Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7061 u44 44),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z244,Z4380,Z244,Z244⟩,⟨(R Z1195 u88 88),(R (R Z5429 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1990 39),Z6430,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2987 124),(R Z7334 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z472,(R Z4753 u72 72),Z472,Z472⟩,⟨(R u27 Z1419 27),(R (R Z5636 u62 62) u126 126),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2237,Z6606,Z2237,Z2237⟩,⟨Z3397,(R (R Z7464 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z611,Z4923,Z611,Z611⟩,⟨(R u29 Z1568 29),Z6020,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2472,(R Z6805 u128 128),Z2472,Z2472⟩,⟨Z3672,(R (R Z7671 u44 44) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1010 20),(R (R Z5176 u62 62) u126 126),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1859,(R (R Z6310 u16 16) u80 80),Z1859,Z1859⟩,⟨(R Z2757 u56 56),Z7096,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z293,Z4530,Z293,Z293⟩,⟨Z1254,Z5468,Z1254,Z1254⟩,⟨Z2045,(R Z6464 u88 88),Z2045,Z2045⟩,⟨(R u124 Z3086 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z501,(R Z4799 u72 72),Z501,Z501⟩,⟨(R u29 Z1473 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2281,Z6660,Z2281,Z2281⟩,⟨Z3464,Z7495,Z3464,Z3464⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4964 u62 62) u126 126),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6074 u44 44),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6833,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3722,Z7770,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,Z5225,Z1108,Z1108⟩,⟨Z1924,(R (R Z6336 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u120 Z2817 120),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4600,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1343,Z5520,Z1343,Z1343⟩,⟨(R (R Z2158 u44 44) u46 46),Z6504,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,(R Z4825 u72 72),Z539,Z539⟩,⟨(R u93 Z1491 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3564,(R Z7556 u128 128),Z3564,Z3564⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5010 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1734,Z6128,Z1734,Z1734⟩,⟨(R u49 Z2527 49),(R (R Z6868 u44 44) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4231,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z1965,Z6386,Z1965,Z1965⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4730 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u27 Z1368 27),(R (R Z5575 u62 62) u126 126),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨Z3319,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z573,(R Z4867 u72 72),Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z5984 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3618,(R (R Z7636 u44 44) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z930 u84 84),Z5067,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6184,Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R Z6959 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4023 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z998 20),Z5139,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1846,(R Z6268 u44 44),Z1846,Z1846⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7072 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z259,(R (R Z4414 u62 62) u126 126),Z259,Z259⟩,⟨(R Z1199 u88 88),Z5434,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6438,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u27 Z3017 27),Z7344,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨Z483,(R Z4759 u72 72),Z483,Z483⟩,⟨(R u20 Z1427 20),Z5708,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨Z3433,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z615,Z4928,Z615,Z615⟩,⟨(R u93 Z1583 93),Z6034,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6811 u44 44),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3682,(R Z7696 u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R Z5192 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R (R Z6316 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 Z2764 120),(R (R Z7111 u44 44) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4548 u62 62) u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2073 120),(R Z6472 u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3093 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z505,(R Z4806 u72 72),Z505,Z505⟩,⟨(R u29 Z1477 29),Z5755,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2285 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3508,(R Z7503 u88 88),Z3508,Z3508⟩⟩,⟨⟨(R Z719 u80 80),Z4970,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6084,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6841 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3737,(R (R Z7802 u44 44) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4187,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1117,Z5234,Z1117,Z1117⟩,⟨Z1940,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1940,Z1940⟩,⟨Z2828,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4651,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨Z2170,Z6520,Z2170,Z2170⟩,⟨(R Z3234 u47 47),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z547,(R Z4831 u72 72),Z547,Z547⟩,⟨(R u93 Z1495 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6756,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3575,(R Z7575 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5019 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z6136,Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3811⟩⟩,⟨⟨⟨Z182,(R (R Z4247 u62 62) u126 126),Z182,Z182⟩,⟨Z1161,Z5284,Z1161,Z1161⟩,⟨Z1969,Z6408,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4734 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1380 27),Z5599,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6575 u44 44),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3333,(R (R Z7447 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4888 u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1532 93),Z5992,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3633,(R (R Z7642 u88 88) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z934,Z5091,Z934,Z934⟩,⟨(R Z1814 u103 103),Z6200,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6971 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1002 20),(R (R Z5146 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1851,(R (R Z6294 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z4442,Z267,Z267⟩,⟨Z1204,Z5442,Z1204,Z1204⟩,⟨(R u39 Z2031 39),(R Z6446 u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3030 124),Z7360,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z491,(R Z4769 u72 72),Z491,Z491⟩,⟨(R u124 Z1455 124),Z5716,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,(R Z6628 u128 128),Z2272,Z2272⟩,⟨Z3452,(R (R Z7477 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4936,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1604 u91 91),Z6050,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2493 49),(R Z6820 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3707,Z7733,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1868,Z1868⟩,⟨(R u120 Z2776 120),(R Z7121 u44 44),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u39 Z304 39),Z4564,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1323,Z5498,Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z6480 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7415 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z509,(R Z4813 u72 72),Z509,Z509⟩,⟨(R u29 Z1483 29),(R (R Z5777 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2290,Z6729,Z2290,Z2290⟩,⟨Z3530,(R (R Z7511 u88 88) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z724,Z4980,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6850,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4199,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R (R Z5245 u62 62) u126 126),Z1139,Z1139⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2869 120),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z357,(R (R Z4686 u62 62) u126 126),Z357,Z357⟩,⟨Z1354,Z5544,Z1354,Z1354⟩,⟨Z2179,Z6538,Z2179,Z2179⟩,⟨(R Z3259 u128 128),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z560,(R Z4850 u72 72),Z560,Z560⟩,⟨(R u93 Z1499 93),Z5968,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6768,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3591,(R Z7581 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5028,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,Z6148,Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4316,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1171,(R (R Z5305 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1974,Z6415,Z1974,Z1974⟩,⟨Z2942,(R (R Z7305 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),(R Z4740 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1384 27),Z5608,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨Z3351,(R (R Z7453 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z594,Z4906,Z594,Z594⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6000,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2424 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3641,(R Z7646 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5101,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1819,Z6210,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6983,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3983 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z991 20),Z5109,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1828,(R (R Z6236 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z7025,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4362 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z5424,Z1190,Z1190⟩,⟨(R u39 Z1984 39),(R Z6424 u44 44),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2975 124),Z7321,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,(R (R (R Z4749 u62 62) u72 72) u126 126),Z459,Z459⟩,⟨(R u27 (R u20 Z1415 20) 27),Z5618,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2232,Z6596,Z2232,Z2232⟩,⟨Z3393,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z605,Z4915,Z605,Z605⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6012,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z6795,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,⟨Z3654,(R (R Z7666 u88 88) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1007 20),Z5158,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1856,(R (R Z6306 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2731,(R Z7083 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z290,Z4514,Z290,Z290⟩,⟨(R u20 Z1213 20),(R (R Z5462 u62 62) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z2039 39),(R Z6458 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3051 u91 91),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z498,(R Z4775 u72 72),Z498,Z498⟩,⟨(R u29 Z1470 29),Z5732,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2278 124),Z6654,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3460,Z7490,Z3460,Z3460⟩⟩,⟨⟨(R Z692 u16 16),Z4959,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1629 u16 16),Z6066,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2505 49),Z6830,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3718,(R Z7747 u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1099,Z5221,Z1099,Z1099⟩,⟨(R u109 Z1906 109),(R (R Z6330 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2806 39),(R Z7152 u44 44),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4584 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1335,Z5512,Z1335,Z1335⟩,⟨Z2136,Z6498,Z2136,Z2136⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7421 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z519,(R Z4820 u72 72),Z519,Z519⟩,⟨(R u93 Z1488 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z6741 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3540,(R Z7546 u44 44),Z3540,Z3540⟩⟩,⟨⟨Z767,(R (R Z4989 u62 62) u126 126),Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6122 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6864 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4215,Z141,Z141⟩,⟨(R Z1145 u88 88),(R (R Z5266 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1961,(R Z6374 u44 44),Z1961,Z1961⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7259,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z366,(R (R Z4702 u62 62) u126 126),Z366,Z366⟩,⟨Z1359,Z5558,Z1359,Z1359⟩,⟨Z2186,Z6546,Z2186,Z2186⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R Z7438 u16 16) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z565,(R Z4861 u72 72),Z565,Z565⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6773,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3615,(R Z7622 u128 128),Z3615,Z3615⟩⟩,⟨⟨Z926,Z5058,Z926,Z926⟩,⟨(R u39 Z1770 39),(R (R Z6174 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2574,Z2574⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z995 20),Z5118,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7068 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z247,Z4386,Z247,Z247⟩,⟨(R Z1196 u88 88),Z5430,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),Z6432,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R (R Z7336 u44 44) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z473,(R Z4754 u72 72),Z473,Z473⟩,⟨(R u27 (R u20 Z1421 20) 27),(R (R Z5641 u62 62) u126 126),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨Z2238,Z6608,Z2238,Z2238⟩,⟨Z3399,(R (R Z7466 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z612 u80 80),Z4924,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1569 29),Z6024,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2482 u128 128),(R Z6806 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3675,(R (R (R Z7672 u44 44) u88 88) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1014 20),Z5177,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1860,(R (R Z6312 u16 16) u80 80),Z1860,Z1860⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7100 u44 44),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4534,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z5471 u62 62) u126 126),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2048,(R (R Z6466 u44 44) u88 88),Z2048,Z2048⟩,⟨(R u124 Z3087 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z502,(R Z4800 u72 72),Z502,Z502⟩,⟨(R u29 Z1474 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2282 124),Z6664,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3465,Z7497,Z3465,Z3465⟩⟩,⟨⟨Z714,Z4965,Z714,Z714⟩,⟨(R (R Z1654 u88 88) u128 128),Z6078,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6838 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3724,(R Z7776 u44 44),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4182 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,Z5229,Z1111,Z1111⟩,⟨Z1931,(R (R Z6340 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u120 Z2818 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4614 u62 62) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,Z5532,Z1344,Z1344⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6508 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3211,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z542,(R Z4827 u72 72),Z542,Z542⟩,⟨(R u93 Z1492 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6750,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3566,(R Z7567 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z773 u80 80),Z5011,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6873 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4232,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1154,(R (R Z5275 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1966,(R Z6402 u88 88),Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4731 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1369 27),Z5576,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2203,Z6556,Z2203,Z2203⟩,⟨Z3320,(R (R Z7444 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z579,(R (R (R Z4874 u62 62) u72 72) u126 126),Z579,Z579⟩,⟨(R u93 Z1528 93),Z5986,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3619,(R Z7637 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5071 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,(R Z6188 u88 88),Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z6960,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z999 20),Z5141,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R u120 Z2666 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z261,(R (R Z4415 u62 62) u126 126),Z261,Z261⟩,⟨Z1200,Z5436,Z1200,Z1200⟩,⟨(R (R u39 Z2002 39) u47 47),Z6440,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u27 Z3018 27),Z7345,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z486,(R Z4761 u72 72),Z486,Z486⟩,⟨(R u20 Z1430 20),Z5710,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2269,Z6620,Z2269,Z2269⟩,⟨Z3434,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z616 u80 80),Z4930,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6817 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3684,Z7706,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4114 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5208,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1865,(R (R Z6318 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2770,(R Z7112 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z298,Z4553,Z298,Z298⟩,⟨(R Z1304 u91 91),(R (R Z5492 u62 62) u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6474 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z3094 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z506,(R Z4808 u72 72),Z506,Z506⟩,⟨(R u29 Z1478 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2286,Z6718,Z2286,Z2286⟩,⟨Z3509,(R (R Z7505 u44 44) u88 88),Z3509,Z3509⟩⟩,⟨⟨(R Z720 u80 80),Z4973,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6086,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3738,(R Z7821 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1119,Z5237,Z1119,Z1119⟩,⟨Z1943,Z6349,Z1943,Z1943⟩,⟨Z2831,(R (R Z7196 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4666 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,(R (R Z5540 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2175,Z6526,Z2175,Z2175⟩,⟨(R Z3235 u47 47),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z551,(R (R (R Z4836 u62 62) u72 72) u126 126),Z551,Z551⟩,⟨(R u93 Z1496 93),Z5954,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z6757 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3578,(R Z7576 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5020,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4248 u62 62) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1167,(R (R Z5296 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1971,Z6410,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4736 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1381 27),Z5603,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6576 u44 44),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3335,(R (R Z7449 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4892 u62 62) u72 72) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),Z5994,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3635,(R Z7643 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z936,Z5093,Z936,Z936⟩,⟨Z1815,Z6202,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z6974 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1003 20),Z5147,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1852,(R (R Z6298 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4443,Z270,Z270⟩,⟨(R u20 Z1206 20),Z5454,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z2032 39),(R Z6450 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3031 124),Z7371,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z492,(R Z4770 u72 72),Z492,Z492⟩,⟨(R u124 Z1458 124),Z5718,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2274 124),(R Z6630 u44 44),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3454,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4952,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R Z6821 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3708,(R Z7734 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z5215,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1869,Z1869⟩,⟨Z2779,(R Z7130 u44 44),Z2779,Z2779⟩⟩,⟨⟨Z308,Z4567,Z308,Z308⟩,⟨Z1327,(R (R Z5501 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z6484 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z510,(R Z4815 u72 72),Z510,Z510⟩,⟨(R u93 Z1484 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3531,Z7516,Z3531,Z3531⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4981,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6857,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4200,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z5246,Z1140,Z1140⟩,⟨Z1951,Z6362,Z1951,Z1951⟩,⟨(R u120 Z2872 120),(R Z7227 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z359,(R (R Z4687 u62 62) u126 126),Z359,Z359⟩,⟨Z1355,Z5546,Z1355,Z1355⟩,⟨Z2182,Z6540,Z2182,Z2182⟩,⟨(R Z3260 u128 128),(R (R Z7434 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4852 u72 72),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1500,(R (R Z5970 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3594,Z7582,Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5040 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,Z6152,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3843⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4326,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1172,Z5306,Z1172,Z1172⟩,⟨Z1975,Z6416,Z1975,Z1975⟩,⟨Z2946,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R Z4741 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1385 27),Z5610,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,⟨Z3352,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z595,Z4908,Z595,Z595⟩,⟨(R u29 Z1555 29),(R Z6002 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z6790 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3642,(R Z7652 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5104,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1821,Z6212,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6987,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R (R Z5113 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z6242,Z1830,Z1830⟩,⟨Z2626,(R (R Z7053 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4363 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5425,Z1193,Z1193⟩,⟨(R u39 Z1987 39),Z6426,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2976 124),(R Z7325 u44 44),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z466,(R Z4750 u72 72),Z466,Z466⟩,⟨(R u27 Z1416 27),(R (R Z5623 u62 62) u126 126),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2235,(R Z6600 u128 128),Z2235,Z2235⟩,⟨Z3394,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3394,Z3394⟩⟩,⟨⟨Z606,(R (R Z4919 u62 62) u126 126),Z606,Z606⟩,⟨(R u29 (R u27 Z1566 27) 29),Z6014,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z6797,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,⟨Z3656,(R (R Z7667 u44 44) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),(R (R Z5163 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1857,(R (R Z6308 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2734,(R Z7088 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z291,Z4516,Z291,Z291⟩,⟨Z1215,Z5463,Z1215,Z1215⟩,⟨Z2041,(R Z6460 u88 88),Z2041,Z2041⟩,⟨(R u124 Z3080 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z499,(R (R (R Z4782 u62 62) u72 72) u126 126),Z499,Z499⟩,⟨(R u29 Z1471 29),Z5733,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2279,Z6656,Z2279,Z2279⟩,⟨Z3462,Z7492,Z3462,Z3462⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4960,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1630 u16 16),Z6068,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2506 113),Z6831,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3719,(R Z7748 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5222,Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R (R Z6332 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u39 Z2807 39),(R (R Z7173 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z340,Z4587,Z340,Z340⟩,⟨Z1336,Z5515,Z1336,Z1336⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4821 u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1489 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3542,(R Z7550 u44 44),Z3542,Z3542⟩⟩,⟨⟨Z768,Z4990,Z768,Z768⟩,⟨Z1712,(R Z6124 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z6865 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4216,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1146,Z5267,Z1146,Z1146⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7266,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z369,(R (R Z4703 u62 62) u126 126),Z369,Z369⟩,⟨(R u27 Z1362 27),(R (R Z5570 u62 62) u126 126),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2187,Z6548,Z2187,Z2187⟩,⟨(R (R Z3288 u56 56) u62 62),(R (R Z7440 u16 16) u80 80),(R (R Z3288 u56 56) u62 62),(R (R Z3288 u56 56) u62 62)⟩⟩,⟨⟨Z567,(R Z4863 u72 72),Z567,Z567⟩,⟨(R u29 Z1506 29),Z5980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6777,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3616,(R Z7634 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z927,Z5060,Z927,Z927⟩,⟨Z1789,(R (R Z6176 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2575,(R Z6947 u88 88),Z2575,Z2575⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4011 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z996 20),(R (R Z5125 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1840 u44 44),Z6262,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2660 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z250,Z4395,Z250,Z250⟩,⟨(R Z1197 u88 88),Z5432,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6434,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2997 u126 126),(R Z7337 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,(R Z4755 u72 72),Z475,Z475⟩,⟨(R u20 Z1424 20),(R (R Z5645 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2239,Z6610,Z2239,Z2239⟩,⟨Z3417,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z613 u80 80),Z4926,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),Z6030,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2483 u80 80),Z6807,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3679,(R (R Z7677 u88 88) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1015 20),(R (R Z5181 u62 62) u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1862,(R (R Z6313 u16 16) u80 80),Z1862,Z1862⟩,⟨(R (R Z2760 u56 56) u62 62),Z7101,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4546 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1260 29),Z5474,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u120 Z2068 120),(R (R Z6468 u44 44) u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3088 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z503,(R Z4802 u72 72),Z503,Z503⟩,⟨(R u29 Z1475 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2283,Z6674,Z2283,Z2283⟩,⟨Z3467,(R Z7500 u128 128),Z3467,Z3467⟩⟩,⟨⟨Z716,Z4968,Z716,Z716⟩,⟨(R (R Z1655 u80 80) u128 128),Z6080,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),Z6839,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3733,(R Z7777 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4183 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1936,(R (R Z6344 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u120 Z2820 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4615 u62 62) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1345,Z5533,Z1345,Z1345⟩,⟨Z2164,Z6512,Z2164,Z2164⟩,⟨Z3216,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z543,(R Z4828 u72 72),Z543,Z543⟩,⟨(R u93 Z1493 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z6752 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3572,(R (R Z7571 u44 44) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z774 u80 80),Z5012,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z6132,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩⟩,⟨⟨⟨Z163,(R (R Z4245 u62 62) u126 126),Z163,Z163⟩,⟨Z1155,Z5276,Z1155,Z1155⟩,⟨Z1967,(R Z6404 u88 88),Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4732 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1370 27),(R (R Z5579 u62 62) u126 126),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2205,Z6570,Z2205,Z2205⟩,⟨Z3325,(R (R Z7445 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z586 u16 16),(R Z4875 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1529 93),Z5988,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2381 u126 126),(R (R Z6782 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3620,(R Z7640 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z932 u84 84),Z5088,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),Z6196,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6962,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4028 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),Z5142,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1848,Z6278,Z1848,Z1848⟩,⟨(R u124 Z2668 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,(R (R Z4416 u62 62) u126 126),Z262,Z262⟩,⟨(R u20 Z1202 20),Z5437,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6442,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u124 Z3026 124),Z7354,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z488,(R (R (R Z4766 u62 62) u72 72) u126 126),Z488,Z488⟩,⟨Z1451,Z5712,Z1451,Z1451⟩,⟨Z2270,Z6622,Z2270,Z2270⟩,⟨Z3437,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R Z617 u80 80),Z4931,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6818 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3686,(R Z7712 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4115 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5209,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1866,(R (R Z6320 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u120 Z2772 120),(R Z7113 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4556,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,Z5493,Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z6476 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3098 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z507,(R (R (R Z4811 u62 62) u72 72) u126 126),Z507,Z507⟩,⟨(R u29 Z1479 29),Z5760,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u124 Z2287 124),(R Z6724 u44 44),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3512,(R Z7506 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4977 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z5240,Z1127,Z1127⟩,⟨(R Z1945 u46 46),Z6350,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2839 u103 103),(R (R Z7197 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z354,(R (R Z4667 u62 62) u126 126),Z354,Z354⟩,⟨Z1350,Z5541,Z1350,Z1350⟩,⟨Z2176,Z6535,Z2176,Z2176⟩,⟨(R Z3237 u47 47),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z556,(R Z4837 u72 72),Z556,Z556⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6758,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3579,(R (R Z7577 u88 88) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5023,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6140,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3816⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4251,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1169,(R (R Z5301 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1972,Z6412,Z1972,Z1972⟩,⟨(R u113 Z2934 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4737 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1382 27),(R (R Z5606 u62 62) u126 126),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6578,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3337,(R (R Z7451 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z4896 u62 62) u72 72) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1552 u126 126),Z5996,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3637,(R Z7644 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z5096,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R Z1817 u103 103),Z6204,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4046 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1004 20),Z5148,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1853,(R (R Z6300 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,(R (R Z4462 u62 62) u126 126),Z281,Z281⟩,⟨(R u20 Z1207 20),Z5455,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z2034 39),(R Z6452 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3033 124),(R Z7377 u44 44),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z495,(R Z4771 u72 72),Z495,Z495⟩,⟨(R (R Z1460 u84 84) u91 91),Z5719,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2275,(R Z6632 u44 44),Z2275,Z2275⟩,⟨Z3455,(R (R Z7484 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4953,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1624,(R Z6054 u88 88),Z1624,Z1624⟩,⟨(R u49 Z2497 49),(R (R Z6822 u44 44) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3710,Z7735,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z5216,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1870,(R (R (R Z6324 u16 16) u44 44) u80 80),Z1870,Z1870⟩,⟨(R Z2785 u126 126),(R Z7138 u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u39 Z309 39),Z4568,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1328,(R (R Z5508 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R Z6486 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3102 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z511,(R Z4816 u72 72),Z511,Z511⟩,⟨(R u93 Z1485 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2309 45),Z6735,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3536,(R Z7521 u128 128),Z3536,Z3536⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4982,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6860,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4203,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),Z5258,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1954,Z6366,Z1954,Z1954⟩,⟨(R u120 Z2878 120),(R (R Z7231 u44 44) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z360,(R (R Z4688 u62 62) u126 126),Z360,Z360⟩,⟨Z1356,(R (R Z5549 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2183,(R Z6541 u44 44),Z2183,Z2183⟩,⟨(R Z3261 u128 128),(R (R Z7435 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4854 u72 72),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1501 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3595,(R Z7587 u128 128),Z3595,Z3595⟩⟩,⟨⟨Z883,(R (R Z5045 u62 62) u126 126),Z883,Z883⟩,⟨Z1762,Z6154,Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3845⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4332,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1173,(R (R Z5312 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1976,Z6418,Z1976,Z1976⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7308 u88 88),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4742 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1386 27),Z5611,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2222,Z6586,Z2222,Z2222⟩,⟨Z3359,(R (R Z7455 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z599,Z4910,Z599,Z599⟩,⟨(R u29 Z1556 29),(R Z6004 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u47 47),(R (R Z6791 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u47 47),(R (R (R Z2456 u44 44) u46 46) u47 47)⟩,⟨Z3644,(R (R Z7653 u44 44) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5105,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1822,Z6220,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6994 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3976 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3994 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z993 20),Z5116,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,(R Z6246 u88 88),Z1831,Z1831⟩,⟨Z2628,Z7060,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4364 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,Z5426,Z1194,Z1194⟩,⟨(R u39 Z1989 39),Z6428,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2986 124),(R Z7332 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z471,(R Z4751 u72 72),Z471,Z471⟩,⟨(R u27 (R u20 Z1418 20) 27),Z5624,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨Z2236,(R Z6604 u44 44),Z2236,Z2236⟩,⟨Z3395,(R (R Z7462 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z607,Z4922,Z607,Z607⟩,⟨(R u29 Z1567 29),Z6016,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2466,(R Z6799 u44 44),Z2466,Z2466⟩,⟨Z3671,(R (R Z7670 u44 44) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),Z5164,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1858,(R (R Z6309 u16 16) u80 80),Z1858,Z1858⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7095 u88 88),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z292,Z4518,Z292,Z292⟩,⟨(R u20 Z1218 20),Z5464,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2043,(R Z6462 u88 88),Z2043,Z2043⟩,⟨(R u124 Z3082 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z500,(R Z4783 u72 72),Z500,Z500⟩,⟨(R u29 Z1472 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2280 124),Z6658,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3463,(R Z7494 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4961,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1631 u16 16),Z6070,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2507 113),(R Z6832 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3721,(R Z7750 u44 44),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,Z5224,Z1107,Z1107⟩,⟨(R Z1920 u103 103),(R (R Z6334 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2815 120),Z7180,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z343,Z4596,Z343,Z343⟩,⟨Z1341,(R (R Z5519 u62 62) u126 126),Z1341,Z1341⟩,⟨(R (R Z2157 u44 44) u46 46),Z6502,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1490 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z6747 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3543,Z7553,Z3543,Z3543⟩⟩,⟨⟨(R Z771 u80 80),Z5003,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1723,Z6126,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z6867 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩⟩,⟨⟨⟨Z159,Z4227,Z159,Z159⟩,⟨(R Z1147 u88 88),Z5268,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7293 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z372,(R (R Z4704 u62 62) u126 126),Z372,Z372⟩,⟨(R u27 Z1363 27),Z5571,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2188,Z6550,Z2188,Z2188⟩,⟨Z3318,(R (R Z7442 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z568,(R (R (R Z4866 u62 62) u72 72) u126 126),Z568,Z568⟩,⟨(R u29 Z1508 29),(R Z5982 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3617,(R Z7635 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z928,Z5064,Z928,Z928⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6948,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z997 20),Z5138,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1845,Z6264,Z1845,Z1845⟩,⟨(R u124 Z2662 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z255,Z4396,Z255,Z255⟩,⟨(R Z1198 u88 88),Z5433,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6436,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2999,(R Z7341 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z478,(R Z4757 u72 72),Z478,Z478⟩,⟨Z1425,(R (R Z5652 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2240,Z6614,Z2240,Z2240⟩,⟨Z3432,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R Z614 u80 80),Z4927,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),Z6032,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6809,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3680,Z7688,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4095,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R (R Z5185 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1863,(R (R Z6314 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u120 Z2763 120),(R Z7107 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4547 u62 62) u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2070 120),(R Z6470 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3092 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z504,(R Z4804 u72 72),Z504,Z504⟩,⟨(R u29 Z1476 29),Z5754,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2284 124),Z6676,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3489,(R Z7501 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z718 u80 80),Z4969,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6082,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6840,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3735,(R (R Z7781 u44 44) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4184 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1116,(R (R Z5233 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1937,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1937,Z1937⟩,⟨(R u120 Z2822 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4616 u62 62) u126 126),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,Z5535,Z1347,Z1347⟩,⟨Z2166,Z6518,Z2166,Z2166⟩,⟨(R Z3232 u47 47),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z545,(R Z4829 u72 72),Z545,Z545⟩,⟨(R u93 Z1494 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6755,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3574,(R Z7572 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z776,Z5014,Z776,Z776⟩,⟨Z1749,Z6134,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6894 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3799⟩⟩,⟨⟨⟨Z176,(R (R Z4246 u62 62) u126 126),Z176,Z176⟩,⟨Z1158,(R (R Z5283 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4733 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1376 27),(R (R Z5586 u62 62) u126 126),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2209,(R Z6574 u44 44),Z2209,Z2209⟩,⟨Z3326,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z4887 u62 62) u72 72) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1531 93),Z5990,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3632,(R Z7641 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z933 u84 84),Z5089,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),Z6198,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6969,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1001 20),Z5143,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1850,Z6280,Z1850,Z1850⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z263,Z4426,Z263,Z263⟩,⟨Z1203,(R (R Z5441 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2030,Z6444,Z2030,Z2030⟩,⟨(R u124 Z3028 124),Z7356,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z489,(R Z4767 u72 72),Z489,Z489⟩,⟨(R u124 Z1452 124),(R (R Z5715 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2271 124),Z6624,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3451,(R (R Z7475 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4935 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1595 93),Z6046,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2491 49),(R Z6819 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3688,(R Z7722 u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4116 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5211,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1867,Z1867⟩,⟨(R u120 Z2773 120),(R (R Z7117 u88 88) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨Z1321,(R (R Z5497 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R Z6478 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7414 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z508,(R Z4812 u72 72),Z508,Z508⟩,⟨(R u29 Z1480 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u124 Z2288 124),Z6725,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3528,(R Z7508 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z722,Z4978,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6849 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4198,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨(R Z1946 u46 46),(R Z6354 u88 88),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2867 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z356,(R (R Z4668 u62 62) u126 126),Z356,Z356⟩,⟨Z1353,Z5542,Z1353,Z1353⟩,⟨Z2177,Z6536,Z2177,Z2177⟩,⟨(R Z3258 u128 128),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4849 u72 72),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1498 93),Z5964,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3589,Z7580,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,Z6146,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4314,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1170,Z5302,Z1170,Z1170⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨(R u113 Z2939 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4738 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1383 27),Z5607,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2217,Z6579,Z2217,Z2217⟩,⟨Z3339,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z593,(R (R (R Z4903 u62 62) u72 72) u126 126),Z593,Z593⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3639,(R (R Z7645 u44 44) u88 88),Z3639,Z3639⟩⟩,⟨⟨Z981,(R (R Z5100 u62 62) u126 126),Z981,Z981⟩,⟨Z1818,(R Z6208 u44 44),Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R (R Z6981 u88 88) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4047 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),Z5150,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1854,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,(R (R Z4463 u62 62) u126 126),Z282,Z282⟩,⟨Z1209,Z5457,Z1209,Z1209⟩,⟨(R u39 Z2035 39),(R Z6454 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3037,(R (R Z7382 u44 44) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z496,(R Z4773 u72 72),Z496,Z496⟩,⟨(R u29 Z1468 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2276 124),(R Z6636 u44 44),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3456,(R (R Z7486 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4955,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),(R Z6056 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2500 49),(R Z6823 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3715,(R Z7741 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,Z5217,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,(R Z7145 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4582 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1329,Z5510,Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R Z6490 u88 88) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7419 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z512,(R Z4817 u72 72),Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),(R Z6736 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3538,(R Z7532 u44 44),Z3538,Z3538⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4985,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6862 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4210,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),Z5259,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,Z6367,Z1956,Z1956⟩,⟨(R (R u120 Z2887 120) u128 128),Z7240,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z363,Z4691,Z363,Z363⟩,⟨Z1357,Z5550,Z1357,Z1357⟩,⟨Z2184,(R Z6542 u44 44),Z2184,Z2184⟩,⟨Z3263,(R (R Z7436 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z563 u91 91),(R (R (R Z4857 u62 62) u72 72) u126 126),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6771,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3613,Z7599,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5049 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4334,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5420,Z1186,Z1186⟩,⟨(R u39 Z1978 39),Z6420,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7313 u44 44),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4744 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z5612,Z1413,Z1413⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨Z3375,(R (R Z7457 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z600,Z4911,Z600,Z600⟩,⟨(R u29 Z1557 29),Z6006,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3649,(R Z7654 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z988 u91 91),Z5106,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1824,(R (R Z6234 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z7002 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3979 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32115 ok32115)
